"""pic2frame Art Mode scheduler for Samsung The Frame.

Keeps the photos of the current season on the TV and lets the TV's own shuffle slideshow
show only the current day or night group:

  * Season set: every photo of the current season's groups (day + night) is uploaded to
    "My Photos" (with matte "none"); photos this service uploaded earlier that no longer
    belong to the season are deleted.
  * Day/night: the photos of the current group are marked as favourites (MY-C0004), all
    others are unmarked, and the TV's slideshow is set to shuffle over the favourites.

The photos are read from an SMB share (e.g. a USB stick on the FRITZ!Box) or a local folder,
one subfolder per category. Whatever JPGs are there are used as they are (mat or window
style is decided by which files are put on the share). A changed file (size or mtime) is
uploaded again and its old copy deleted.

Safety rules:
  * The service never wakes the TV by itself. When the TV is off or in deep standby it refuses
    connections; the service just tries again later. Nothing is changed while the TV is not in
    Art Mode. Waking, Art Mode and standby happen only on explicit HTTP commands from home
    automation (POST /wake, /artmode, /standby on the status port; [control] in the config).
  * If the share cannot be reached, the last listing is used: day/night switching keeps
    working, but nothing is uploaded or deleted. A missing category folder is treated the
    same way (its photos stay on the TV), so an unmounted stick never empties the TV.
  * Files that are still being copied (mtime younger than photos.min_age_minutes, or size or
    mtime changed since the last pass) are not uploaded yet.
  * A file that fails to upload repeatedly is skipped until it changes.
  * Quiet windows (sync.quiet, e.g. around a hard power cut by a switched socket): no TV
    access at all; a running pass stops before its next write to the TV.
  * Boot grace: after the TV comes back, nothing is changed for sync.boot_grace_minutes.
  * Shrink guard: if the TV suddenly lists less than half of the photos this service
    uploaded, the pass is skipped; the loss is accepted only if the next pass sees it too.
  * Only photos uploaded by this service are managed (tracked in the state file). Photos put
    on the TV in other ways (USB, SmartThings) are left alone unless
    sync.delete_unmanaged = true; then they are deleted first, to free storage.

Usage:
    python frame_scheduler.py --config /data/config.toml                 # run forever (service)
    python frame_scheduler.py --config /data/config.toml --status        # schedule + share listing, no TV
    python frame_scheduler.py --config /data/config.toml --once --dry-run  # show plan, change nothing
    python frame_scheduler.py --config /data/config.toml --once          # one sync pass
    python frame_scheduler.py --config /data/config.toml --pair          # pair once (confirm on the TV)
"""

import argparse
import collections
import json
import logging
import math
import os
import hashlib
import signal
import sys
import threading
import time
import tomllib
from datetime import date, datetime, timedelta, timezone
from pathlib import Path

log = logging.getLogger("frame_scheduler")

MY_PHOTOS = "MY-C0002"
FAVOURITES = "MY-C0004"
PHOTO_EXTS = {".jpg", ".jpeg", ".png"}
SEASONS = ("spring", "summer", "autumn", "winter")


# --------------------------------------------------------------------------- schedule

def sun_event(day, lat, lon, rising):
    """Sunrise/sunset (UTC datetime) with the 'Almanac for Computers' algorithm (+-2 min).
    Returns None when the sun does not rise/set that day (polar regions)."""
    n = day.timetuple().tm_yday
    lng_hour = lon / 15.0
    t = n + ((6 if rising else 18) - lng_hour) / 24.0
    m = 0.9856 * t - 3.289
    l = (m + 1.916 * math.sin(math.radians(m)) + 0.020 * math.sin(math.radians(2 * m)) + 282.634) % 360
    ra = math.degrees(math.atan(0.91764 * math.tan(math.radians(l)))) % 360
    ra = (ra + (math.floor(l / 90) * 90 - math.floor(ra / 90) * 90)) / 15.0
    sin_dec = 0.39782 * math.sin(math.radians(l))
    cos_dec = math.cos(math.asin(sin_dec))
    cos_h = ((math.cos(math.radians(90.833)) - sin_dec * math.sin(math.radians(lat)))
             / (cos_dec * math.cos(math.radians(lat))))
    if not -1.0 <= cos_h <= 1.0:
        return None
    h = (360 - math.degrees(math.acos(cos_h)) if rising else math.degrees(math.acos(cos_h))) / 15.0
    ut = (h + ra - 0.06571 * t - 6.622 - lng_hour) % 24
    return datetime(day.year, day.month, day.day, tzinfo=timezone.utc) + timedelta(hours=ut)


def resolve_time(spec, day, sched):
    """'07:30', 'sunrise', 'sunset', 'sunrise+30', 'sunset-15' (minutes) -> local naive datetime."""
    spec = spec.strip().lower()
    for event in ("sunrise", "sunset"):
        if spec.startswith(event):
            offset = int(spec[len(event):] or 0)
            if "latitude" not in sched or "longitude" not in sched:
                raise SystemExit(f"schedule uses '{event}' but latitude/longitude are not set")
            utc = sun_event(day, sched["latitude"], sched["longitude"], event == "sunrise")
            if utc is None:  # no sunrise/sunset that day: fall back to 06:00 / 18:00
                return datetime(day.year, day.month, day.day, 6 if event == "sunrise" else 18) + timedelta(minutes=offset)
            local = utc.astimezone().replace(tzinfo=None)
            return local + timedelta(minutes=offset)
    hh, mm = spec.split(":")
    return datetime(day.year, day.month, day.day, int(hh), int(mm))


def current_daypart(now, sched):
    day_start = resolve_time(sched.get("day_start", "07:00"), now.date(), sched)
    night_start = resolve_time(sched.get("night_start", "19:00"), now.date(), sched)
    return "day" if day_start <= now < night_start else "night"


def parse_window(spec):
    """'23:50-00:10' -> (start, end) in minutes after midnight; the window may cross midnight."""
    a, b = (s.strip() for s in spec.split("-"))
    to_min = lambda hhmm: int(hhmm.split(":")[0]) * 60 + int(hhmm.split(":")[1])
    return to_min(a), to_min(b)


def quiet_window(now, windows):
    """The first quiet window (config string) that contains now, or None."""
    m = now.hour * 60 + now.minute
    for spec in windows:
        start, end = parse_window(spec)
        if (start <= m < end) if start <= end else (m >= start or m < end):
            return spec
    return None


def current_season(today, seasons):
    """Season whose start date (MM-DD) is the latest one on or before today (wrapping the year)."""
    starts = []
    for name in SEASONS:
        if name in seasons:
            mm, dd = (int(x) for x in seasons[name].split("-"))
            for year in (today.year - 1, today.year):
                starts.append((date(year, mm, dd), name))
    past = [s for s in starts if s[0] <= today]
    return max(past)


# --------------------------------------------------------------------------- photo sources

class SourceUnavailable(Exception):
    pass


def is_photo(name):
    # Skips hidden files and macOS AppleDouble stubs ("._x.jpg").
    return not name.startswith(".") and Path(name).suffix.lower() in PHOTO_EXTS


def in_folder(rel, folder):
    return rel.startswith(folder.strip("/") + "/")


class LocalSource:
    """Photos in a local (or mounted) folder."""

    def __init__(self, pcfg):
        self.root = Path(pcfg.get("root", "/photos"))

    def __str__(self):
        return str(self.root)

    def open(self):
        if not self.root.is_dir():
            raise SourceUnavailable(f"{self.root} is not a folder")

    def close(self):
        pass

    def list(self, folder):
        """{relative path: (size, mtime)} of the photos below folder, or None if it is missing."""
        top = self.root / folder
        if not top.is_dir():
            return None
        out = {}
        for p in top.rglob("*"):
            if p.is_file() and is_photo(p.name):
                st = p.stat()
                out[p.relative_to(self.root).as_posix()] = (st.st_size, int(st.st_mtime))
        return out

    def read(self, rel):
        return (self.root / rel).read_bytes()


class SmbSource:
    """Photos on an SMB2/3 share, read with smbprotocol (no mount on the host needed)."""

    def __init__(self, pcfg):
        import smbclient
        self.smb = smbclient
        self.server = pcfg["server"]
        self.port = int(pcfg.get("port", 445))
        self.username = pcfg.get("username")
        self.password_file = pcfg.get("password_file")
        self.timeout = int(pcfg.get("timeout", 30))
        parts = [pcfg["share"]] + [p for p in str(pcfg.get("path", "")).replace("\\", "/").split("/") if p]
        self.base = "\\\\" + self.server + "".join("\\" + p for p in parts)

    def __str__(self):
        return self.base

    def _unc(self, rel):
        return self.base + "".join("\\" + p for p in rel.split("/") if p)

    def open(self):
        password = None
        if self.password_file:
            try:
                password = Path(self.password_file).read_text(encoding="utf-8").strip()
            except OSError as e:
                raise SourceUnavailable(f"cannot read password file: {e}") from e
        try:
            self.smb.register_session(self.server, username=self.username, password=password,
                                      port=self.port, connection_timeout=self.timeout)
            if not self.smb.path.isdir(self.base):
                raise SourceUnavailable(f"{self.base} not found (stick not mounted?)")
        except SourceUnavailable:
            self.close()
            raise
        except Exception as e:
            self.close()
            raise SourceUnavailable(f"{type(e).__name__}: {e}") from e

    def close(self):
        # A fresh connection each pass survives router restarts and stick re-mounts.
        try:
            self.smb.reset_connection_cache()
        except Exception:
            pass

    def list(self, folder):
        top = self._unc(folder)
        if not self.smb.path.isdir(top):
            return None
        out = {}
        stack = [(top, folder.strip("/"))]
        while stack:
            unc, rel = stack.pop()
            for e in self.smb.scandir(unc):
                if e.is_dir():
                    if not e.name.startswith("."):
                        stack.append((unc + "\\" + e.name, f"{rel}/{e.name}"))
                elif e.is_file() and is_photo(e.name):
                    st = e.stat()
                    out[f"{rel}/{e.name}"] = (st.st_size, int(st.st_mtime))
        return out

    def read(self, rel):
        with self.smb.open_file(self._unc(rel), mode="rb") as f:
            return f.read()


def make_source(pcfg):
    kind = pcfg.get("source", "local")
    if kind == "smb":
        return SmbSource(pcfg)
    if kind == "local":
        return LocalSource(pcfg)
    raise SystemExit(f"unknown photos.source {kind!r} (use 'smb' or 'local')")


# --------------------------------------------------------------------------- photo selection

def group_folders(cfg, season):
    group = cfg["groups"].get(season)
    if not group:
        raise SystemExit(f"no [groups.{season}] in config")
    return sorted(set(group.get("day", [])) | set(group.get("night", [])))


def scan(source, folders, previous):
    """List the folders. Returns (catalog {rel: (size, mtime)}, offline folders, source online?).
    Folders that cannot be listed keep their entries from the previous catalog."""
    online = True
    try:
        source.open()
    except SourceUnavailable as e:
        log.warning("photo source %s not available (%s) - using the last listing, no uploads or deletes",
                    source, e)
        online = False
    catalog, offline = {}, set()
    for folder in folders:
        entries = None
        if online:
            try:
                entries = source.list(folder)
                if entries is None:
                    log.warning("folder %s not found on %s - its photos stay on the TV", folder, source)
            except Exception as e:
                log.warning("cannot list %s: %s: %s - its photos stay on the TV", folder, type(e).__name__, e)
        if entries is None:
            offline.add(folder)
            entries = {rel: tuple(v) for rel, v in previous.items() if in_folder(rel, folder)}
        catalog.update(entries)
    return catalog, offline, online


def selection_key(season, season_start):
    return f"{season}-{season_start.isoformat()}"


def desired_photos(cfg, season, season_start, catalog, keep=frozenset()):
    """{daypart: [relative paths]} for the season, with optional per-daypart limit.

    With a limit, every file gets a pseudo-random rank from a hash of the season (and its
    start date) and its path; the files with the lowest ranks are taken. So the selection
    is the same for the whole season and different next year, and adding or removing one
    file changes at most one photo of the selection (1.0.7; 1.0.6 and older drew a new
    random sample, which could swap almost all photos when one file changed).
    Files in keep come first: used only in the season of the update to 1.0.7, so the
    photos already on the TV are not all replaced by the new ranking."""
    group = cfg["groups"][season]
    result = {}
    for part in ("day", "night"):
        files = sorted({rel for rel in catalog for folder in group.get(part, []) if in_folder(rel, folder)})
        limit = group.get("limit")
        if limit and len(files) > limit:
            seed = f"{selection_key(season, season_start)}-{part}"
            rank = {rel: hashlib.sha256(f"{seed}/{rel}".encode("utf-8")).hexdigest() for rel in files}
            files = sorted(sorted(files, key=lambda rel: (rel not in keep, rank[rel]))[:limit])
        result[part] = files
    return result


# --------------------------------------------------------------------------- state

class State:
    """Persistent service state (JSON):
      uploads        {relative path: {cid, size, mtime}} - photos this service put on the TV
      pending_delete [cid] - replaced uploads still to be deleted on the TV
      catalog        {relative path: [size, mtime]} - last listing of the season's folders
      failures       {relative path: {count, size, mtime, error}} - failed uploads
      keep_key       season key (selection_key) in which the photos already on the TV are kept
                     first; set once when a state file from 1.0.6 or older is first used
    """

    def __init__(self, path):
        self.path = Path(path)
        data = {}
        if self.path.exists():
            data = json.loads(self.path.read_text(encoding="utf-8"))
        self.uploads = data.get("uploads", {})
        self.pending_delete = data.get("pending_delete", [])
        self.catalog = data.get("catalog", {})
        self.failures = data.get("failures", {})
        # None = state from 1.0.6 or older (decided at the first pass), "" = nothing to keep.
        self.keep_key = data.get("keep_key", None if self.uploads else "")

    def save(self):
        self.path.parent.mkdir(parents=True, exist_ok=True)
        tmp = self.path.with_suffix(".tmp")
        tmp.write_text(json.dumps({"uploads": self.uploads, "pending_delete": self.pending_delete,
                                   "catalog": self.catalog, "failures": self.failures,
                                   "keep_key": self.keep_key or ""}, indent=1),
                       encoding="utf-8")
        tmp.replace(self.path)

    def managed_cids(self):
        return {v["cid"] for v in self.uploads.values()} | set(self.pending_delete)


# --------------------------------------------------------------------------- TV

class TVGone(Exception):
    pass


class QuietTime(Exception):
    """A quiet window (sync.quiet) began during a pass: stop before the next write to the TV."""


def _now():  # separate function so tests can move the clock
    return datetime.now()


# In-memory service state that need not survive a restart (only used to decide what to log
# and whether the TV has just come back).
RUNTIME = {"tv_up": None, "tv_up_since": None, "quiet": None, "shrink_seen": False,
           "paused_until": None,  # set by /standby: no TV access by the service until then
           "busy": False,         # a sync pass is talking to the TV
           "soon": None,          # run the next pass at this time instead of after check_minutes
           "cfg": None}           # current config, for the control commands


def with_timeout(seconds, fn, *args, **kwargs):
    """Run fn in a helper thread and give up after seconds. samsungtvws waits for a matching
    answer from the TV without an overall limit; some calls (e.g. set_artmode right after the
    TV woke up in TV mode) never get one and would block forever."""
    box = {}

    def run():
        try:
            box["result"] = fn(*args, **kwargs)
        except BaseException as e:
            box["error"] = e

    t = threading.Thread(target=run, daemon=True)
    t.start()
    t.join(seconds)
    if t.is_alive():
        raise TimeoutError(f"no answer from the TV within {seconds:g} s")
    if "error" in box:
        raise box["error"]
    return box.get("result")


class TV:
    """Thin wrapper around samsungtvws' art API with reconnect-and-retry and a hard time limit
    per call (uploads 180 s, everything else 60 s)."""

    def __init__(self, tv_cfg):
        from samsungtvws import SamsungTVWS
        self.host = tv_cfg["host"]
        self._factory = lambda: SamsungTVWS(
            tv_cfg["host"], port=8002, token_file=tv_cfg.get("token_file", "/data/frame_token.txt"),
            timeout=tv_cfg.get("timeout", 30), name=tv_cfg.get("client_name", "pic2frame")).art()
        self.art = None

    def call(self, method, *args, retries=2, limit=None, **kwargs):
        limit = limit or (180 if method == "upload" else 60)
        for attempt in range(retries + 1):
            try:
                if self.art is None:
                    self.art = with_timeout(limit, self._factory)
                return with_timeout(limit, getattr(self.art, method), *args, **kwargs)
            except Exception:
                self.close()
                if attempt == retries:
                    raise
                time.sleep(2 * (attempt + 1))

    def close(self):
        if self.art is not None:
            try:
                self.art.close()
            except Exception:
                pass
        self.art = None


def tv_reachable(host, port=8001, timeout=3):
    import socket
    try:
        with socket.create_connection((host, port), timeout=timeout):
            return True
    except OSError:
        return False


# --------------------------------------------------------------------------- sync

def delete_cids(tv, cids, check=lambda: None, state=None):
    """Delete in batches of 20. With state, each batch is removed from the state right away,
    so an interrupted pass does not leave many deleted photos recorded as present."""
    for i in range(0, len(cids), 20):
        check()
        batch = cids[i:i + 20]
        tv.call("delete_list", batch)
        if state is not None:
            gone = set(batch)
            state.uploads = {rel: v for rel, v in state.uploads.items() if v["cid"] not in gone}
            state.pending_delete = [c for c in state.pending_delete if c not in gone]
            state.save()


def upload_files(tv, source, state, rels, catalog, max_failures, check=lambda: None):
    """Upload rels one by one. A failing file is counted in state.failures and skipped;
    TVGone is raised when the TV went away, RuntimeError after 3 failures in a row.
    check() runs before every upload and raises QuietTime when a quiet window begins."""
    in_a_row = 0
    for i, rel in enumerate(rels, 1):
        check()
        size, mtime = catalog[rel]
        try:
            data = source.read(rel)
            if len(data) != size:
                raise OSError(f"read {len(data)} bytes, listed {size} (file changing?)")
            ext = Path(rel).suffix.lstrip(".").lower()
            # file_type must be given: upload() only derives it from str paths, not bytes.
            cid = tv.call("upload", data, matte="none", portrait_matte="none",
                          file_type="jpg" if ext == "jpeg" else ext, retries=1)
        except Exception as e:
            if not tv_reachable(tv.host):
                raise TVGone("TV went away during upload") from e
            f = state.failures.get(rel, {})
            count = f.get("count", 0) + 1 if (f.get("size"), f.get("mtime")) == (size, mtime) else 1
            state.failures[rel] = {"count": count, "size": size, "mtime": mtime,
                                   "error": f"{type(e).__name__}: {e}"[:200]}
            state.save()
            log.warning("  upload failed (%d/%d): %s: %s: %s", count, max_failures, rel, type(e).__name__, e)
            in_a_row += 1
            if in_a_row >= 3:
                raise RuntimeError("3 uploads failed in a row") from e
            continue
        in_a_row = 0
        state.failures.pop(rel, None)
        state.uploads[rel] = {"cid": cid, "size": size, "mtime": mtime}
        state.save()  # resumable after any disconnect
        if i % 25 == 0 or i == len(rels):
            log.info("  uploaded %d/%d", i, len(rels))


def set_favourites_and_slideshow(cfg, tv, state, current_rels, check=lambda: None):
    want_favs = {state.uploads[rel]["cid"] for rel in current_rels if rel in state.uploads}
    if not want_favs:
        log.info("no photos of the current group on the TV yet - favourites unchanged")
        return
    check()
    favs = {p["content_id"] for p in tv.call("available", FAVOURITES)}
    fav_on, fav_off = want_favs - favs, favs - want_favs
    if fav_on or fav_off:
        log.info("favourites: %d on, %d off (target %d)", len(fav_on), len(fav_off), len(want_favs))
    for cid in sorted(fav_off):
        check()
        tv.call("set_favourite", cid, "off")
    for cid in sorted(fav_on):
        check()
        tv.call("set_favourite", cid, "on")
    check()

    minutes = int(cfg["schedule"].get("slideshow_minutes", 10))
    rot = tv.call("get_auto_rotation_status")
    if (rot.get("category_id") != FAVOURITES or rot.get("value") != str(minutes)
            or rot.get("type") != "shuffleslideshow"):
        log.info("slideshow: shuffle every %d min over favourites", minutes)
        tv.call("set_auto_rotation_status", duration=minutes, type=True, category_id=FAVOURITES)


def sync(cfg, state, source, dry_run=False, now=None):
    now = now or datetime.now()
    sched, scfg = cfg["schedule"], cfg["sync"]
    season_start, season = current_season(now.date(), cfg["seasons"])
    part = current_daypart(now, sched)
    host = cfg["tv"]["host"]

    token_file = Path(cfg["tv"].get("token_file", "/data/frame_token.txt"))
    if not token_file.exists() or token_file.stat().st_size == 0:
        # Connecting without a token would show an "Allow" prompt on the TV at every pass.
        log.warning("not paired with the TV yet (no %s) - run --pair once", token_file)
        return False

    # Quiet windows: no TV access at all, e.g. around a hard power cut by a switched socket.
    quiet = scfg.get("quiet", [])
    window = quiet_window(_now(), quiet)
    if window:
        if RUNTIME["quiet"] != window:
            log.info("quiet window %s - no changes on the TV until it ends", window)
            RUNTIME["quiet"] = window
        return False
    if RUNTIME["quiet"]:
        log.info("quiet window %s over", RUNTIME["quiet"])
        RUNTIME["quiet"] = None

    # Pause after a /standby command (the TV's power is about to be cut).
    paused = RUNTIME["paused_until"]
    if paused and _now() < paused:
        log.info("paused after /standby until %s - no changes on the TV", f"{paused:%H:%M}")
        return False
    RUNTIME["paused_until"] = None

    def check():
        w = quiet_window(_now(), quiet)
        if w:
            raise QuietTime(w)
        if RUNTIME["paused_until"] and _now() < RUNTIME["paused_until"]:
            raise QuietTime("pause after /standby")

    # Check the TV first, so an idle TV costs no share access. Log only the changes.
    if not tv_reachable(host):
        if RUNTIME["tv_up"] is not False:
            log.info("TV %s not reachable (off or deep standby) - checking every %s min",
                     host, sched.get("check_minutes", 5))
        RUNTIME["tv_up"], RUNTIME["tv_up_since"] = False, None
        return False
    if RUNTIME["tv_up"] is False:
        RUNTIME["tv_up_since"] = _now()
        log.info("TV %s is reachable again", host)
    RUNTIME["tv_up"] = True
    # Boot grace: right after power-on the TV may answer before its photo list is complete.
    grace = float(scfg.get("boot_grace_minutes", 3))
    since = RUNTIME["tv_up_since"]
    if since and _now() - since < timedelta(minutes=grace):
        log.info("TV just came back - waiting %g min before any change (boot grace)", grace)
        RUNTIME["soon"] = since + timedelta(minutes=grace, seconds=15)
        return False

    catalog, offline, online = scan(source, group_folders(cfg, season), state.catalog)
    previous = state.catalog
    if not dry_run:
        state.catalog = {rel: list(v) for rel, v in catalog.items()}

    key = selection_key(season, season_start)
    if state.keep_key is None:  # first pass after the update to 1.0.7: keep what is on the TV
        log.info("selection by rank since 1.0.7 - the photos on the TV are kept until the season ends")
        state.keep_key = key
    keep = frozenset(state.uploads) if state.keep_key == key else frozenset()
    want = desired_photos(cfg, season, season_start, catalog, keep)
    season_files = sorted(set(want["day"]) | set(want["night"]))
    log.info("season %s (since %s), %s: %d day + %d night photo(s)%s",
             season, season_start, part, len(want["day"]), len(want["night"]),
             f", missing folders: {', '.join(sorted(offline))}" if offline and online else "")

    def protected(rel):  # its folder could not be listed: never delete or replace it
        return not online or any(in_folder(rel, f) for f in offline)

    # Not uploaded yet: still being copied (too young, or changed since the last pass).
    min_age = float(cfg["photos"].get("min_age_minutes", 10)) * 60
    now_ts = time.time()
    unsettled = {rel for rel, (size, mtime) in catalog.items()
                 if mtime > now_ts - min_age
                 or (rel in previous and tuple(previous[rel]) != (size, mtime))}

    tv = TV(cfg["tv"])
    to_upload = []
    RUNTIME["busy"] = True
    try:
        if scfg.get("only_in_art_mode", True):
            mode = tv.call("get_artmode")
            if mode != "on":
                log.info("TV is not in Art Mode (%s) - nothing changed", mode)
                return False

        on_tv = {p["content_id"] for p in tv.call("available", MY_PHOTOS)}

        # Shrink guard: if most of our photos are suddenly missing, the TV may not have finished
        # loading its library. Believe it only if the next pass sees the same.
        mine = {info["cid"] for info in state.uploads.values()}
        missing = mine - on_tv
        if len(mine) >= 10 and len(missing) > len(mine) / 2:
            if not RUNTIME["shrink_seen"]:
                if not dry_run:
                    RUNTIME["shrink_seen"] = True
                log.warning("TV lists only %d of the %d photos this service uploaded - TV still starting? "
                            "Skipping this pass; if it persists, it is accepted at the next pass",
                            len(mine) - len(missing), len(mine))
                return False
            log.warning("TV still lists only %d of %d photos - accepting that %d photo(s) are gone",
                        len(mine) - len(missing), len(mine), len(missing))
        RUNTIME["shrink_seen"] = False

        # Forget uploads the user deleted on the TV; replace files that changed on the share.
        state.pending_delete = [cid for cid in state.pending_delete if cid in on_tv]
        replaced = 0
        for rel, info in list(state.uploads.items()):
            if info["cid"] not in on_tv:
                del state.uploads[rel]
            elif (rel in catalog and rel not in unsettled and not protected(rel)
                  and tuple(catalog[rel]) != (info["size"], info["mtime"])):
                replaced += 1
                if not dry_run:
                    state.pending_delete.append(info["cid"])
                    del state.uploads[rel]
        if not dry_run:
            state.save()

        managed = state.managed_cids()
        unmanaged = sorted(cid for cid in on_tv if cid not in managed)
        max_failures = int(scfg.get("max_upload_failures", 3))
        skipped = {rel for rel, f in state.failures.items()
                   if f["count"] >= max_failures and rel in catalog
                   and (f["size"], f["mtime"]) == tuple(catalog[rel])}
        state.failures = {rel: f for rel, f in state.failures.items() if rel in catalog}

        to_upload = [rel for rel in season_files if rel not in state.uploads
                     and not protected(rel) and rel not in unsettled and rel not in skipped]
        current = set(want[part])
        to_upload.sort(key=lambda rel: rel not in current)  # current group first (stable sort)
        waiting = sum(1 for rel in season_files if rel not in state.uploads and rel in unsettled)
        obsolete = [info["cid"] for rel, info in state.uploads.items()
                    if rel not in season_files and not protected(rel)]
        # Only while the share is online: there must be photos to replace them with.
        delete_unmanaged = scfg.get("delete_unmanaged", False) and online

        log.info("plan: upload %d, delete %d obsolete + %d replaced + %d unmanaged%s%s%s",
                 len(to_upload), len(obsolete), replaced + len(state.pending_delete) if dry_run
                 else len(state.pending_delete), len(unmanaged) if delete_unmanaged else 0,
                 f", {waiting} still being copied" if waiting else "",
                 f", {len(skipped)} skipped after {max_failures} failed uploads" if skipped else "",
                 "" if delete_unmanaged or not unmanaged else
                 f" ({len(unmanaged)} photo(s) not uploaded by this service are left alone)")
        if dry_run:
            for rel in to_upload[:10]:
                log.info("  would upload %s", rel)
            if len(to_upload) > 10:
                log.info("  ... and %d more", len(to_upload) - 10)
            return True

        # 1. Free storage first: photos put on the TV by other means.
        if delete_unmanaged and unmanaged:
            delete_cids(tv, unmanaged, check)
            log.info("deleted %d unmanaged photo(s)", len(unmanaged))

        # 2. Current group first, so the day/night switch happens as early as possible.
        upload_files(tv, source, state, [r for r in to_upload if r in current], catalog, max_failures, check)
        set_favourites_and_slideshow(cfg, tv, state, want[part], check)
        upload_files(tv, source, state, [r for r in to_upload if r not in current], catalog, max_failures, check)

        # 3. Delete last, after the new photos are showing.
        gone = set(obsolete) | set(state.pending_delete)
        if gone:
            delete_cids(tv, sorted(gone), check, state)
            log.info("deleted %d photo(s)", len(gone))
        return True
    except QuietTime as q:
        left = sum(1 for rel in to_upload if rel not in state.uploads)
        if str(q) in quiet:
            RUNTIME["quiet"] = str(q)
            log.info("quiet window %s began - stopped before the next change%s; resuming after it",
                     q, f", {left} upload(s) left" if left else "")
        else:
            log.info("%s - stopped before the next change%s", q, f", {left} upload(s) left" if left else "")
    except TVGone as e:
        log.info("%s - will resume later", e)
    except Exception as e:
        log.warning("sync interrupted: %s: %s - will retry", type(e).__name__, e)
    finally:
        RUNTIME["busy"] = False
        tv.close()
        source.close()
        if not dry_run:
            state.save()
    return False


# --------------------------------------------------------------------------- status page

class RecentLog(logging.Handler):
    """Keeps the last log lines for the status page."""

    def __init__(self, size=200):
        super().__init__()
        self.lines = collections.deque(maxlen=size)

    def emit(self, record):
        self.lines.append(self.format(record))


# --------------------------------------------------------------------------- control commands
# Triggered by home automation (e.g. FHEM, which also switches the TV's power socket) with
# HTTP POST on the status port. Off unless [control] enabled = true.

def send_wol(mac, broadcast):
    import socket
    try:
        raw = bytes.fromhex(mac.replace(":", "").replace("-", ""))
    except ValueError:
        raw = b""
    if len(raw) != 6:
        raise ValueError("control.mac must be a MAC address like aa:bb:cc:dd:ee:ff")
    packet = b"\xff" * 6 + raw * 16
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
        s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
        for _ in range(3):
            for addr in {broadcast, "255.255.255.255"}:
                s.sendto(packet, (addr, 9))
            time.sleep(0.2)


def control_wake(cfg, query):
    c = cfg.get("control", {})
    if not c.get("mac"):
        return False, "control.mac is not set in config.toml"
    send_wol(c["mac"], c.get("broadcast", "255.255.255.255"))
    return True, "Wake-on-LAN packet sent"


def _flag(value):
    return str(value).strip().lower() not in ("", "0", "false", "no", "off")


def control_artmode(cfg, query):
    """Wait until the TV answers (up to ?wait= s), then switch it to Art Mode.

    ?wake=1 also sends a Wake-on-LAN packet at once and again every ?wake_every= s (default 20)
    while the TV does not answer. After a hard power cut the TV ignores the packet for a while
    (2026-12-21: not after 60 s, but after about 4 min), so a single /wake is not enough.
    Default wait: 300 s with wake, 120 s without."""
    host = cfg["tv"]["host"]
    c = cfg.get("control", {})
    wake = _flag(query.get("wake", "0"))
    if wake and not c.get("mac"):
        return False, "?wake=1 needs control.mac in config.toml"
    wait = float(query.get("wait", 300 if wake else 120))
    every = max(5.0, float(query.get("wake_every", 20)))
    t0 = time.monotonic()
    sent = {"n": 0, "at": None}

    def wake_if_due():
        if wake and (sent["at"] is None or time.monotonic() - sent["at"] >= every):
            send_wol(c["mac"], c.get("broadcast", "255.255.255.255"))
            sent["n"] += 1
            sent["at"] = time.monotonic()

    def wol_note():
        return f", {sent['n']} wake packet(s)" if wake else ""

    while not tv_reachable(host):
        wake_if_due()
        if time.monotonic() - t0 > wait:
            hint = "" if wake else " (still off? Wake-on-LAN sent? try ?wake=1)"
            return False, f"TV not reachable within {wait:g} s{wol_note()}{hint}"
        time.sleep(3)
    last = "no answer"
    while True:
        tv = TV(cfg["tv"])
        try:
            mode = tv.call("get_artmode", retries=0, limit=15)
            if mode != "on":
                try:
                    tv.call("set_artmode", "on", retries=0, limit=15)
                except TimeoutError:
                    pass  # the TV may switch without answering - checked below
                tv.close()
                time.sleep(3)
                tv = TV(cfg["tv"])
                mode = tv.call("get_artmode", retries=0, limit=15)
            if mode == "on":
                RUNTIME["paused_until"] = None
                RUNTIME["soon"] = _now() + timedelta(seconds=10)
                return True, f"Art Mode on (after {time.monotonic() - t0:.0f} s{wol_note()})"
            last = f"art mode is {mode!r}"
        except Exception as e:
            last = f"{type(e).__name__}: {e}"
            wake_if_due()  # the port answered but the TV does not (yet): keep waking it
        finally:
            tv.close()
        if time.monotonic() - t0 > wait:
            return False, f"Art Mode not confirmed within {wait:g} s ({last}{wol_note()})"
        time.sleep(5)


def control_standby(cfg, query):
    """Pause the service, then send the power key (?hold=s for a long press)."""
    from samsungtvws import SamsungTVWS
    c, t = cfg.get("control", {}), cfg["tv"]
    hold = float(query.get("hold", c.get("standby_hold_seconds", 0)))
    pause = float(c.get("pause_minutes", 15))
    RUNTIME["paused_until"] = _now() + timedelta(minutes=pause)
    t0 = time.monotonic()
    while RUNTIME["busy"] and time.monotonic() - t0 < 30:  # a running pass stops before its next change
        time.sleep(0.5)
    if not tv_reachable(t["host"]):
        return True, f"TV not reachable (already off?) - service paused for {pause:g} min"
    tv = SamsungTVWS(t["host"], port=8002, token_file=t.get("token_file", "/data/frame_token.txt"),
                     timeout=t.get("timeout", 30), name=t.get("client_name", "pic2frame"))
    try:
        if hold > 0:
            with_timeout(hold + 20, tv.hold_key, "KEY_POWER", hold)
        else:
            with_timeout(20, tv.send_key, "KEY_POWER")
    finally:
        try:
            tv.close()
        except Exception:
            pass
    time.sleep(5)
    after = "not reachable"
    if tv_reachable(t["host"]):
        try:
            art = TV(t)
            after = f"reachable, art mode {art.call('get_artmode', retries=0, limit=15)!r}"
            art.close()
        except Exception as e:
            after = f"reachable ({type(e).__name__})"
    return True, (f"power key sent ({f'held {hold:g} s' if hold > 0 else 'short press'}); "
                  f"5 s later the TV is {after}; service paused for {pause:g} min")


COMMANDS = {"/wake": control_wake, "/artmode": control_artmode, "/standby": control_standby}
_control_lock = threading.Lock()


def start_status_page(port, recent, info):
    """Plain-text status page (the app's 'Open' button in umbrelOS), no secrets.
    POST /wake, /artmode, /standby run the control commands when [control] enabled = true."""
    from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
    from urllib.parse import parse_qsl, urlsplit

    class Handler(BaseHTTPRequestHandler):
        def reply(self, code, text):
            body = (text + "\n").encode("utf-8")
            self.send_response(code)
            self.send_header("Content-Type", "text/plain; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def do_POST(self):
            url = urlsplit(self.path)
            command = COMMANDS.get(url.path.rstrip("/"))
            if command is None:
                return self.reply(404, "unknown command (use /wake, /artmode or /standby)")
            cfg = RUNTIME["cfg"] or {}
            if not cfg.get("control", {}).get("enabled", False):
                return self.reply(403, "control commands are off ([control] enabled = false)")
            if not _control_lock.acquire(blocking=False):  # one command at a time
                return self.reply(409, "busy - another command is still running, try again shortly")
            try:
                ok, text = command(cfg, dict(parse_qsl(url.query)))
            except Exception as e:
                ok, text = False, f"{type(e).__name__}: {e}"
            finally:
                _control_lock.release()
            log.log(logging.INFO if ok else logging.WARNING, "command %s from %s: %s",
                    url.path, self.client_address[0], text)
            self.reply(200 if ok else 503, text)

        def do_GET(self):
            body = "\n".join([f"pic2frame Art Mode scheduler - {datetime.now():%Y-%m-%d %H:%M:%S}", ""]
                              + [f"{k}: {v}" for k, v in info.items()]
                              + ["", "Recent log (newest last):", ""] + list(recent.lines)).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/plain; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def log_message(self, *args):  # no access log
            pass

    try:
        server = ThreadingHTTPServer(("", port), Handler)
    except OSError as e:
        log.warning("status page: cannot listen on port %d (%s) - continuing without it", port, e)
        return
    threading.Thread(target=server.serve_forever, daemon=True).start()
    log.info("status page on port %d", port)


# --------------------------------------------------------------------------- main

def running_version():
    """Version of this code (VERSION file written by the bootstrap) and the version the
    installed docker-compose.yml asks for (PIC2FRAME_VERSION)."""
    vfile = Path(__file__).with_name("VERSION")
    code = vfile.read_text(encoding="utf-8").strip() if vfile.exists() else "dev"
    return code, os.environ.get("PIC2FRAME_VERSION", code)


def load_config(path):
    cfg = tomllib.loads(Path(path).read_text(encoding="utf-8"))
    for section in ("schedule", "sync", "photos"):
        cfg.setdefault(section, {})
    return cfg


def show_status(cfg, state, source):
    now = datetime.now()
    sched = cfg["schedule"]
    season_start, season = current_season(now.date(), cfg["seasons"])
    print(f"now {now:%Y-%m-%d %H:%M}, season {season} (since {season_start}), {current_daypart(now, sched)}")
    print(f"day from {resolve_time(sched.get('day_start', '07:00'), now.date(), sched):%H:%M}, "
          f"night from {resolve_time(sched.get('night_start', '19:00'), now.date(), sched):%H:%M}")
    folders = sorted({f for s in SEASONS if s in cfg.get("groups", {}) for f in group_folders(cfg, s)})
    catalog, offline, online = scan(source, folders, state.catalog)
    source.close()
    print(f"photo source {source}: {'online' if online else 'NOT REACHABLE (last listing shown)'}")
    for folder in folders:
        n = sum(1 for rel in catalog if in_folder(rel, folder))
        print(f"  {folder:12s} {n:5d}{'  (missing)' if folder in offline and online else ''}")
    for s in SEASONS:
        if s in cfg.get("groups", {}):
            want = desired_photos(cfg, s, season_start, catalog)
            print(f"  {s:7s} day {len(want['day']):4d}  night {len(want['night']):4d}")
    print(f"managed photos on the TV (state file): {len(state.uploads)}")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--config", default="/data/config.toml")
    ap.add_argument("--once", action="store_true", help="one sync pass, then exit")
    ap.add_argument("--dry-run", action="store_true", help="read from the TV and the share, change nothing")
    ap.add_argument("--pair", action="store_true",
                    help="pair with the TV (confirm 'Allow' on the TV within 90 s) and save the token")
    ap.add_argument("--status", action="store_true",
                    help="show season, day/night and the photo counts on the share (no TV access)")
    args = ap.parse_args()

    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s",
                        datefmt="%Y-%m-%d %H:%M:%S", stream=sys.stdout)
    logging.getLogger("samsungtvws").setLevel(logging.WARNING)
    # smbprotocol warns about normal connection teardown (e.g. "socket aborted by peer").
    for noisy in ("smbprotocol", "smbclient", "spnego"):
        logging.getLogger(noisy).setLevel(logging.ERROR)
    try:
        import urllib3
        urllib3.disable_warnings()
    except ImportError:
        pass

    # SIGTERM (container stop) -> normal exit; the state is saved after every upload anyway.
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(0))

    config = Path(args.config)
    if not config.exists():
        if args.once or args.status or args.pair or args.dry_run:
            raise SystemExit(f"config file {config} not found")
        # Service mode: wait instead of exiting, so the container does not restart in a loop.
        log.warning("config file %s not found - copy config.example.toml to it and edit it; waiting", config)
        while not config.exists():
            time.sleep(30)
        log.info("config file found")

    cfg = load_config(config)
    state = State(cfg["sync"].get("state_file", "/data/state.json"))

    if args.pair:
        from samsungtvws import SamsungTVWS
        t = cfg["tv"]
        token_file = Path(t.get("token_file", "/data/frame_token.txt"))
        token_file.parent.mkdir(parents=True, exist_ok=True)
        print("Confirm the 'Allow' prompt on the TV now (waiting up to 90 s) ...")
        tv = SamsungTVWS(t["host"], port=8002, token_file=str(token_file), timeout=90,
                         name=t.get("client_name", "pic2frame"))
        try:
            tv.open()
        finally:
            tv.close()
        ok = token_file.exists() and token_file.stat().st_size > 0
        print(f"Paired, token saved to {token_file}" if ok else "No token received - pairing not confirmed?")
        return 0 if ok else 1

    source = make_source(cfg["photos"])
    if args.status:
        show_status(cfg, state, source)
        return 0

    if args.once:
        return 0 if sync(cfg, state, source, args.dry_run) else 1

    interval = int(cfg["schedule"].get("check_minutes", 5)) * 60
    info = {"photos": str(source), "TV": cfg["tv"]["host"], "check every": f"{interval // 60} min",
            "quiet windows": ", ".join(cfg["sync"].get("quiet", [])) or "none",
            "control commands": "on" if cfg.get("control", {}).get("enabled") else "off"}
    port = int(cfg.get("status", {}).get("port", 0))
    if port:
        recent = RecentLog()
        recent.setFormatter(logging.Formatter("%(asctime)s %(levelname)s %(message)s", "%Y-%m-%d %H:%M:%S"))
        logging.getLogger().addHandler(recent)
        start_status_page(port, recent, info)
    RUNTIME["cfg"] = cfg
    code, wanted = running_version()
    info["version"] = code if code == wanted else f"{code} (installed app version {wanted} - code not updated, see log)"
    log.info("pic2frame %s started, photos from %s, checking every %d min", code, source, interval // 60)
    if code != wanted:
        log.warning("running code %s, but the installed app version is %s - the app store copy of %s "
                    "was not found at start", code, wanted, wanted)
    config_mtime = config.stat().st_mtime
    while True:
        # Pick up edits of config.toml without a restart (the status page port is only read at start).
        try:
            mtime = config.stat().st_mtime
            if mtime != config_mtime:
                config_mtime = mtime
                new_cfg = load_config(config)
                new_source = make_source(new_cfg["photos"])
                cfg, source = new_cfg, new_source
                RUNTIME["cfg"] = cfg
                interval = int(cfg["schedule"].get("check_minutes", 5)) * 60
                info.update({"photos": str(source), "TV": cfg["tv"]["host"],
                             "check every": f"{interval // 60} min",
                             "quiet windows": ", ".join(cfg["sync"].get("quiet", [])) or "none",
                             "control commands": "on" if cfg.get("control", {}).get("enabled") else "off"})
                log.info("config reloaded, photos from %s, checking every %d min", source, interval // 60)
        except Exception as e:
            log.error("config %s not reloaded, keeping the previous one (%s: %s)", config, type(e).__name__, e)
        ok = sync(cfg, state, source, args.dry_run)
        info["last pass"] = f"{datetime.now():%Y-%m-%d %H:%M} ({'completed' if ok else 'skipped or interrupted, see log'})"
        info["managed photos on the TV"] = len(state.uploads)
        # Wait for the next pass; /artmode and the boot grace can bring it forward.
        deadline = time.monotonic() + interval
        while time.monotonic() < deadline:
            soon = RUNTIME["soon"]
            if soon and _now() >= soon:
                break
            time.sleep(5)
        RUNTIME["soon"] = None


if __name__ == "__main__":
    sys.exit(main())
