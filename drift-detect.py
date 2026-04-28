#!/usr/bin/env python3
"""
drift-detect: Track every change on your Linux system in real-time.

A lightweight daemon that watches critical system paths and translates
raw filesystem events into human-readable reports.

Usage:
    sudo python3 drift-detect.py                    # watch /etc (default)
    sudo python3 drift-detect.py /etc /opt /home    # watch multiple paths
    sudo python3 drift-detect.py --log changes.log  # also write to file

Requires: Python 3.7+, Linux, root (for watching system paths)
Install:  pip install inotify-simple
"""

import os
import sys
import time
import json
import hashlib
import argparse
import subprocess
import difflib
from pathlib import Path
from datetime import datetime
from collections import defaultdict

try:
    from inotify_simple import INotify, flags
except ImportError:
    print("Missing dependency. Run: pip install inotify-simple")
    sys.exit(1)


# ─── Colors for terminal output ─────────────────────────────────────────────

class C:
    RED     = "\033[91m"
    GREEN   = "\033[92m"
    YELLOW  = "\033[93m"
    BLUE    = "\033[94m"
    MAGENTA = "\033[95m"
    CYAN    = "\033[96m"
    DIM     = "\033[2m"
    BOLD    = "\033[1m"
    RESET   = "\033[0m"


# ─── File content snapshot ───────────────────────────────────────────────────

class FileSnapshot:
    """Stores the content/hash of a file so we can diff later."""

    def __init__(self, path):
        self.path = path
        self.content = None
        self.hash = None
        self.stat = None
        self.exists = False
        self._capture()

    def _capture(self):
        try:
            p = Path(self.path)
            if p.exists() and p.is_file():
                self.exists = True
                self.stat = p.stat()
                # Only read text files under 1MB
                if self.stat.st_size < 1_000_000:
                    try:
                        self.content = p.read_text(errors="replace")
                        self.hash = hashlib.md5(self.content.encode()).hexdigest()
                    except (PermissionError, OSError):
                        self.content = None
                        self.hash = None
        except (OSError, PermissionError):
            pass

    def diff_against(self, newer):
        """Return a human-readable diff between this snapshot and a newer one."""
        if self.content is None or newer.content is None:
            return None

        if self.hash == newer.hash:
            return None

        old_lines = self.content.splitlines(keepends=True)
        new_lines = newer.content.splitlines(keepends=True)

        diff = list(difflib.unified_diff(
            old_lines, new_lines,
            fromfile=f"before",
            tofile=f"after",
            lineterm=""
        ))

        if not diff:
            return None
        return diff


# ─── Event formatter ─────────────────────────────────────────────────────────

class EventFormatter:
    """Turns raw inotify events into human-readable reports."""

    # Batch events within this window (seconds) to group related changes
    BATCH_WINDOW = 0.5

    def __init__(self, log_file=None):
        self.log_file = log_file
        self.event_count = 0

    def format_event(self, timestamp, event_type, filepath, diff_lines=None,
                     old_perms=None, new_perms=None):
        """Format a single event into a human-readable block."""

        self.event_count += 1
        ts = timestamp.strftime("%Y-%m-%d %H:%M:%S")

        # Choose icon and color based on event type
        icons = {
            "MODIFIED":  (C.YELLOW, "~"),
            "CREATED":   (C.GREEN,  "+"),
            "DELETED":   (C.RED,    "-"),
            "MOVED_TO":  (C.CYAN,   ">"),
            "MOVED_FROM":(C.RED,    "<"),
            "ATTRIB":    (C.MAGENTA,"*"),
        }
        color, icon = icons.get(event_type, (C.DIM, "?"))

        # Build output
        lines = []
        lines.append("")
        lines.append(f"{C.DIM}{'─' * 70}{C.RESET}")
        lines.append(
            f"  {color}{C.BOLD}[{icon}] {event_type}{C.RESET}"
            f"  {C.DIM}{ts}{C.RESET}"
        )
        lines.append(f"  {C.BOLD}{filepath}{C.RESET}")

        # Show permission changes
        if old_perms and new_perms and old_perms != new_perms:
            lines.append(
                f"  {C.MAGENTA}permissions: {old_perms} → {new_perms}{C.RESET}"
            )

        # Show content diff
        if diff_lines:
            lines.append(f"  {C.DIM}{'·' * 50}{C.RESET}")
            shown = 0
            for line in diff_lines:
                if shown >= 30:
                    remaining = len(diff_lines) - shown
                    lines.append(f"  {C.DIM}... ({remaining} more lines){C.RESET}")
                    break
                line = line.rstrip('\n')
                if line.startswith('+++') or line.startswith('---'):
                    lines.append(f"  {C.DIM}{line}{C.RESET}")
                elif line.startswith('@@'):
                    lines.append(f"  {C.CYAN}{line}{C.RESET}")
                elif line.startswith('+'):
                    lines.append(f"  {C.GREEN}{line}{C.RESET}")
                elif line.startswith('-'):
                    lines.append(f"  {C.RED}{line}{C.RESET}")
                else:
                    lines.append(f"  {C.DIM}{line}{C.RESET}")
                shown += 1

        output = "\n".join(lines)
        print(output)

        # Also write to log file (without color codes)
        if self.log_file:
            plain = output
            for attr in vars(C):
                if not attr.startswith('_'):
                    plain = plain.replace(getattr(C, attr), '')
            with open(self.log_file, 'a') as f:
                f.write(plain + "\n")

        return output


# ─── Watcher ─────────────────────────────────────────────────────────────────

class DriftDetector:
    """
    Watches directories for changes using inotify.
    Reports what changed, when, and shows diffs for text files.
    """

    # Flags we care about
    WATCH_FLAGS = (
        flags.CREATE |
        flags.DELETE |
        flags.MODIFY |
        flags.MOVED_FROM |
        flags.MOVED_TO |
        flags.ATTRIB |
        flags.CLOSE_WRITE
    )

    def __init__(self, paths, log_file=None, ignore_patterns=None):
        self.inotify = INotify()
        self.formatter = EventFormatter(log_file=log_file)
        self.wd_to_path = {}          # watch descriptor → directory path
        self.snapshots = {}           # filepath → FileSnapshot
        self.ignore_patterns = ignore_patterns or [
            '.swp', '.swx', '~', '.tmp', '.lock', '.pid',
            '__pycache__', '.pyc'
        ]

        # Add watches for all paths recursively
        for path in paths:
            self._add_watches_recursive(path)

        # Take initial snapshot of all watched files
        self._initial_snapshot()

    def _should_ignore(self, filepath):
        """Skip temporary/editor files."""
        name = os.path.basename(filepath)
        return any(name.endswith(pat) for pat in self.ignore_patterns)

    def _add_watches_recursive(self, path):
        """Add inotify watches to a directory and all subdirectories."""
        path = os.path.abspath(path)
        if not os.path.isdir(path):
            print(f"{C.RED}Error: {path} is not a directory{C.RESET}")
            return

        try:
            wd = self.inotify.add_watch(path, self.WATCH_FLAGS)
            self.wd_to_path[wd] = path
        except (PermissionError, OSError) as e:
            print(f"{C.DIM}  skip: {path} ({e}){C.RESET}")
            return

        # Watch subdirectories
        try:
            for entry in os.scandir(path):
                if entry.is_dir(follow_symlinks=False):
                    self._add_watches_recursive(entry.path)
        except (PermissionError, OSError):
            pass

    def _initial_snapshot(self):
        """Snapshot all existing files in watched directories."""
        count = 0
        for wd, dirpath in self.wd_to_path.items():
            try:
                for entry in os.scandir(dirpath):
                    if entry.is_file(follow_symlinks=False):
                        filepath = entry.path
                        if not self._should_ignore(filepath):
                            self.snapshots[filepath] = FileSnapshot(filepath)
                            count += 1
            except (PermissionError, OSError):
                pass
        return count

    def _handle_event(self, event_flags, filepath):
        """Process a single inotify event."""

        if self._should_ignore(filepath):
            return

        now = datetime.now()
        flag_names = [f.name for f in flags.from_mask(event_flags)]

        # ── File modified or closed after write ──
        if 'CLOSE_WRITE' in flag_names or 'MODIFY' in flag_names:
            old_snap = self.snapshots.get(filepath)
            new_snap = FileSnapshot(filepath)

            # Skip if nothing actually changed
            if old_snap and old_snap.hash and new_snap.hash:
                if old_snap.hash == new_snap.hash:
                    return

            diff_lines = None
            if old_snap:
                diff_lines = old_snap.diff_against(new_snap)

            old_perms = None
            new_perms = None
            if old_snap and old_snap.stat and new_snap.stat:
                old_perms = oct(old_snap.stat.st_mode)[-3:]
                new_perms = oct(new_snap.stat.st_mode)[-3:]

            self.formatter.format_event(
                timestamp=now,
                event_type="MODIFIED",
                filepath=filepath,
                diff_lines=diff_lines,
                old_perms=old_perms,
                new_perms=new_perms,
            )

            # Update snapshot
            self.snapshots[filepath] = new_snap

        # ── File created ──
        elif 'CREATE' in flag_names:
            new_snap = FileSnapshot(filepath)
            self.snapshots[filepath] = new_snap

            # If it's a new directory, watch it too
            if os.path.isdir(filepath):
                self._add_watches_recursive(filepath)
                self.formatter.format_event(
                    timestamp=now,
                    event_type="CREATED",
                    filepath=filepath + "/",
                )
            else:
                self.formatter.format_event(
                    timestamp=now,
                    event_type="CREATED",
                    filepath=filepath,
                )

        # ── File deleted ──
        elif 'DELETE' in flag_names:
            old_snap = self.snapshots.pop(filepath, None)
            self.formatter.format_event(
                timestamp=now,
                event_type="DELETED",
                filepath=filepath,
            )

        # ── File moved in ──
        elif 'MOVED_TO' in flag_names:
            new_snap = FileSnapshot(filepath)
            self.snapshots[filepath] = new_snap
            self.formatter.format_event(
                timestamp=now,
                event_type="MOVED_TO",
                filepath=filepath,
            )

        # ── File moved out ──
        elif 'MOVED_FROM' in flag_names:
            self.snapshots.pop(filepath, None)
            self.formatter.format_event(
                timestamp=now,
                event_type="MOVED_FROM",
                filepath=filepath,
            )

        # ── Attribute change (permissions, ownership) ──
        elif 'ATTRIB' in flag_names:
            old_snap = self.snapshots.get(filepath)
            new_snap = FileSnapshot(filepath)

            old_perms = None
            new_perms = None
            if old_snap and old_snap.stat and new_snap.stat:
                old_perms = oct(old_snap.stat.st_mode)[-3:]
                new_perms = oct(new_snap.stat.st_mode)[-3:]
                if old_perms == new_perms:
                    # No visible change, skip noise
                    return

            self.formatter.format_event(
                timestamp=now,
                event_type="ATTRIB",
                filepath=filepath,
                old_perms=old_perms,
                new_perms=new_perms,
            )
            self.snapshots[filepath] = new_snap

    def run(self):
        """Main event loop."""

        watched_dirs = len(self.wd_to_path)
        watched_files = len(self.snapshots)

        print(f"""
{C.BOLD}╔══════════════════════════════════════════════════════════════════════╗
║                                                                      ║
║   {C.CYAN}drift-detect{C.RESET}{C.BOLD}                                                    ║
║   {C.DIM}Real-time system change tracker{C.RESET}{C.BOLD}                                  ║
║                                                                      ║
╚══════════════════════════════════════════════════════════════════════╝{C.RESET}

  {C.DIM}Watching:{C.RESET}  {watched_dirs} directories, {watched_files} files
  {C.DIM}Paths:{C.RESET}    {', '.join(self.wd_to_path.values())[:60]}
  {C.DIM}Started:{C.RESET}  {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}

  {C.DIM}Waiting for changes... (Ctrl+C to stop){C.RESET}
""")

        try:
            while True:
                # Read events (blocks until something happens)
                events = self.inotify.read(timeout=1000)

                for event in events:
                    # Resolve full path
                    dirpath = self.wd_to_path.get(event.wd)
                    if dirpath is None:
                        continue

                    if event.name:
                        filepath = os.path.join(dirpath, event.name)
                    else:
                        filepath = dirpath

                    self._handle_event(event.mask, filepath)

        except KeyboardInterrupt:
            print(f"\n\n{C.DIM}Stopped. Tracked {self.formatter.event_count} changes.{C.RESET}\n")


# ─── CLI ─────────────────────────────────────────────────────────────────────

def main():
    parser = argparse.ArgumentParser(
        description="drift-detect: Track every change on your Linux system.",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="""
Examples:
  sudo python3 drift-detect.py                     # Watch /etc
  sudo python3 drift-detect.py /etc /opt            # Watch multiple paths
  sudo python3 drift-detect.py --log drift.log      # Save to file
  sudo python3 drift-detect.py /home/user/.config   # Watch user configs

Try it:
  Terminal 1:  sudo python3 drift-detect.py /etc
  Terminal 2:  echo "# test" >> /etc/some-config-file
  Watch Terminal 1 show exactly what changed.
        """
    )
    parser.add_argument(
        "paths", nargs="*", default=["/etc"],
        help="Directories to watch (default: /etc)"
    )
    parser.add_argument(
        "--log", "-l", default=None,
        help="Also write changes to this log file"
    )
    args = parser.parse_args()

    # Check if running as root (needed for /etc)
    if os.geteuid() != 0:
        for p in args.paths:
            if p.startswith("/etc") or p.startswith("/opt") or p.startswith("/usr"):
                print(f"{C.YELLOW}Warning: Watching {p} may require root. "
                      f"Run with sudo for full access.{C.RESET}\n")

    # Validate paths
    valid_paths = []
    for p in args.paths:
        if os.path.isdir(p):
            valid_paths.append(p)
        else:
            print(f"{C.RED}Skipping {p}: not a directory{C.RESET}")

    if not valid_paths:
        print(f"{C.RED}No valid directories to watch.{C.RESET}")
        sys.exit(1)

    detector = DriftDetector(paths=valid_paths, log_file=args.log)
    detector.run()


if __name__ == "__main__":
    main()
