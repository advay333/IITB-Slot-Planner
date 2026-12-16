#!/usr/bin/env python3
"""
IITB Course & Slot Planner Builder
----------------------------------
Zero-dependency single-command build script (Python 3.8+ standard library only).

Usage:
    python build.py

What it does:
1. Scans `source/` for all `.mhtml`, `.html`, and `.htm` course list files saved from ASC.
2. Parses all courses, schedules, tutorials, divisions, categories, venues, and restrictions.
3. If `index.html` already exists, moves it to `archive/index_<YYYY-MM-DD_HH-MM-SS>.html`
   using the timestamp when that old `index.html` was created.
4. Injects the freshly parsed dataset into `src/template.html` to produce a standalone,
   offline-ready, shareable `index.html`.
"""

from __future__ import annotations

import datetime as dt
import email
import json
import os
import re
import shutil
import sys
from collections import defaultdict
from html.parser import HTMLParser
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent
SOURCE_DIR = ROOT_DIR / "source"
TEMPLATE_PATH = ROOT_DIR / "src" / "template.html"
OUTPUT_HTML = ROOT_DIR / "index.html"
ARCHIVE_DIR = ROOT_DIR / "archive"

DEPT_FULL_NAMES = {
    "AE": "Aerospace Engineering",
    "BB": "Biosciences & Bioengineering",
    "CE": "Civil Engineering",
    "CH": "Chemistry",
    "CL": "Chemical Engineering",
    "CM": "Climate Studies",
    "CS": "Computer Science & Engineering",
    "CT": "Centre for Educational Technology",
    "DE": "IDC School of Design",
    "DH": "Koita Centre for Digital Health",
    "DS": "Centre for Machine Intelligence & Data Science",
    "EC": "Economics",
    "EE": "Electrical Engineering",
    "EN": "Energy Science & Engineering",
    "ENT": "Desai Sethi School of Entrepreneurship",
    "ES": "Environmental Science & Engineering",
    "ET": "Educational Technology",
    "GS": "Earth Sciences",
    "HS": "Humanities & Social Sciences",
    "IE": "Industrial Engineering & Operations Research",
    "MA": "Mathematics",
    "ME": "Mechanical Engineering",
    "MG": "Shailesh J. Mehta School of Management",
    "MM": "Metallurgical Engineering & Materials Science",
    "PH": "Physics",
    "PS": "Centre for Policy Studies",
    "SC": "Systems & Control Engineering",
    "TD": "CTARA (Technology Alternatives for Rural Areas)",
}

DAY_INDEX = {"Mon": 0, "Tue": 1, "Wed": 2, "Thu": 3, "Fri": 4, "Sat": 5, "Sun": 6}
MAIN_SLOT_ORDER = ["1", "2", "3", "4", "5", "6", "7", "8", "9", "10", "11", "12", "L", "X", "Unscheduled"]
SCHEDULE_LINE_RE = re.compile(r"^([A-Za-z]{3})-([^-]*)-(\d{2}:\d{2}):\d{2}-(\d{2}:\d{2}):\d{2}-(.*)$")


def decode_bytes(raw: bytes, declared_charset: str = "") -> str:
    """Decode HTML bytes supporting both UTF-8 and Windows-1252 / Latin-1 seamlessly."""
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError:
        cs = (declared_charset or "windows-1252").strip()
        if cs.lower() in ("iso-8859-1", "latin-1", "latin1", "ascii"):
            cs = "windows-1252"
        try:
            return raw.decode(cs, errors="replace")
        except LookupError:
            return raw.decode("windows-1252", errors="replace")


def extract_html_from_file(path: Path) -> str | None:
    """Extract the HTML document containing #myTable from an .mhtml or .html/.htm file."""
    suffix = path.suffix.lower()
    raw_bytes = path.read_bytes()

    if suffix == ".mhtml" or raw_bytes.lstrip().startswith((b"From:", b"MIME-Version:")):
        msg = email.message_from_bytes(raw_bytes)
        fallback_html = None
        for part in msg.walk():
            if part.get_content_type() == "text/html":
                payload = part.get_payload(decode=True)
                if not payload:
                    continue
                charset = part.get_content_charset() or ""
                if b"myTable" in payload:
                    return decode_bytes(payload, charset)
                if b"RunningCourses" in payload and fallback_html is None:
                    fallback_html = decode_bytes(payload, charset)
        return fallback_html

    # Plain .html / .htm file
    m = re.search(br"charset=([A-Za-z0-9_-]+)", raw_bytes[:4096], re.IGNORECASE)
    declared = m.group(1).decode("ascii", errors="ignore") if m else ""
    text = decode_bytes(raw_bytes, declared)
    return text if "myTable" in text else None


class RunningCoursesParser(HTMLParser):
    """Pure-stdlib HTML parser for ASC RunningCourses.jsp tables (including nested popups)."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.in_my_table = False
        self.table_depth = 0
        self.in_my_tbody = False
        self.rows: list[list[dict]] = []
        self.cur_row: list[dict] | None = None
        self.cur_td_idx = -1
        self.cur_td_buf: list[str] = []
        self.cur_href = ""
        self.nested_rows: list[list[str]] = []
        self.cur_nested_row: list[str] | None = None
        self.cur_nested_cell: list[str] | None = None
        self.bold_texts: list[str] = []
        self._in_bold = False
        self._bold_buf: list[str] = []

    def _finish_top_td(self) -> None:
        if self.cur_row is not None and self.cur_td_idx >= 0:
            self.cur_row.append(
                {
                    "text": "".join(self.cur_td_buf),
                    "href": self.cur_href,
                    "nested_rows": self.nested_rows,
                }
            )
        self.cur_td_buf = []
        self.cur_href = ""
        self.nested_rows = []
        self.cur_nested_row = None
        self.cur_nested_cell = None

    def _finish_top_tr(self) -> None:
        self._finish_top_td()
        if self.cur_row:
            self.rows.append(self.cur_row)
        self.cur_row = None
        self.cur_td_idx = -1

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        tag = tag.lower()
        attr_dict = {k.lower(): (v or "") for k, v in attrs}

        if tag == "b":
            self._in_bold = True
            self._bold_buf = []

        if tag == "table":
            if not self.in_my_table:
                if attr_dict.get("id") == "myTable":
                    self.in_my_table = True
                    self.table_depth = 1
            else:
                self.table_depth += 1
            return

        if not self.in_my_table:
            return

        if self.table_depth == 1:
            if tag == "tbody":
                self.in_my_tbody = True
            elif self.in_my_tbody:
                if tag == "tr":
                    if self.cur_row is not None:
                        self._finish_top_tr()
                    self.cur_row = []
                    self.cur_td_idx = -1
                elif tag == "td" and self.cur_row is not None:
                    if self.cur_td_idx >= 0:
                        self._finish_top_td()
                    self.cur_td_idx = len(self.cur_row)
                elif self.cur_td_idx >= 0:
                    if tag == "a" and not self.cur_href and attr_dict.get("href"):
                        self.cur_href = attr_dict["href"].strip()
                    elif tag == "br":
                        self.cur_td_buf.append("\n")
                    elif tag == "hr":
                        self.cur_td_buf.append("\n---HR---\n")
        elif self.table_depth >= 2 and self.in_my_tbody and self.cur_td_idx in (11, 12):
            if tag == "tr":
                self.cur_nested_row = []
            elif tag in ("td", "th") and self.cur_nested_row is not None:
                self.cur_nested_cell = []
            elif tag == "br" and self.cur_nested_cell is not None:
                self.cur_nested_cell.append(" ")

    def handle_endtag(self, tag: str) -> None:
        tag = tag.lower()
        if tag == "b" and self._in_bold:
            self._in_bold = False
            txt = " ".join("".join(self._bold_buf).split())
            if txt:
                self.bold_texts.append(txt)

        if not self.in_my_table:
            return

        if tag == "table":
            if self.table_depth == 1:
                if self.cur_row is not None:
                    self._finish_top_tr()
                self.in_my_table = False
                self.in_my_tbody = False
            self.table_depth -= 1
            return

        if self.table_depth == 1 and self.in_my_tbody:
            if tag == "tbody":
                if self.cur_row is not None:
                    self._finish_top_tr()
                self.in_my_tbody = False
            elif tag == "tr" and self.cur_row is not None:
                self._finish_top_tr()
            elif tag == "td" and self.cur_td_idx >= 0:
                self._finish_top_td()
                self.cur_td_idx = -1
        elif self.table_depth >= 2 and self.in_my_tbody and self.cur_td_idx in (11, 12):
            if tag in ("td", "th") and self.cur_nested_cell is not None and self.cur_nested_row is not None:
                cell_txt = " ".join("".join(self.cur_nested_cell).split())
                self.cur_nested_row.append(cell_txt)
                self.cur_nested_cell = None
            elif tag == "tr" and self.cur_nested_row is not None:
                if any(self.cur_nested_row):
                    self.nested_rows.append(self.cur_nested_row)
                self.cur_nested_row = None

    def handle_data(self, data: str) -> None:
        if self._in_bold:
            self._bold_buf.append(data)
        if not self.in_my_table or not self.in_my_tbody:
            return
        if self.table_depth == 1 and self.cur_td_idx >= 0:
            self.cur_td_buf.append(data)
        elif self.table_depth >= 2 and self.cur_td_idx in (11, 12) and self.cur_nested_cell is not None:
            self.cur_nested_cell.append(data)


def norm_ws(text: str) -> str:
    return " ".join(text.replace("\xa0", " ").split())


def clean_room(room: str) -> str:
    r = norm_ws(room)
    r = re.sub(r"^Class\s*Room\s*:\s*", "", r, flags=re.IGNORECASE)
    return r


def normalize_category(cat: str) -> str:
    c = norm_ws(cat).rstrip(".")
    if not c:
        return "Uncategorized"
    if "STEM" in c.upper():
        return "Interdisciplinary STEM"
    if "HASMED" in c.upper():
        return "Interdisciplinary HASMED"
    if "ADVANCED" in c.upper():
        return "Advanced Course"
    return c


def infer_main_slot_from_subslot(subslot: str, declared_head: str) -> str:
    s = subslot.strip().upper()
    if s.startswith("L"):
        return "L"
    if s.startswith("X"):
        return "X"
    m = re.match(r"^(\d+)", s)
    if m:
        return m.group(1)
    if declared_head:
        return declared_head
    return "L"


def to_minutes(hhmm: str) -> int:
    h, m = hhmm.split(":")
    return int(h) * 60 + int(m)


def parse_instructors(raw: str) -> list[dict[str, str]]:
    out: list[dict[str, str]] = []
    seen: set[str] = set()
    for line in raw.splitlines():
        s = norm_ws(line)
        if not s:
            continue
        role = ""
        m = re.match(r"^([A-Za-z])\s*-\s*(?:-\s*)?(.*)$", s)
        if m:
            role, name = m.group(1).upper(), norm_ws(m.group(2))
        else:
            name = s
        if name and name not in seen:
            seen.add(name)
            out.append({"name": name, "role": role})
    return out


def parse_venue(raw: str) -> tuple[list[str], str]:
    lines = [norm_ws(ln) for ln in raw.splitlines() if norm_ws(ln)]
    duration = "FullSemester"
    rooms: list[str] = []
    for ln in lines:
        if ln in ("FullSemester", "FirstHalf", "SecondHalf") or "Semester" in ln or "Half" in ln:
            duration = ln
        else:
            cr = clean_room(ln)
            if cr and cr not in rooms:
                rooms.append(cr)
    return rooms, duration


def parse_restrictions(nested_rows: list[list[str]]) -> list[dict[str, str]]:
    rules: list[dict[str, str]] = []
    for row in nested_rows:
        if len(row) >= 6:
            if row[0].lower() == "course code" and row[1].lower() == "batch year":
                continue
            rule = {
                "batch": row[1],
                "dept": row[2],
                "program": row[3],
                "allowed": row[4],
                "overridable": row[5],
            }
            if rule not in rules:
                rules.append(rule)
    return rules


def parse_div_def(nested_rows: list[list[str]]) -> str:
    parts: list[str] = []
    for row in nested_rows:
        joined = " ".join(c for c in row if c).strip()
        if not joined:
            continue
        low = joined.lower()
        if low.startswith("section detail for course") or low == "close":
            continue
        if joined not in parts:
            parts.append(joined)
    return " | ".join(parts)


def format_semester_title(banner: str) -> str:
    m = re.search(r"year\s+([0-9]{4}-[0-9]{4})\s+and\s+semester\s+(\d+)", banner, re.IGNORECASE)
    if not m:
        return banner or "Upcoming Semester"
    yr, sem = m.group(1), m.group(2)
    sem_names = {"1": "Autumn", "2": "Spring", "3": "Summer"}
    sname = sem_names.get(sem, f"Semester {sem}")
    return f"{sname} {yr} (Sem {sem})"


def slot_sort_key(slot: str) -> tuple[int, str]:
    if slot in MAIN_SLOT_ORDER:
        return (MAIN_SLOT_ORDER.index(slot), slot)
    if slot.isdigit():
        return (int(slot), slot)
    return (99, slot)


def build_dataset() -> dict:
    if not SOURCE_DIR.exists():
        raise FileNotFoundError(f"Source directory not found: {SOURCE_DIR}")

    source_files = sorted(
        p for p in SOURCE_DIR.iterdir()
        if p.is_file() and p.suffix.lower() in (".mhtml", ".html", ".htm")
    )
    if not source_files:
        raise FileNotFoundError(f"No .mhtml/.html/.htm files found in {SOURCE_DIR}")

    raw_rows: list[dict] = []
    banners: list[str] = []
    dept_prefixes: dict[str, set[str]] = defaultdict(set)

    for sf in source_files:
        dept_key = sf.stem.upper()
        html = extract_html_from_file(sf)
        if not html:
            print(f"  [WARN] Skipping {sf.name}: no #myTable course table found.")
            continue

        parser = RunningCoursesParser()
        parser.feed(html)
        for b in parser.bold_texts:
            if "running courses" in b.lower() and b not in banners:
                banners.append(b)

        print(f"  Parsed {sf.name:<12} -> {len(parser.rows):>3} rows")

        for cells in parser.rows:
            if len(cells) < 12:
                continue
            code = norm_ws(cells[2]["text"])
            if not code:
                continue
            m_pref = re.match(r"^([A-Za-z]+)", code)
            prefix = m_pref.group(1).upper() if m_pref else dept_key
            dept_prefixes[dept_key].add(prefix)

            row_type = norm_ws(cells[1]["text"]).lower() or "timetable"
            name = norm_ws(cells[3]["text"])
            course_type = norm_ws(cells[4]["text"]) or "Theory"
            raw_cat = norm_ws(cells[5]["text"])
            instructors = parse_instructors(cells[6]["text"])
            venue_rooms, duration = parse_venue(cells[7]["text"])
            division = norm_ws(cells[9]["text"])
            reg_limit = norm_ws(cells[10]["text"])
            restrictions = parse_restrictions(cells[11]["nested_rows"])
            div_def = parse_div_def(cells[12]["nested_rows"]) if len(cells) > 12 else ""

            slot_cell_text = cells[8]["text"]
            if "---HR---" in slot_cell_text:
                s_head, s_tail = slot_cell_text.split("---HR---", 1)
            else:
                s_head, s_tail = slot_cell_text, ""
            slot_head = norm_ws(s_head)
            sched_lines = [norm_ws(ln) for ln in s_tail.splitlines() if norm_ws(ln)]

            raw_rows.append(
                {
                    "dept": dept_key,
                    "prefix": prefix,
                    "row_type": row_type,
                    "code": code,
                    "href": cells[2]["href"],
                    "name": name,
                    "course_type": course_type,
                    "raw_cat": raw_cat,
                    "instructors": instructors,
                    "venue_rooms": venue_rooms,
                    "duration": duration,
                    "slot_head": slot_head,
                    "sched_lines": sched_lines,
                    "division": division,
                    "reg_limit": reg_limit,
                    "restrictions": restrictions,
                    "div_def": div_def,
                }
            )

    # Inherit category across all rows of the same course code if some rows (e.g. tutorials) left it blank
    code_category: dict[str, str] = {}
    for r in raw_rows:
        if r["raw_cat"] and r["code"] not in code_category:
            code_category[r["code"]] = normalize_category(r["raw_cat"])

    # Group into offerings by (code, division)
    grouped: dict[tuple[str, str], list[dict]] = defaultdict(list)
    for r in raw_rows:
        grouped[(r["code"], r["division"])].append(r)

    offerings: list[dict] = []
    all_l_subslots: set[str] = set()
    all_x_subslots: set[str] = set()

    for (code, division), rows in sorted(grouped.items(), key=lambda kv: (kv[0][0], kv[0][1])):
        # Sort so 'timetable' rows come before 'tutorial' rows for primary metadata
        rows_sorted = sorted(rows, key=lambda x: (0 if x["row_type"] == "timetable" else 1))
        first = rows_sorted[0]

        depts = sorted({r["dept"] for r in rows_sorted})
        primary_dept = first["dept"]
        name = first["name"]
        course_type = first["course_type"]
        category = code_category.get(code, "Uncategorized")
        href = next((r["href"] for r in rows_sorted if r["href"]), "")
        reg_limit = next((r["reg_limit"] for r in rows_sorted if r["reg_limit"]), "")
        div_def = next((r["div_def"] for r in rows_sorted if r["div_def"]), "")

        # Merge instructors
        inst_map: dict[str, dict[str, str]] = {}
        for r in rows_sorted:
            for inst in r["instructors"]:
                if inst["name"] not in inst_map:
                    inst_map[inst["name"]] = inst
        instructors = list(inst_map.values())

        # Merge venues & durations
        venues: list[str] = []
        durations: list[str] = []
        for r in rows_sorted:
            for vr in r["venue_rooms"]:
                if vr not in venues:
                    venues.append(vr)
            if r["duration"] and r["duration"] not in durations:
                durations.append(r["duration"])
        primary_duration = durations[0] if durations else "FullSemester"

        # Merge restrictions
        restrictions: list[dict[str, str]] = []
        for r in rows_sorted:
            for rule in r["restrictions"]:
                if rule not in restrictions:
                    restrictions.append(rule)

        # Parse & deduplicate weekly sessions (collapsing identical-time tutorial room splits)
        # Key: (day, subSlot, start, end, duration, kind)
        session_rooms: dict[tuple[str, str, str, str, str, str], list[str]] = {}
        session_main_slot: dict[tuple[str, str, str, str, str, str], str] = {}
        declared_slots: list[str] = []
        lecture_slots: list[str] = []

        for r in rows_sorted:
            sh = r["slot_head"]
            is_tut = r["row_type"] == "tutorial"
            kind = "tutorial" if is_tut else ("lab" if course_type.lower() == "lab" or sh == "L" else "lecture")

            if sh and sh not in declared_slots:
                declared_slots.append(sh)
            if sh and not is_tut and sh not in lecture_slots:
                lecture_slots.append(sh)

            for ln in r["sched_lines"]:
                m = SCHEDULE_LINE_RE.match(ln)
                if not m:
                    continue
                day, subslot, st, et, room_raw = m.groups()
                subslot = subslot.strip()
                inferred_main = infer_main_slot_from_subslot(subslot, sh)
                if inferred_main == "L" and not is_tut:
                    kind_eff = "lab" if course_type.lower() == "lab" else kind
                else:
                    kind_eff = kind

                key = (day, subslot, st, et, r["duration"] or primary_duration, kind_eff)
                if key not in session_rooms:
                    session_rooms[key] = []
                    session_main_slot[key] = inferred_main
                cr = clean_room(room_raw)
                if cr and cr not in session_rooms[key]:
                    session_rooms[key].append(cr)

        sessions: list[dict] = []
        inferred_main_slots: set[str] = set()
        subslots_set: set[str] = set()

        for key, rooms in session_rooms.items():
            day, subslot, st, et, dur, kind_eff = key
            ms = session_main_slot[key]
            inferred_main_slots.add(ms)
            if subslot:
                subslots_set.add(subslot)
                if ms == "L" or subslot.upper().startswith("L"):
                    all_l_subslots.add(subslot)
                elif ms == "X" or subslot.upper().startswith("X"):
                    all_x_subslots.add(subslot)
            for rm in rooms:
                if rm not in venues and len(rooms) <= 2:
                    venues.append(rm)
            sessions.append(
                {
                    "day": day,
                    "dayIdx": DAY_INDEX.get(day, 0),
                    "subSlot": subslot,
                    "mainSlot": ms,
                    "start": st,
                    "end": et,
                    "startMin": to_minutes(st),
                    "endMin": to_minutes(et),
                    "duration": dur,
                    "kind": kind_eff,
                    "rooms": rooms,
                }
            )

        sessions.sort(key=lambda s: (s["dayIdx"], s["startMin"], s["subSlot"]))

        if not sessions:
            main_slots = ["Unscheduled"]
            primary_slot = "Unscheduled"
        else:
            # Combine declared & inferred main slots (handles CS 108 swapped 3/7 and DE 250 blank head -> L)
            combined_slots = set(inferred_main_slots) | {s for s in declared_slots if s}
            main_slots = sorted(combined_slots, key=slot_sort_key)
            # Pick primary slot from lecture sessions or declared lecture slot
            lec_session_slots = sorted(
                {s["mainSlot"] for s in sessions if s["kind"] != "tutorial"},
                key=slot_sort_key,
            )
            if lec_session_slots:
                primary_slot = lec_session_slots[0]
            elif lecture_slots:
                primary_slot = lecture_slots[0]
            else:
                primary_slot = main_slots[0]

        if division == "":
            div_type = "Regular"
        elif division == "M":
            div_type = "Minor"
        else:
            div_type = "Section"

        offerings.append(
            {
                "id": f"{code}::{division}",
                "code": code,
                "prefix": first["prefix"],
                "name": name,
                "dept": primary_dept,
                "depts": depts,
                "division": division,
                "divisionType": div_type,
                "courseType": course_type,
                "category": category,
                "duration": primary_duration,
                "durations": durations,
                "instructors": instructors,
                "venues": venues,
                "regLimit": reg_limit,
                "href": href,
                "mainSlots": main_slots,
                "primarySlot": primary_slot,
                "subSlots": sorted(subslots_set),
                "sessions": sessions,
                "hasRestrictions": len(restrictions) > 0,
                "restrictions": restrictions,
                "divDef": div_def,
            }
        )

    # Build department metadata
    dept_counts: dict[str, int] = defaultdict(int)
    for off in offerings:
        for d in off["depts"]:
            dept_counts[d] += 1

    departments: list[dict] = []
    for d_key in sorted(dept_prefixes.keys()):
        prefs = sorted(dept_prefixes[d_key])
        # Identify distinct non-seminar sub-prefixes (e.g. SI in MA, SOM & IWE in MG, DEP in DE)
        notable = [p for p in prefs if p != d_key and p != f"{d_key}S"]
        if notable:
            short_label = f"{d_key} ({', '.join([p for p in prefs if not p.endswith('S') or p == d_key])})"
        else:
            short_label = d_key
        departments.append(
            {
                "id": d_key,
                "label": short_label,
                "fullName": DEPT_FULL_NAMES.get(d_key, d_key),
                "prefixes": prefs,
                "count": dept_counts[d_key],
            }
        )

    now = dt.datetime.now()
    banner = banners[0] if banners else "Running Courses"

    return {
        "meta": {
            "title": format_semester_title(banner),
            "banner": banner,
            "generatedAt": now.strftime("%Y-%m-%d_%H-%M-%S"),
            "generatedAtDisplay": now.strftime("%d %b %Y, %I:%M %p"),
            "sourceFilesCount": len(source_files),
            "rawRowsCount": len(raw_rows),
            "offeringsCount": len(offerings),
            "uniqueCoursesCount": len({o["code"] for o in offerings}),
        },
        "departments": departments,
        "slots": {
            "main": MAIN_SLOT_ORDER,
            "subL": sorted(all_l_subslots),
            "subX": sorted(all_x_subslots),
        },
        "offerings": offerings,
    }


def extract_old_build_timestamp(html_path: Path) -> str:
    """
    Determine when an existing index.html was created:
    1. Prefer the embedded <meta name="build-created-at" content="YYYY-MM-DD_HH-MM-SS"> tag.
    2. Fall back to the filesystem creation timestamp (st_ctime on Windows / st_mtime fallback).
    """
    try:
        head_chunk = html_path.read_text(encoding="utf-8", errors="ignore")[:4096]
        m = re.search(r'<meta\s+name="build-created-at"\s+content="([^"]+)"', head_chunk)
        if m:
            ts = re.sub(r"[^0-9A-Za-z_-]", "_", m.group(1).strip())
            if ts:
                return ts
    except OSError:
        pass

    stat = html_path.stat()
    ctime = getattr(stat, "st_birthtime", None) or stat.st_ctime or stat.st_mtime
    return dt.datetime.fromtimestamp(ctime).strftime("%Y-%m-%d_%H-%M-%S")


def archive_existing_output(output_path: Path) -> Path | None:
    """Move existing output HTML into archive/ with its creation date & time in the filename."""
    if not output_path.exists():
        return None

    ARCHIVE_DIR.mkdir(parents=True, exist_ok=True)
    created_ts = extract_old_build_timestamp(output_path)
    stem = output_path.stem
    suffix = output_path.suffix

    dest = ARCHIVE_DIR / f"{stem}_{created_ts}{suffix}"
    counter = 1
    while dest.exists():
        dest = ARCHIVE_DIR / f"{stem}_{created_ts}_{counter}{suffix}"
        counter += 1

    shutil.move(str(output_path), str(dest))
    return dest


def main() -> int:
    print("=== IITB Course & Slot Planner Builder ===")
    print(f"Scanning source folder: {SOURCE_DIR}")
    dataset = build_dataset()
    meta = dataset["meta"]
    print(
        f"Summary: {meta['uniqueCoursesCount']} unique courses | "
        f"{meta['offeringsCount']} offerings | "
        f"{meta['sourceFilesCount']} department files | "
        f"{meta['title']}"
    )

    if not TEMPLATE_PATH.exists():
        print(f"[ERROR] UI template not found at {TEMPLATE_PATH}", file=sys.stderr)
        return 1

    template_html = TEMPLATE_PATH.read_text(encoding="utf-8")

    # Escape '</script>' inside JSON safely so embedded HTML never breaks script tags
    json_payload = json.dumps(dataset, ensure_ascii=False, separators=(",", ":")).replace(
        "</", "<\\/"
    )

    rendered = (
        template_html.replace("__BUILD_CREATED_AT__", meta["generatedAt"])
        .replace("__SEMESTER_TITLE__", meta["title"])
        .replace("/*__PLANNER_DATA__*/null", json_payload)
    )

    archived_path = archive_existing_output(OUTPUT_HTML)
    if archived_path:
        print(f"Archived previous planner -> {archived_path.relative_to(ROOT_DIR)}")

    OUTPUT_HTML.write_text(rendered, encoding="utf-8")
    size_kb = OUTPUT_HTML.stat().st_size / 1024
    print(f"Generated new planner     -> {OUTPUT_HTML.name} ({size_kb:.1f} KB)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
