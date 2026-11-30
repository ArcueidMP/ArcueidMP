#!/usr/bin/env python3
"""Build the SVG assets for the ArcueidMP profile README.

The illustrated spreads embed the fan artwork in art/ so GitHub can serve each
scene as one self-contained image. Text is shaped with HarfBuzz in
Source Serif 4, Inter and Shippori Mincho. Repeated glyphs reuse one outline.
The information panels have light and dark palettes and compact reading layouts.
The glass moon beside the calendar follows the phase on the UTC build day.

Live numbers (repository stars, languages, contributions, the year's daily
contribution counts, recent public commits and merged pull requests) come
from the GitHub API at build time and are cached in data/live.json so an API
outage never produces an empty card. Only public data is ever requested. The
daily counts are drawn as a night sky, one star per day. The 3D contribution
map below it is not built here; it comes from yoshi389111/github-profile-3d-contrib
in the same workflow. The GitHub Readme Stats cards are cached in assets/snapshot/.

Usage:  python scripts/build.py            # edit profile.toml first
"""
from __future__ import annotations

import base64
import datetime as dt
import json
import math
import os
import random
import re
import shutil
import subprocess
import sys
import tomllib
import urllib.request
from http.client import HTTPException
from pathlib import Path
from urllib.parse import urlencode
from xml.etree import ElementTree

import uharfbuzz as hb
from fontTools.pens.svgPathPen import SVGPathPen
from fontTools.pens.transformPen import TransformPen
from fontTools.ttLib import TTFont

ROOT = Path(__file__).resolve().parent.parent
FONT_DIR = ROOT / "scripts" / "fonts"
ASSET_DIR = ROOT / "assets"
DATA_FILE = ROOT / "data" / "live.json"

W = 880          # design width of a full spread
COMPACT = 400    # reading width for phones
LAYOUTS = ((W, ""), (COMPACT, "-compact"))
PAD = 40         # horizontal gutter
RIGHT = W - PAD  # right edge for right-aligned text
LOG_ROWS = 4     # entries shown in the recent-activity ledger

# The title screen and the illuminated glass moon share this base palette.
THEMES = {
    "light": {
        "bg": "#eff7fc", "bg2": "#e1f1fa", "surface": "#f8fcff", "text": "#122d47", "soft": "#294761",
        "muted": "#445e75", "accent": "#006e89", "label": "#0b537d",
        "rule": "#c2dce9", "rule2": "#82b3c8", "red": "#ab3050",
        "glass": ["#6490bd", "#86c6e4", "#c6f0fc", "#f8feff"],
        "glass_full": ["#ecc9c0", "#f3dad3", "#f9ebe7", "#fffaf8"],
        "facet": "#244a91", "facet_op": 0.34, "rim": "#244a91", "rim_op": 0.75, "crack": "#244a91",
        "glow_op": 0.10, "night": False,
    },
    "dark": {
        "bg": "#071528", "bg2": "#102b49", "surface": "#0c2037", "text": "#eefaff", "soft": "#c2d9e9",
        "muted": "#9fb9d2", "accent": "#6de5fa", "label": "#9aeafe",
        "rule": "#24455e", "rule2": "#416b84", "red": "#ff8296",
        "glass": ["#123566", "#237caa", "#8ddfff", "#edfcff"],
        "glass_full": ["#4a1a1d", "#9c3328", "#e5704f", "#ffe2d8"],
        "facet": "#d6e4ff", "facet_op": 0.16, "rim": "#cfe0ff", "rim_op": 0.4, "crack": "#eef4ff",
        "glow_op": 0.34, "night": True,
    },
}

# Each chapter has a paper, text and accent colour in both viewing modes.
# Quieter text and rules are mixed from the same inks by chapter_palette().
CHAPTER_COLOURS = {
    "snapshot": {"light": ("#fcf4f4", "#38252e", "#94334e"), "dark": ("#241b25", "#fff0ed", "#f39ca9")},
    "research": {"light": ("#fbf4e9", "#392b24", "#80501e"), "dark": ("#2b211f", "#fbeedb", "#eac182")},
    "work":     {"light": ("#f6f2fa", "#342a40", "#694581"), "dark": ("#251e30", "#f4ebfa", "#d1afe5")},
    "log":      {"light": ("#eff7f3", "#203a34", "#276851"), "dark": ("#14282a", "#e8f5ec", "#9bdbc1")},
    "activity": {"light": ("#f2f2fb", "#292940", "#595688"), "dark": ("#181b34", "#eeedff", "#bcb9ff")},
    "relief":   {"light": ("#f0f5ee", "#23362e", "#486851"), "dark": ("#142727", "#edf5e6", "#edc987")},
}

# GitHub linguist colours for the language dot on project rows.
LANG_COLOURS = {
    "TypeScript": "#3178c6", "JavaScript": "#f1e05a", "Python": "#3572A5", "C": "#555555",
    "C++": "#f34b7d", "Rust": "#dea584", "Go": "#00ADD8", "Java": "#b07219", "HTML": "#e34c26",
    "CSS": "#663399", "Shell": "#89e051", "Jupyter Notebook": "#DA5B0B", "Kotlin": "#A97BFF",
    "TeX": "#3D6117",
}

TABULAR = {"tnum": True}  # lining, equal-width figures for dates and counts


# --------------------------------------------------------------------------- text engine


def num(v: float, places: int = 2) -> str:
    s = f"{v:.{places}f}".rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def escape(s: str) -> str:
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace('"', "&quot;")


class Face:
    """A font file that can shape a string and hand out glyph outlines."""

    def __init__(self, tag: str, path: Path):
        self.tag = tag
        self.tt = TTFont(path)
        self.upm = self.tt["head"].unitsPerEm
        self.glyphs = self.tt.getGlyphSet()
        self.order = self.tt.getGlyphOrder()
        self.cmap = self.tt.getBestCmap()
        self.font = hb.Font(hb.Face(hb.Blob.from_file_path(str(path))))

    def supports(self, text: str) -> bool:
        """True when every character has a glyph in the (Latin-only) subset."""
        return all(ord(ch) in self.cmap for ch in text)

    def shape(self, text: str, size: float, tracking: float = 0.0, features: dict | None = None):
        buf = hb.Buffer()
        buf.add_str(text)
        buf.guess_segment_properties()
        hb.shape(self.font, buf, {"kern": True, "liga": True, "calt": True, **(features or {})})
        scale = size / self.upm
        track = tracking * size
        x = 0.0
        placed = []
        for info, pos in zip(buf.glyph_infos, buf.glyph_positions):
            placed.append((self.order[info.codepoint], x + pos.x_offset * scale, pos.y_offset * scale))
            x += pos.x_advance * scale + track
        width = max(0.0, x - track) if placed else 0.0
        return placed, width

    def width(self, text: str, size: float, tracking: float = 0.0, features: dict | None = None) -> float:
        return self.shape(text, size, tracking, features)[1]

    def outline(self, glyph: str, size: float) -> str:
        scale = size / self.upm
        pen = SVGPathPen(self.glyphs, ntos=lambda v: num(v, 1 if size < 20 else 2))
        self.glyphs[glyph].draw(TransformPen(pen, (scale, 0, 0, -scale, 0, 0)))
        return pen.getCommands()

    def wrap(self, text: str, size: float, max_width: float, max_lines: int = 2) -> list[str]:
        """Greedy word wrap; the last permitted line is ellipsized if text remains."""
        words = text.split()
        lines: list[str] = []
        current: list[str] = []
        for i, word in enumerate(words):
            if current and self.width(" ".join(current + [word]), size) > max_width:
                if len(lines) == max_lines - 1:
                    return lines + [self.ellipsize(" ".join(words[i - len(current):]), size, max_width)]
                lines.append(" ".join(current))
                current = [word]
            else:
                current.append(word)
        if current:
            lines.append(" ".join(current))
        # never end a line on a bare "&": carry it down to the words it joins
        for i in range(len(lines) - 1):
            if lines[i].endswith(" &") and self.width("& " + lines[i + 1], size) <= max_width:
                lines[i], lines[i + 1] = lines[i][:-2], "& " + lines[i + 1]
        return lines

    def ellipsize(self, text: str, size: float, max_width: float) -> str:
        if self.width(text, size) <= max_width:
            return text
        words = text.split()
        while len(words) > 1:
            words.pop()
            candidate = " ".join(words).rstrip(",.;:") + "…"
            if self.width(candidate, size) <= max_width:
                return candidate
        return text


class Fonts:
    def __init__(self):
        self.display = Face("d", FONT_DIR / "SourceSerif4-Display.ttf")       # wght 540, opsz 60
        self.serif = Face("s", FONT_DIR / "SourceSerif4-Text.ttf")            # wght 540, opsz 20
        self.serif_regular = Face("r", FONT_DIR / "SourceSerif4-TextRegular.ttf")
        self.sans = Face("i", FONT_DIR / "Inter-Regular.ttf")
        self.sans_medium = Face("m", FONT_DIR / "Inter-Medium.ttf")
        self.sans_bold = Face("b", FONT_DIR / "Inter-Bold.ttf")               # wght 720, the eyebrow weight
        self.mincho = Face("j", FONT_DIR / "ShipporiMincho-Medium.ttf")       # subset to profile.toml's Japanese
        self.mincho_bold = Face("k", FONT_DIR / "ShipporiMincho-ExtraBold.ttf")


class Canvas:
    """One SVG asset: collects glyph definitions and body markup."""

    def __init__(self, f: Fonts, t: dict):
        self.f = f
        self.t = t
        self.defs: dict[str, str] = {}
        self.extra_defs: list[str] = []  # gradients, filters, clip paths
        self.css: list[str] = []
        self.body: list[str] = []

    def add(self, markup: str) -> None:
        self.body.append(markup)

    def define(self, markup: str) -> None:
        self.extra_defs.append(markup)

    def style(self, css: str) -> None:
        self.css.append(css)

    # -- text ---------------------------------------------------------------
    def text(self, face: Face, text: str, x: float, y: float, size: float, fill: str, *,
             tracking: float = 0.0, anchor: str = "start", features: dict | None = None) -> str:
        placed, width = face.shape(text, size, tracking, features)
        if anchor == "end":
            x -= width
        elif anchor == "middle":
            x -= width / 2
        uses = []
        for glyph, gx, gy in placed:
            gid = f"{face.tag}{num(size, 1)}-{glyph}".replace(".", "_")
            if gid not in self.defs:
                d = face.outline(glyph, size)
                self.defs[gid] = f'<path id="{gid}" d="{d}"/>' if d else ""
            if self.defs[gid]:
                uses.append(f'<use href="#{gid}" x="{num(x + gx)}" y="{num(y - gy)}"/>')
        return f'<g fill="{fill}">{"".join(uses)}</g>' if uses else ""

    def eyebrow(self, text: str, x: float, y: float, fill: str, size: float = 11.5, anchor: str = "start") -> str:
        return self.text(self.f.sans_bold, text.upper(), x, y, size, fill, tracking=0.13, anchor=anchor)

    # -- primitives ---------------------------------------------------------
    @staticmethod
    def hrule(y: float, colour: str, x1: float = PAD, x2: float = RIGHT, width: float = 1) -> str:
        return f'<rect x="{num(x1)}" y="{num(y)}" width="{num(x2 - x1)}" height="{num(width)}" fill="{colour}"/>'

    # -- output -------------------------------------------------------------
    def render(self, height: float, title: str, bg: str | None = None, width: int = W) -> str:
        rect = f'<rect width="{width}" height="{num(height)}" fill="{bg}"/>' if bg else ""
        defs = "".join(d for d in self.defs.values() if d) + "".join(self.extra_defs)
        css = f"<style>{''.join(self.css)}</style>" if self.css else ""
        return (
            f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{num(height)}" '
            f'viewBox="0 0 {width} {num(height)}" role="img" aria-label="{escape(title)}">'
            f"<title>{escape(title)}</title>{css}<defs>{defs}</defs>{rect}{''.join(self.body)}</svg>\n"
        )


# --------------------------------------------------------------------------- live data


def http_json(url: str, headers: dict | None = None, data: bytes | None = None, timeout: int = 20):
    req = urllib.request.Request(url, data=data,
                                 headers={"User-Agent": "ArcueidMP-profile-build", **(headers or {})})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.load(resp)


def github_token() -> str | None:
    """GITHUB_TOKEN in CI; locally, borrow the gh CLI's token if it is logged in."""
    if os.environ.get("GITHUB_TOKEN"):
        return os.environ["GITHUB_TOKEN"]
    if shutil.which("gh"):
        try:
            out = subprocess.run(["gh", "auth", "token"], capture_output=True, text=True, timeout=10)
            if out.returncode == 0 and out.stdout.strip():
                return out.stdout.strip()
        except (OSError, subprocess.SubprocessError):
            pass
    return None


ACTIVITY_QUERY = """
query($login: String!, $search: String!) {
  user(login: $login) {
    contributionsCollection {
      totalCommitContributions
      contributionCalendar {
        totalContributions
        weeks { contributionDays { date contributionCount } }
      }
    }
    repositories(first: 20, privacy: PUBLIC, ownerAffiliations: OWNER, isFork: false,
                 orderBy: {field: PUSHED_AT, direction: DESC}) {
      nodes {
        nameWithOwner
        defaultBranchRef { target { ... on Commit {
          history(first: 6) { nodes {
            oid messageHeadline committedDate author { user { login } }
            associatedPullRequests(first: 3) { nodes { number repository { nameWithOwner } } }
          } }
        } } }
      }
    }
  }
  search(query: $search, type: ISSUE, first: 8) {
    nodes { ... on PullRequest {
      number title mergedAt repository { nameWithOwner isPrivate }
    } }
  }
}
"""

MERGE_COMMIT = re.compile(r"^Merge (pull request|branch|remote-tracking branch) ")
PR_SUFFIX = re.compile(r"\s*\(#(\d+)\)$")


def recent_activity(login: str, data: dict) -> list[dict]:
    """Merge public commits and merged pull requests into one dated list, newest first."""
    entries: list[dict] = []
    seen_titles: set[str] = set()
    seen_prs: set[tuple[str, int]] = set()
    for pr in data["search"]["nodes"]:
        if not pr or pr["repository"]["isPrivate"] or not pr.get("mergedAt"):
            continue
        seen_titles.add(pr["title"].strip().lower())
        seen_prs.add((pr["repository"]["nameWithOwner"], pr["number"]))
        entries.append({"date": pr["mergedAt"][:10], "repo": pr["repository"]["nameWithOwner"],
                        "kind": "pull request · merged", "text": pr["title"].strip(),
                        "fallback": f"Pull request #{pr['number']} merged"})
    for repo in data["user"]["repositories"]["nodes"]:
        branch = repo.get("defaultBranchRef")
        if not branch:
            continue
        for commit in branch["target"]["history"]["nodes"]:
            author = (commit.get("author") or {}).get("user") or {}
            headline = commit["messageHeadline"].strip()
            if author.get("login") != login or MERGE_COMMIT.match(headline):
                continue
            # Skip commits a listed merged PR already tells the story of. GitHub links every
            # commit that arrived through a PR, whether squashed, rebased or merged; the
            # "(#N)" suffix and the title are fallbacks for commits it has not linked.
            prs = {(pr["repository"]["nameWithOwner"], pr["number"])
                   for pr in (commit.get("associatedPullRequests") or {}).get("nodes", []) if pr}
            if suffix := PR_SUFFIX.search(headline):
                prs.add((repo["nameWithOwner"], int(suffix.group(1))))
            if prs & seen_prs or PR_SUFFIX.sub("", headline).lower() in seen_titles:
                continue
            entries.append({"date": commit["committedDate"][:10], "repo": repo["nameWithOwner"],
                            "kind": "commit", "text": headline, "fallback": f"Commit {commit['oid'][:7]}"})
    entries.sort(key=lambda e: e["date"], reverse=True)
    return entries[:LOG_ROWS + 2]


def fetch_live(cfg: dict) -> dict:
    prev = json.loads(DATA_FILE.read_text(encoding="utf-8")) if DATA_FILE.exists() else {}
    live = {k: prev.get(k) for k in ("github_user", "repos", "contributions", "activity", "calendar")}
    login = cfg["links"]["github"]
    headers = {"Accept": "application/vnd.github+json"}
    token = github_token()
    if token:
        headers["Authorization"] = f"Bearer {token}"

    try:  # public repositories only, whatever token is in use
        repos = http_json(f"https://api.github.com/users/{login}/repos?per_page=100&type=owner", headers)
        own = [r for r in repos if not r.get("fork")]
        languages: dict[str, int] = {}
        for r in own:
            if r.get("language"):
                languages[r["language"]] = languages.get(r["language"], 0) + 1
        live["github_user"] = {
            "public_repos": len(own),
            "stars": sum(r["stargazers_count"] for r in own),
            "languages": sorted(languages, key=lambda k: (-languages[k], k)),
        }
        live["repos"] = {
            r["full_name"]: {"stars": r["stargazers_count"], "language": r.get("language"),
                             "pushed_at": r["pushed_at"][:10]}
            for r in repos
        }
    except Exception as exc:  # noqa: BLE001 - any failure falls back to the cache
        print(f"warning: github repos unavailable ({exc}); using cached values", file=sys.stderr)

    if token:
        variables = {"login": login, "search": f"author:{login} is:pr is:public is:merged sort:updated-desc"}
        try:
            body = json.dumps({"query": ACTIVITY_QUERY, "variables": variables}).encode()
            data = http_json("https://api.github.com/graphql", headers, body)["data"]
            coll = data["user"]["contributionsCollection"]
            live["contributions"] = {
                "total": coll["contributionCalendar"]["totalContributions"],
                "commits": coll["totalCommitContributions"],
            }
            live["activity"] = recent_activity(login, data)
            days = [d for w in coll["contributionCalendar"]["weeks"] for d in w["contributionDays"]]
            live["calendar"] = {"start": days[0]["date"], "counts": [d["contributionCount"] for d in days]}
        except Exception as exc:  # noqa: BLE001
            print(f"warning: activity unavailable ({exc}); using cached values", file=sys.stderr)
    else:
        print("note: no GitHub token; contributions and activity use cached values", file=sys.stderr)

    # Only move the "synced" date when a number actually changed. The calendar is left
    # out: its window slides every day, and a new contribution moves the total anyway.
    def core(d: dict) -> str:
        return json.dumps({k: d.get(k) for k in ("github_user", "repos", "contributions", "activity")},
                          sort_keys=True)

    today = utc_today().isoformat()
    live["changed_at"] = prev.get("changed_at", today) if core(live) == core(prev) else today
    DATA_FILE.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(live, indent=2, ensure_ascii=False)
    # keep arrays of plain numbers (the year of daily counts) on one line rather than 371
    text = re.sub(r"\[\s*(\d+(?:,\s*\d+)*)\s*\]",
                  lambda m: "[" + ", ".join(n.strip() for n in m.group(1).split(",")) + "]", text)
    DATA_FILE.write_text(text + "\n", encoding="utf-8")
    return live


def snapshot_svg(root: ElementTree.Element, card: str) -> str:
    """Describe the displayed values. The service sometimes puts stars in the commits description."""
    def visible(field: str) -> str:
        node = root.find(f".//*[@data-testid='{field}']")
        value = " ".join("".join(node.itertext()).split()) if node is not None else ""
        if not value:
            raise ValueError(f"missing {card} field: {field}")
        return value

    title = visible("header")
    if card == "stats":
        title += " — rank " + visible("rank-circle")
        fields = (("Stars", "stars"), ("Commits", "commits"), ("Pull requests", "prs"), ("Issues", "issues"))
        summary = ". ".join(f"{label} {visible(field)}" for label, field in fields) + "."
    else:
        summary = ", ".join(n.text.strip() for n in root.findall(".//*[@data-testid='lang-name']") if n.text)
        if not summary:
            raise ValueError("missing language breakdown")
    ns = "http://www.w3.org/2000/svg"
    ElementTree.register_namespace("", ns)
    for tag, value in (("title", title), ("desc", summary)):
        node = root.find(f"{{{ns}}}{tag}")
        if node is None:
            node = ElementTree.SubElement(root, f"{{{ns}}}{tag}")
        node.set("id", tag + "Id")
        node.text = value
    root.set("aria-labelledby", "titleId")
    root.set("aria-describedby", "descId")
    svg = ElementTree.tostring(root, encoding="unicode")
    return "\n".join(line.rstrip() for line in svg.splitlines()) + "\n"


def refresh_snapshot(login: str) -> None:
    """Keep the last good light/dark pair if the public card service is unavailable."""
    directory = ASSET_DIR / "snapshot"
    directory.mkdir(exist_ok=True)
    api = "https://github-readme-stats-one-bice.vercel.app/api"
    cards = (
        ("stats", "", {"show_icons": "true", "include_all_commits": "true", "hide": "contribs"}, "rank-circle"),
        ("languages", "/top-langs/", {"layout": "compact", "langs_count": 8,
                                      "custom_title": "Languages in my repos"}, "lang-name"),
    )
    for name, route, options, marker in cards:
        paths = {theme: directory / f"{name}-{theme}.svg" for theme in THEMES}
        variants = {}
        try:
            for theme, path in paths.items():
                # Garnet for the account, amethyst for languages. Linguist owns the bar colours.
                palette = chapter_palette("snapshot" if name == "stats" else "work", theme)
                query = {"username": login, **options, "border_radius": 1, "disable_animations": "true",
                         "bg_color": palette["surface"][1:], "text_color": palette["text"][1:],
                         "title_color": palette["label"][1:], "icon_color": palette["accent"][1:],
                         "border_color": palette["rule2"][1:], "ring_color": palette["accent"][1:]}
                with urllib.request.urlopen(f"{api}{route}?{urlencode(query)}", timeout=20) as response:
                    svg = response.read().decode("utf-8").strip()
                root = ElementTree.fromstring(svg)
                # The service can return an error card with HTTP 200.
                content = root.find(f".//*[@data-testid='{marker}']")
                if root.tag != "{http://www.w3.org/2000/svg}svg" or content is None:
                    raise ValueError(f"missing {name} card content")
                variants[path] = snapshot_svg(root, name)
        except (OSError, HTTPException, ValueError, ElementTree.ParseError) as exc:
            if not all(path.is_file() for path in paths.values()):
                raise
            print(f"warning: {name} snapshot unavailable ({exc}); keeping cached cards", file=sys.stderr)
            continue
        for path, svg in variants.items():
            path.write_text(svg, encoding="utf-8", newline="\n")


def utc_today() -> dt.date:
    """The build day. Everything dated (the moon, "synced") uses UTC, as the workflow does,
    so a local build agrees with CI."""
    return dt.datetime.now(dt.timezone.utc).date()


def pretty_date(iso: str, year: bool = True) -> str:
    d = dt.date.fromisoformat(iso)
    return f"{d.day} {d.strftime('%b %Y' if year else '%b')}"


# --------------------------------------------------------------------------- the glass moon
#
# "A piece of blue glass moon": a faceted glass disc with one shard chipped out
# and floating beside it, shaded to the real phase of the moon on the build day.
# The geometry is seeded, so it only changes when the code does.

PHASE_NAMES = [(0, "New moon"), (90, "First quarter"), (180, "Full moon"), (270, "Last quarter")]


def moon_phase(day: dt.date) -> dict:
    """The moon at 12:00 UTC on `day`.

    The phase angle uses the leading terms of Meeus, Astronomical Algorithms
    eq. 48.4; that is good to about 0.1 degree, i.e. within minutes of the
    published phase times, which is plenty for a picture.
    """
    noon = dt.datetime(day.year, day.month, day.day, 12, tzinfo=dt.timezone.utc)
    T = (noon - dt.datetime(2000, 1, 1, 12, tzinfo=dt.timezone.utc)).total_seconds() / 86400 / 36525
    D = 297.8501921 + 445267.1114034 * T   # mean elongation of the moon
    M = 357.5291092 + 35999.0502909 * T    # sun's mean anomaly
    Mp = 134.9633964 + 477198.8675055 * T  # moon's mean anomaly

    def s(deg: float) -> float:
        return math.sin(math.radians(deg))

    i = (180 - D - 6.289 * s(Mp) + 2.100 * s(M) - 1.274 * s(2 * D - Mp)
         - 0.658 * s(2 * D) - 0.214 * s(2 * Mp) - 0.110 * s(D))
    elong = (180 - i) % 360  # 0 new, 90 first quarter, 180 full, 270 last quarter
    # a principal phase is named for about a day either side (the moon moves ~12.2 deg a day)
    name = next((n for a, n in PHASE_NAMES if min(abs(elong - a), 360 - abs(elong - a)) < 12.2), None)
    if name is None and elong < 180:
        name = "Waxing " + ("crescent" if elong < 90 else "gibbous")
    elif name is None:
        name = "Waning " + ("gibbous" if elong < 270 else "crescent")
    return {"lit": (1 - math.cos(math.radians(elong))) / 2, "waning": elong >= 180,
            "name": name, "full": name == "Full moon"}


def delaunay(pts: list[tuple[float, float]]) -> list[tuple[int, int, int]]:
    """Bowyer-Watson triangulation; plenty fast for the few dozen points of the moon."""
    n = len(pts)
    P = pts + [(-1e4, -1e4), (1e4, -1e4), (0.0, 1e4)]

    def circumcircle(t):
        (ax, ay), (bx, by), (cx, cy) = P[t[0]], P[t[1]], P[t[2]]
        d = 2 * (ax * (by - cy) + bx * (cy - ay) + cx * (ay - by))
        a2, b2, c2 = ax * ax + ay * ay, bx * bx + by * by, cx * cx + cy * cy
        ux = (a2 * (by - cy) + b2 * (cy - ay) + c2 * (ay - by)) / d
        uy = (a2 * (cx - bx) + b2 * (ax - cx) + c2 * (bx - ax)) / d
        return ux, uy, (ax - ux) ** 2 + (ay - uy) ** 2

    tris = {(n, n + 1, n + 2): circumcircle((n, n + 1, n + 2))}
    for i, (px, py) in enumerate(pts):
        bad = [t for t, (ux, uy, r2) in tris.items() if (px - ux) ** 2 + (py - uy) ** 2 < r2]
        edges: dict[tuple[int, int], int] = {}
        for t in bad:
            for e in ((t[0], t[1]), (t[1], t[2]), (t[2], t[0])):
                key = (min(e), max(e))
                edges[key] = edges.get(key, 0) + 1
            del tris[t]
        for (a, b), count in edges.items():
            if count == 1:  # the boundary of the cavity
                tris[(a, b, i)] = circumcircle((a, b, i))
    return [t for t in tris if max(t) < n]


def glass_moon(r: float = 100, seed: int = 7) -> dict:
    """Facets (in disc-centred coordinates), the chipped shard and the cracks around it."""
    rnd = random.Random(seed)
    # Rim points sit outside the disc so the clip path cuts the outer facets; their
    # radius is jittered because exactly co-circular points make the in-circle test unstable.
    pts = []
    for k in range(22):
        a = 2 * math.pi * k / 22 + rnd.uniform(-0.08, 0.08)
        rr = r * 1.08 * (1 + rnd.uniform(-0.025, 0.025))
        pts.append((rr * math.cos(a), rr * math.sin(a)))
    for _ in range(5000):
        if len(pts) >= 60:
            break
        rr, a = r * 0.97 * math.sqrt(rnd.random()), rnd.uniform(0, 2 * math.pi)
        p = (rr * math.cos(a), rr * math.sin(a))
        if all(math.dist(p, q) > 15 for q in pts):
            pts.append(p)

    facets = []
    for t in delaunay(pts):
        poly = [pts[i] for i in t]
        gx, gy = sum(p[0] for p in poly) / 3, sum(p[1] for p in poly) / 3
        nx, ny = gx / r, gy / r  # each facet takes the sphere's normal at its centroid
        facets.append({"poly": poly, "c": (gx, gy), "n": (nx, ny, math.sqrt(max(0.0, 1 - nx * nx - ny * ny))),
                       "jitter": rnd.uniform(-0.08, 0.08), "inside": all(math.hypot(*p) < r * 0.97 for p in poly)})

    def area(p):
        return abs((p[1][0] - p[0][0]) * (p[2][1] - p[0][1]) - (p[2][0] - p[0][0]) * (p[1][1] - p[0][1])) / 2

    def sliver(p):  # longest edge squared over area: high for thin, shard-like triangles
        return max(math.dist(p[i], p[(i + 1) % 3]) for i in range(3)) ** 2 / max(area(p), 1)

    # the shard: the thinnest mid-sized facet near the lit upper-left limb
    target = (-0.62 * r, -0.56 * r)
    near = sorted((fc for fc in facets if fc["inside"] and 90 < area(fc["poly"]) < 260),
                  key=lambda fc: math.dist(fc["c"], target))[:5]
    shard = max(near, key=lambda fc: sliver(fc["poly"]))

    cracks = []
    sx, sy = shard["c"]
    for k, bend in enumerate((0.1, 0.8, -0.5)):  # one crack from each corner of the chip
        x, y = shard["poly"][k]
        ang = math.atan2(y - sy, x - sx) * 0.4 + bend
        path = [(x, y)]
        for _ in range(rnd.randint(7, 12)):
            ang += rnd.uniform(-0.45, 0.45)
            step = rnd.uniform(7, 13)
            x, y = x + step * math.cos(ang), y + step * math.sin(ang)
            path.append((x, y))
        cracks.append(path)
    return {"r": r, "facets": facets, "shard": shard, "cracks": cracks}


def mix(a: str, b: str, k: float) -> str:
    ca = [int(a[i:i + 2], 16) for i in (1, 3, 5)]
    cb = [int(b[i:i + 2], 16) for i in (1, 3, 5)]
    return "#" + "".join(f"{round(x + (y - x) * k):02x}" for x, y in zip(ca, cb))


def chapter_palette(chapter: str, theme: str) -> dict:
    base = THEMES[theme]
    if chapter not in CHAPTER_COLOURS:
        return base
    paper, ink, accent = CHAPTER_COLOURS[chapter][theme]
    return {
        **base, "surface": paper, "text": ink, "accent": accent, "label": accent,
        "bg": paper, "bg2": mix(paper, accent, .12), "soft": mix(ink, paper, .15),
        "muted": mix(ink, paper, .23), "rule": mix(paper, accent, .28), "rule2": mix(paper, accent, .58),
    }


def ramp(stops: list[str], v: float) -> str:
    v = min(max(v, 0.0), 1.0) * (len(stops) - 1)
    i = min(int(v), len(stops) - 2)
    return mix(stops[i], stops[i + 1], v - i)


def poly_path(poly, dx: float = 0, dy: float = 0) -> str:
    return "M" + "L".join(f"{num(x + dx, 1)},{num(y + dy, 1)}" for x, y in poly) + "Z"


def shadow_path(cx: float, cy: float, r: float, lit: float, waning: bool) -> str:
    """The unlit part of the disc: one limb plus the terminator, a half-ellipse of
    x-radius r*|1-2*lit|. The shadow is on the right of a waning moon."""
    rx = r * abs(1 - 2 * lit)
    gibbous = lit > 0.5
    limb = 1 if waning else 0
    terminator = (0 if gibbous else 1) if waning else (1 if gibbous else 0)
    return (f"M{num(cx)},{num(cy - r)}A{num(r)},{num(r)} 0 0 {limb} {num(cx)},{num(cy + r)}"
            f"A{num(rx)},{num(r)} 0 0 {terminator} {num(cx)},{num(cy - r)}Z")


MOON = glass_moon()

# Perpetual motion lives in CSS so prefers-reduced-motion can switch it off;
# without motion the cracks are simply drawn and the glint is parked off the disc.
MOON_CSS = (
    ".glint{transform:translateX(300px)}"
    "@media (prefers-reduced-motion:no-preference){"
    ".glow{animation:glow 7s ease-in-out infinite}"
    ".glint{animation:glint 9s cubic-bezier(.4,0,.2,1) 1.2s infinite both}"
    ".shard{animation:bob 6s ease-in-out infinite}"
    ".crack{stroke-dasharray:1;animation:crack 1.4s cubic-bezier(.3,.6,.2,1) both}"
    ".tw{animation:twinkle 4.5s ease-in-out infinite}"
    "@keyframes glow{50%{opacity:.7}}"
    "@keyframes glint{0%{transform:translateX(-260px)}28%,100%{transform:translateX(260px)}}"
    "@keyframes bob{50%{transform:translate(-2px,-5px)}}"
    "@keyframes crack{from{stroke-dashoffset:1}to{stroke-dashoffset:0}}"
    "@keyframes twinkle{50%{opacity:.25}}}"
)


def draw_moon(c: Canvas, cx: float, cy: float, phase: dict) -> str:
    """Markup for the glow, the shaded glass disc (id "moon", reusable via <use>) and the shard."""
    t, m = c.t, MOON
    r = m["r"]
    stops = t["glass_full"] if phase["full"] else t["glass"]
    glow = t["red"] if phase["full"] else t["accent"]
    # ink lines turn vermilion with the paper moon; on the night sky they stay pale
    red_ink = phase["full"] and not t["night"]
    facet_ink = t["red"] if red_ink else t["facet"]
    rim_ink = t["red"] if red_ink else t["rim"]
    crack_ink = t["red"] if red_ink else t["crack"]
    # sunlight from above and from the lit side: the right while waxing, the left while waning
    light = (-0.52 if phase["waning"] else 0.52, -0.6, 0.6)
    norm = math.hypot(*light)

    def facet_fill(fc: dict) -> str:
        lambert = max(0.0, sum(a * b for a, b in zip(fc["n"], light)) / norm)
        return ramp(stops, 0.3 + 0.7 * lambert + fc["jitter"])

    c.style(MOON_CSS)
    c.define(f'<radialGradient id="glow"><stop offset="0" stop-color="{glow}" stop-opacity="{t["glow_op"]}"/>'
             f'<stop offset="0.55" stop-color="{glow}" stop-opacity="{num(t["glow_op"] * 0.3)}"/>'
             f'<stop offset="1" stop-color="{glow}" stop-opacity="0"/></radialGradient>')
    c.define(f'<linearGradient id="glint" x1="0" y1="0" x2="1" y2="0"><stop offset="0" stop-color="#fff" stop-opacity="0"/>'
             f'<stop offset="0.5" stop-color="#fff" stop-opacity="{0.38 if t["night"] else 0.7}"/>'
             f'<stop offset="1" stop-color="#fff" stop-opacity="0"/></linearGradient>')
    c.define(f'<clipPath id="disc"><circle cx="{num(cx)}" cy="{num(cy)}" r="{num(r)}"/></clipPath>')
    c.define('<filter id="soft" x="-20%" y="-20%" width="140%" height="140%"><feGaussianBlur stdDeviation="5"/></filter>')

    out = [f'<circle class="glow" cx="{num(cx)}" cy="{num(cy)}" r="{num(r * 1.75)}" fill="url(#glow)"/>']
    body = [f'<path d="{poly_path(fc["poly"], cx, cy)}" fill="{facet_fill(fc)}"/>' for fc in m["facets"]]
    edges = "".join(f'<path d="{poly_path(fc["poly"], cx, cy)}"/>' for fc in m["facets"])
    body.append(f'<g fill="none" stroke="{facet_ink}" stroke-opacity="{t["facet_op"]}" stroke-width="0.6" '
                f'stroke-linejoin="round">{edges}</g>')
    night_side = shadow_path(cx, cy, r + 2, phase["lit"], phase["waning"])
    if t["night"]:
        body.append(f'<path d="{night_side}" fill="{t["bg"]}" fill-opacity="0.62" filter="url(#soft)"/>')
    else:  # engraved: hatching plus a faint wash
        c.define(f'<pattern id="hatch" width="4" height="4" patternUnits="userSpaceOnUse" patternTransform="rotate(45)">'
                 f'<rect width="1" height="4" fill="{t["accent"]}" fill-opacity="0.32"/></pattern>')
        body.append(f'<path d="{night_side}" fill="url(#hatch)" filter="url(#soft)"/>'
                    f'<path d="{night_side}" fill="{t["accent"]}" fill-opacity="0.07" filter="url(#soft)"/>')
    body.append(f'<path d="{poly_path(m["shard"]["poly"], cx, cy)}" fill="{t["bg"]}" stroke="{rim_ink}" '
                f'stroke-opacity="0.5" stroke-width="0.8" stroke-linejoin="round"/>')
    for k, crack in enumerate(m["cracks"]):
        d = "M" + "L".join(f"{num(x + cx, 1)},{num(y + cy, 1)}" for x, y in crack)
        body.append(f'<path class="crack" style="animation-delay:{0.8 + k * 0.25:.2f}s" pathLength="1" d="{d}" '
                    f'fill="none" stroke="{crack_ink}" stroke-opacity="0.6" stroke-width="0.8" stroke-linecap="round"/>')
    body.append(f'<g class="glint"><rect x="{num(cx - 30)}" y="{num(cy - r - 40)}" width="60" height="{num(2 * r + 80)}" '
                f'fill="url(#glint)" transform="rotate(22 {num(cx)} {num(cy)})"/></g>')
    out.append(f'<g id="moon" clip-path="url(#disc)">{"".join(body)}</g>')
    out.append(f'<circle cx="{num(cx)}" cy="{num(cy)}" r="{num(r)}" fill="none" stroke="{rim_ink}" '
               f'stroke-opacity="{t["rim_op"]}"/>')

    # the piece of glass that came away, drifting off the upper-left limb
    sx, sy = m["shard"]["c"]
    local = [(x - sx, y - sy) for x, y in m["shard"]["poly"]]
    out.append(f'<g transform="translate({num(cx + sx - 36)} {num(cy + sy - 40)})"><g class="shard">'
               f'<path transform="rotate(-14) scale(1.15)" d="{poly_path(local)}" fill="{ramp(stops, 0.95)}" '
               f'stroke="{rim_ink}" stroke-opacity="0.8" stroke-width="0.8" stroke-linejoin="round"/></g></g>')
    return "".join(out)


# --------------------------------------------------------------------------- assets


def sky_backdrop(c: Canvas, height: float) -> None:
    t = c.t
    c.define(f'<linearGradient id="sky" x2="0" y2="1"><stop stop-color="{t["bg"]}"/>'
             f'<stop offset="1" stop-color="{t["bg2"]}"/></linearGradient>')
    c.add(f'<rect width="{W}" height="{num(height)}" fill="url(#sky)"/>')


def selection_line(c: Canvas, x: int, y: int, length: int, colour: str) -> None:
    """The fine cyan highlight running through a selected menu entry."""
    c.define(f'<linearGradient id="selection"><stop stop-color="{colour}"/>'
             f'<stop offset=".55" stop-color="{colour}" stop-opacity=".7"/>'
             f'<stop offset="1" stop-color="{colour}" stop-opacity="0"/></linearGradient>')
    c.add(f'<rect x="{x}" y="{y - 2}" width="{length}" height="5" fill="url(#selection)" opacity=".12"/>'
          f'<rect x="{x}" y="{y}" width="{length}" height="1" fill="url(#selection)"/>'
          f'<path d="M{x - 6} {y}l5 -1 1 -6 1 6 7 1 -7 1 -1 5 -1 -5Z" fill="{colour}"/>')


def embedded_art(artwork: str, width: int, height: int) -> str:
    # An SVG used as an <img> cannot load a sibling image on GitHub.
    jpeg = base64.b64encode((ROOT / "art" / artwork).read_bytes()).decode("ascii")
    return (f'<image width="{width}" height="{height}" preserveAspectRatio="xMidYMid slice" '
            f'href="data:image/jpeg;base64,{jpeg}"/>')


def scene_canvas(f: Fonts, artwork: str, height: int, text_on_right: bool = False) -> Canvas:
    c = Canvas(f, THEMES["dark"])
    c.add(embedded_art(artwork, W, height))
    start, end = ("100%", "0%") if text_on_right else ("0%", "100%")
    c.define(f'<linearGradient id="shade" x1="{start}" x2="{end}">'
             '<stop stop-color="#020c1c" stop-opacity=".76"/>'
             '<stop offset=".43" stop-color="#041127" stop-opacity=".47"/>'
             '<stop offset=".68" stop-color="#041127" stop-opacity="0"/></linearGradient>')
    c.add(f'<rect width="{W}" height="{height}" fill="url(#shade)"/>')
    return c


def build_title(f: Fonts, identity: dict) -> str:
    height = 362
    c = scene_canvas(f, "souya-night.jpg", height)
    x = 42
    c.add(c.eyebrow(identity["eyebrow"], x, 47, "#c3eafb", size=13))
    c.add(c.text(f.mincho, identity["epigraph_ja"], x, 122, 28, "#ccefff", tracking=.18))
    c.add(c.text(f.display, identity["name"], x - 3, 205, 83, "#ffffff", tracking=-.045))
    selection_line(c, x + 1, 225, 400, "#85e8fc")
    c.add(c.text(f.serif_regular, identity["epigraph_en"], x, 262, 20, "#deeffc"))
    for i, line in enumerate(identity["tagline"]):
        c.add(c.text(f.sans, line, x, 302 + 21 * i, 15, "#cee1f2"))
    return c.render(height, f'{identity["name"]} — {identity["epigraph_en"]}. Arcueid over the city at night.')


def build_backlog_scene(f: Fonts, chapter: dict, number: int) -> str:
    height = 285
    c = scene_canvas(f, "morning-train.jpg", height, text_on_right=True)
    x = 510
    c.add(c.text(f.serif_regular, f"{number:02d} /", x, 91, 23, "#a1e9fa"))
    c.add(c.text(f.mincho, chapter["japanese"], x + 57, 91, 24, "#def7ff", tracking=.12))
    c.add(c.text(f.display, chapter["heading"], x - 2, 165, 63, "#ffffff", tracking=-.035))
    selection_line(c, x, 183, 287, "#a6e0c6")
    c.add(c.text(f.sans_medium, "Recent public activity", x, 216, 17, "#e3f2fa"))
    return c.render(height, "Backlog — recent public activity. Ciel on the morning train.")


# Small chapter marks echo the locations even when the menu wraps on a phone.
MENU_MARKS = {
    "snapshot": '<path d="M-7 0Q0-8 7 0Q0 8-7 0Z"/><path d="M0-3l2 3-2 3-2-3Z" fill="currentColor"/>',
    "research": '<path d="M-4 5v-8l4-2 4 2v8ZM0-5V5M-4 0h8"/>',
    "work": '<circle r="5"/><path d="M0-5l3 5-3 5-3-5ZM-5 0h10"/>',
    "log": '<path d="M-5 0H5"/><circle cx="-5" r="2"/><circle cx="5" r="2"/>',
    "activity": '<path d="M2-5A5 5 0 1 0 5 3A6 6 0 0 1 2-5Z" fill="currentColor"/>',
    "relief": '<path d="M-6 4V0h3v-4h4v6h2v-4h3v6Z"/>',
}


def chapter_mark(chapter: str, x: int, y: int, colour: str, scale: float = 1) -> str:
    shape = MENU_MARKS.get(chapter, '<path d="M0-4l4 4-4 4-4-4Z"/>')
    return (f'<g transform="translate({x} {y}) scale({scale})" color="{colour}" fill="none" '
            f'stroke="currentColor" stroke-width="1.1" stroke-linejoin="round">{shape}</g>')


def build_snapshot_label(f: Fonts, t: dict, section: dict, width: int) -> str:
    c = Canvas(f, t)
    small = width == COMPACT
    x, y = (19, 24) if small else (28, 28)
    c.add(chapter_mark("snapshot", x, y, t["accent"], 1.65 if small else 2.2))
    c.add(c.text(f.mincho_bold, section["japanese"], x + 26, y + 7, 19 if small else 23, t["label"]))
    text_x, size = (101, 23) if small else (143, 29)
    c.add(c.text(f.serif_regular, section["heading"], text_x, y + 8, size, t["text"]))
    rule_x = text_x + f.serif_regular.width(section["heading"], size) + 18
    c.add(c.hrule(y + 1, t["rule2"], rule_x, width - 15))
    return c.render(49 if small else 56, section["japanese"] + " — " + section["heading"], width=width)


def build_scene_label(f: Fonts, t: dict, section: dict, number: int, width: int) -> str:
    c = Canvas(f, t)
    small = width == COMPACT
    height = 111 if small else 151
    image_width = 166 if small else 480
    left = section.get("art_side") == "left"
    image_x = 0 if left else width - image_width
    # Cut the edge of the still on the bias, like one pane of glass.
    bevel = 13 if small else 24
    edge = image_width if left else image_x
    bottom = edge - bevel if left else edge + bevel
    outside = width if left else 0
    c.add(f'<g transform="translate({image_x} 0)">{embedded_art(section["artwork"], image_width, height)}</g>')
    c.add(f'<path d="M{outside} 0H{edge}L{bottom} {height}H{outside}Z" fill="{t["surface"]}"/>'
          f'<path d="M{edge} 0L{bottom} {height}" stroke="{t["accent"]}" stroke-width="2"/>')
    x = (edge if left else 0) + (17 if small else 35)
    y = 35 if small else 48
    c.add(c.text(f.display, f"{number:02d}", x, y, 19 if small else 23, t["label"], features=TABULAR))
    c.add(c.text(f.mincho, section["japanese"], x + (37 if small else 49), y, 17 if small else 22,
                 t["label"], tracking=.08))
    c.add(c.text(f.display, section["heading"], x - 1, 77 if small else 106, 24 if small else 41,
                 t["text"], tracking=-.025))
    c.add(c.hrule(height - (16 if small else 23), t["rule2"], x, x + (48 if small else 76)))
    return c.render(height, f'{number:02d} / {section["japanese"]} — {section["heading"]}', t["surface"], width)


def moonbow(c: Canvas, x: int, y: int, scale: float) -> None:
    c.define('<radialGradient id="bow" gradientUnits="userSpaceOnUse" cx="161" cy="188" r="198">'
             '<stop offset=".83" stop-color="#aaa0de" stop-opacity="0"/>'
             '<stop offset=".865" stop-color="#a597ce" stop-opacity=".53"/>'
             '<stop offset=".882" stop-color="#80a8c4" stop-opacity=".6"/>'
             '<stop offset=".905" stop-color="#a6c7b1" stop-opacity=".6"/>'
             '<stop offset=".926" stop-color="#ddc58a" stop-opacity=".62"/>'
             '<stop offset=".949" stop-color="#dc9dab" stop-opacity=".68"/>'
             '<stop offset=".982" stop-color="#dc9dab" stop-opacity="0"/></radialGradient>')
    c.add(f'<g transform="translate({x} {y}) scale({scale})">'
          '<rect x="-30" y="-16" width="335" height="116" fill="url(#bow)"/>'
          '<circle cx="161" cy="188" r="188" fill="none" stroke="#f7d6d4" stroke-opacity=".36"/>'
          f'<path d="M188 47a11 11 0 1 0 14 14 13 13 0 0 1-14-14Z" fill="{c.t["label"]}"/>'
          f'<path d="M235 44h6m-3-3v6m-92 11h3" stroke="{c.t["label"]}" stroke-opacity=".65"/></g>')


def city_horizon(c: Canvas, x: int, y: int, scale: float) -> None:
    t = c.t
    skyline = ("M0 85V65h16v-8h13v10h15V43h21v17h13V39h17v15h8V31h21v31h12V18h27v37h10V42h23"
               "v22h16V26h17v-7h9v7h7v32h11V46h24v17h13v22Z")
    c.define(f'<pattern id="windows" width="20" height="15" patternUnits="userSpaceOnUse">'
             f'<path d="M2 4h3m9 0h2M7 11h4" stroke="{t["accent"]}" stroke-width="1.4"/></pattern>')
    c.add(f'<g transform="translate({x} {y}) scale({scale})">'
          f'<path d="{skyline}" transform="translate(-26 19) scale(.9 .78)" fill="{t["rule"]}" opacity=".48"/>'
          f'<path d="{skyline}" fill="{t["rule"]}"/><path d="{skyline}" fill="url(#windows)" opacity=".8"/>'
          f'<path d="M148 18l2-11 2 11" fill="none" stroke="{t["rule2"]}"/>'
          f'<circle cx="150" cy="6" r="1.3" fill="{t["red"]}"/></g>')


def build_data_label(f: Fonts, t: dict, section: dict, number: int, width: int) -> str:
    c = Canvas(f, t)
    small = width == COMPACT
    height = 80 if small else 86
    scale = .52 if small else 1
    x = width - round(295 * scale)
    if section["id"] == "activity":
        moonbow(c, x + 10, 15, scale)
    elif section["id"] == "relief":
        city_horizon(c, x, height - round(85 * scale), scale)
    pad = 18 if small else 31
    y = 27 if small else 51
    c.add(c.text(f.display, f"{number:02d} /", pad, y, 18 if small else 26, t["label"], features=TABULAR))
    c.add(c.text(f.mincho_bold, section["japanese"], pad + (40 if small else 63), y,
                 17 if small else 24, t["text"]))
    c.add(c.text(f.serif_regular, section["heading"], pad if small else 260, 61 if small else 53,
                 25 if small else 33, t["text"]))
    c.add(c.hrule(height - 1, t["rule2"], 0, width))
    return c.render(height, f'{number:02d} / {section["japanese"]} — {section["heading"]}', t["bg2"], width)


def build_menu_entry(f: Fonts, t: dict, section: dict) -> str:
    # Each entry is a separate image inside a real README link, including on touch screens.
    c = Canvas(f, t)
    label = section["menu"]
    c.add(c.text(f.serif_regular, label, 48, 23, 18, t["text"], anchor="middle"))
    c.add(c.hrule(34, t["rule2"], 11, 37))
    c.add(chapter_mark(section["id"], 48, 34, t["accent"]))
    c.add(c.hrule(34, t["rule2"], 59, 85))
    return c.render(42, label, width=96)


def build_dossier(f: Fonts, t: dict, cfg: dict, live: dict, phase: dict, width: int) -> str:
    c = Canvas(f, t)
    compact = width == COMPACT
    mx, my = (58, 63) if compact else (89, 81)
    scale = .46 if compact else .61
    c.add(f'<g transform="translate({mx} {my}) scale({scale})">{draw_moon(c, 0, 0, phase)}</g>')
    x = 123 if compact else 183
    c.add(c.eyebrow("Lunar phase", x, my - 28, t["label"], size=11))
    c.add(c.text(f.serif, phase["name"], x, my + 3, 23 if compact else 27, t["text"]))
    moon_detail = f'{round(phase["lit"] * 100)}% illuminated · {pretty_date(utc_today().isoformat(), year=False)} UTC'
    c.add(c.text(f.sans, moon_detail, x, my + 26, 14, t["soft"], features=TABULAR))

    gh = live.get("github_user") or {}
    contrib = (live.get("contributions") or {}).get("total")
    metrics = []
    if gh:
        metrics.append(f'{gh["public_repos"]} public repos · {gh["stars"]} stars')
    if contrib is not None:
        metrics.append(f"{contrib:,} contributions in the past year")
    if gh.get("languages"):
        metrics.append(" · ".join(gh["languages"][:3]))
    if compact:
        x, y = 22, 157
        c.add(c.hrule(125, t["rule2"], 22, width - 22))
    else:
        x, y = 484, 46
        c.add(f'<path d="M454 25v111" stroke="{t["rule2"]}"/>')
    c.add(c.text(f.serif, cfg["dossier"]["title"], x, y, 23, t["text"]))
    for i, line in enumerate(metrics):
        c.add(c.text(f.sans, line, x, y + 26 + i * 20, 15, t["soft"]))
    synced = "Synced " + pretty_date(live["changed_at"])
    c.add(c.text(f.sans, synced, x, y + 29 + len(metrics) * 20, 12, t["muted"]))
    return c.render(y + 46 + len(metrics) * 20, f'{phase["name"]}, {moon_detail}. ' + ". ".join(metrics),
                    t["surface"], width)


def build_interests(f: Fonts, t: dict, cfg: dict, width: int) -> str:
    """Lay out the three research interests as branches of one route."""
    c = Canvas(f, t)
    items = [item if isinstance(item, dict) else {"title": item} for item in cfg["research"]["interests"]]
    compact = width == COMPACT
    pad = 22 if compact else 36
    col = (width - 2 * pad) / max(len(items), 1)
    bottom = 22
    branch_y = 15
    if items and not compact:
        c.add(f'<path d="M{pad - 12} {branch_y}H{num(pad + (len(items) - 1) * col)}" stroke="{t["rule2"]}"/>')
    for i, item in enumerate(items):
        x = pad if compact else pad + col * i
        y = bottom if compact else 25
        c.add(f'<path d="M{num(x)} {branch_y}V{y}" stroke="{t["rule2"]}"/>')
        c.add(f'<g transform="translate({num(x)} {y})" stroke="{t["accent"]}" fill="{t["surface"]}">'
              '<path d="M-4 5V-1a4 4 0 0 1 8 0v6Z"/><path d="M0-5V5M-4 0h8"/></g>')
        tx = x + 22 if compact else x
        baseline = y + 7 if compact else y + 37
        lines = f.serif.wrap(item["title"], 22, width - tx - pad if compact else col - 18)
        for j, line in enumerate(lines):
            c.add(c.text(f.serif, line, tx, baseline + 25 * j, 22, t["text"]))
        end = baseline + (len(lines) - 1) * 25
        if note := item.get("note"):
            end += 22
            c.add(c.text(f.sans, note, tx, end, 15, t["soft"]))
        if compact:
            branch_y = y
        bottom = max(bottom, end + 24)
    c.add(c.hrule(bottom, t["rule"], pad, width - pad))
    c.add(c.eyebrow("Related", pad, bottom + 26, t["label"], size=11))
    related = "  ·  ".join(cfg["research"]["related"])
    tx = pad if compact else pad + 100
    lines = f.sans.wrap(related, 16, width - tx - pad)
    by = bottom + (51 if compact else 26)
    for i, line in enumerate(lines):
        c.add(c.text(f.sans, line, tx, by + 21 * i, 16, t["soft"]))
    title = ", ".join(item["title"] for item in items)
    return c.render(by + 20 + 21 * (len(lines) - 1), f"Research interests — {title}. Related to {related}.",
                    t["surface"], width)


def scene_thumbnail(c: Canvas, kind: str, x: int, y: int, scale: float) -> None:
    """A small project-specific scene, like a selectable thumbnail in the flowchart."""
    t = c.t
    if kind == "document":
        ground, pane = "#4c2e34", "#8f5158"
        scene = ('<path d="M28 9h48l9 9v43H28Z" fill="#f8e8c8"/><path d="M76 9v10h9" fill="#c4a378"/>'
                 '<path d="M36 20h24v4H36Z" fill="#89465a"/><path d="M36 31h39m-39 6h34m-34 10h39m-39 5h26" '
                 'stroke="#94755d" stroke-width="2"/>')
    elif kind == "papers":
        ground, pane = "#193e3c", "#387064"
        scene = ('<g fill="none" stroke="#97d7bd"><path d="M28 21h22l13 14h17M28 49h22l13-14"/>'
                 '<path d="M14 12h21v16H14ZM14 42h21v16H14ZM78 27h20v16H78Z" fill="#275751"/></g>'
                 '<path d="M18 17h12m-12 4h9m-9 26h12m-12 4h9m53-18h11m-11 4h7" stroke="#edf3cc"/>'
                 '<circle cx="63" cy="35" r="3.5" fill="#ead597"/>')
    else:
        ground, pane = "#382e48", "#71597f"
        c.define('<pattern id="checker" width="12" height="12" patternUnits="userSpaceOnUse">'
                 '<rect width="12" height="12" fill="#735f83"/><path d="M0 0h6v6H0Zm6 6h6v6H6Z" fill="#95859e"/></pattern>')
        scene = ('<rect x="22" y="11" width="68" height="48" rx="2" fill="url(#checker)"/>'
                 '<path d="M22 11h68v8H22Z" fill="#4e395b"/><path d="M26 15h3m3 0h3" stroke="#edd6f1"/>'
                 '<path d="M43 48V31l7 5 7-2 6 2 7-5v17l-7 4H50Z" fill="#fcf4eb"/>'
                 '<path d="M50 41h3m8 0h3m-9 6h4" stroke="#483447" stroke-width="2"/>')
    c.add(f'<g transform="translate({x} {y}) scale({scale})">'
          f'<rect x=".5" y=".5" width="111" height="69" fill="{ground}" stroke="{t["rule2"]}"/>'
          f'<path d="M1 51L81 1h30v13L24 69H1Z" fill="{pane}" opacity=".8"/>{scene}</g>')


def build_project(f: Fonts, t: dict, project: dict, live: dict, width: int) -> str:
    c = Canvas(f, t)
    compact = width == COMPACT
    pad = 20 if compact else 30
    title_x = 101 if compact else 172
    title_size = 21 if compact else 27
    right = width - pad
    status = project.get("status", "")
    title_space = right - title_x - (0 if compact or not status else f.sans_bold.width(status, 12, .13) + 28)
    titles = f.serif.wrap(project["title"], title_size, title_space)
    title_y = 37 if compact else 43
    for i, line in enumerate(titles):
        c.add(c.text(f.serif, line, title_x, title_y + 25 * i, title_size, t["text"]))
    scene_thumbnail(c, project.get("preview", "document"), pad, 18, .60 if compact else 1)
    x = pad if compact else title_x
    y = max(85, title_y + 25 * len(titles) + 12) if compact else title_y + 28 + 25 * (len(titles) - 1)
    body = f.sans.wrap(project["description"], 16, right - x, max_lines=5)
    for i, line in enumerate(body):
        c.add(c.text(f.sans, line, x, y + i * 22, 16, t["soft"]))
    repo = (live.get("repos") or {}).get(project["repo"], {})
    meta = []
    if repo.get("language"):
        meta.append(repo["language"])
    if "stars" in repo:
        meta.append(f'{repo["stars"]} stars')
    if repo.get("pushed_at"):
        meta.append("updated " + pretty_date(repo["pushed_at"]))
    info_y = y + 22 * len(body) + 8
    if meta:
        colour = LANG_COLOURS.get(repo.get("language"), t["accent"])
        c.add(f'<circle cx="{x + 4}" cy="{info_y - 4}" r="4" fill="{colour}"/>')
        c.add(c.text(f.sans, " · ".join(meta), x + 16, info_y, 13.5, t["muted"], features=TABULAR))
    if status:
        sy = info_y + 23 if compact else title_y - 4
        c.add(c.eyebrow(status, x if compact else right, sy, t["label"], size=11,
                        anchor="start" if compact else "end"))
    height = info_y + (42 if compact and status else 21)
    rail = pad - 9
    middle = 39 if compact else 53
    c.add(f'<path d="M{rail} 0V{height}M{rail} {middle}h9" fill="none" stroke="{t["rule2"]}"/>'
          f'<rect x="{rail - 2}" y="{middle - 2}" width="4" height="4" fill="{t["accent"]}"/>')
    c.add(c.hrule(height - 1, t["rule2"], pad, right))
    return c.render(height, f'{project["title"]} — {project["description"]}', t["surface"], width)


def build_log(f: Fonts, t: dict, cfg: dict, live: dict, width: int) -> str | None:
    entries = (live.get("activity") or [])[:LOG_ROWS]
    if not entries:
        return None
    c = Canvas(f, t)
    compact = width == COMPACT
    login = cfg["links"]["github"]
    y = 0
    previous_stop = None
    for event in entries:
        owner, name = event["repo"].split("/", 1)
        repo_label = name if owner == login else event["repo"]
        text = event["text"] if f.sans.supports(event["text"]) else event["fallback"]
        x = 32 if compact else 144
        right = width - 22
        c.add(c.hrule(y, t["rule"], 32, right))
        stop = y + 22
        if previous_stop is not None:
            c.add(f'<path d="M16 {previous_stop + 4}V{stop - 4}" stroke="{t["rule2"]}" stroke-width="1.5"/>')
        dot = t["accent"] if previous_stop is None else t["surface"]
        c.add(f'<circle cx="16" cy="{stop}" r="4" fill="{dot}" stroke="{t["accent"]}" stroke-width="1.5"/>')
        previous_stop = stop
        c.add(c.text(f.sans_medium, pretty_date(event["date"], year=False), 32, y + 27, 14, t["muted"],
                     features=TABULAR))
        kind = event["kind"]
        c.add(c.text(f.sans, kind, right, y + 26, 13.5, t["label"], anchor="end"))
        name_y = y + (55 if compact else 28)
        name_space = right - x if compact else right - x - f.sans.width(kind, 13.5) - 24
        c.add(c.text(f.serif, f.serif.ellipsize(repo_label, 20, name_space), x, name_y, 20, t["text"]))
        lines = f.sans.wrap(text, 15.5, right - x, max_lines=3 if compact else 2)
        for i, line in enumerate(lines):
            c.add(c.text(f.sans, line, x, name_y + 25 + 21 * i, 15.5, t["soft"]))
        y = name_y + 23 + 21 * len(lines)
    return c.render(y, "Recent public activity — " + ". ".join(e["repo"] + " — " + e["text"] for e in entries),
                    t["surface"], width)


SKY_CSS = (
    "@media (prefers-reduced-motion:no-preference){"
    ".col{animation:appear .7s ease-out both}"
    ".links{animation:appear 1.2s ease-out 1.1s both}"
    ".tw{animation:twinkle 4.5s ease-in-out infinite}"
    "@keyframes appear{from{opacity:0}}"
    "@keyframes twinkle{50%{opacity:.35}}}"
)


def build_sky(f: Fonts, t: dict, live: dict) -> str | None:
    """A year of contributions as a night sky: one star per day, brighter on busier days,
    with days close together joined into constellations and today ringed in vermilion."""
    cal = live.get("calendar")
    if not cal or not cal["counts"]:
        return None
    c = Canvas(f, t)
    c.style(SKY_CSS)
    H = 228
    counts = cal["counts"]
    start = dt.date.fromisoformat(cal["start"])
    first_row = (start.weekday() + 1) % 7  # GitHub's weeks run Sunday to Saturday
    n_weeks = (first_row + len(counts) + 6) // 7
    x0, y0, dy = PAD + 8, 40, 16
    dx = min(15.0, (RIGHT - 8 - x0) / max(n_weeks - 1, 1))
    peak = max(counts) or 1
    night = t["night"]
    sky_backdrop(c, H)

    days = []
    for i, n in enumerate(counts):
        k = first_row + i
        days.append((start + dt.timedelta(days=i), k // 7, x0 + (k // 7) * dx, y0 + (k % 7) * dy, n))
    active = [d for d in days if d[4]]

    links = "".join(f'<line x1="{num(a[2], 1)}" y1="{num(a[3], 1)}" x2="{num(b[2], 1)}" y2="{num(b[3], 1)}"/>'
                    for a, b in zip(active, active[1:]) if (b[0] - a[0]).days <= 3)
    c.add(f'<g class="links" stroke="{t["label"]}" stroke-opacity="{0.22 if night else 0.3}" stroke-width="0.7">{links}</g>')

    if night:
        c.define(f'<radialGradient id="halo"><stop offset="0" stop-color="#e6eeff" stop-opacity="0.75"/>'
                 f'<stop offset="0.35" stop-color="{t["accent"]}" stop-opacity="0.28"/>'
                 f'<stop offset="1" stop-color="{t["accent"]}" stop-opacity="0"/></radialGradient>')
    bright = sorted(counts, reverse=True)[min(4, len(counts) - 1)]  # the five busiest days twinkle
    columns: dict[int, list[str]] = {}
    for day, col, x, y, n in days:
        marks = columns.setdefault(col, [])
        if not n:
            marks.append(f'<circle cx="{num(x, 1)}" cy="{num(y, 1)}" r="0.9" fill="{t["rule2"]}"/>')
            continue
        v = n / peak
        r = 1.4 + 4.2 * math.sqrt(v)
        if night:
            tw = f' class="tw" style="animation-delay:{(col % 5) * 0.7:.1f}s"' if n >= bright else ""
            marks.append(f'<circle{tw} cx="{num(x, 1)}" cy="{num(y, 1)}" r="{num(r * 2.6, 1)}" fill="url(#halo)"/>'
                         f'<circle cx="{num(x, 1)}" cy="{num(y, 1)}" r="{num(r * 0.55, 1)}" fill="{ramp([t["accent"], "#ffffff"], v + 0.3)}"/>')
            spark = "#eaf1ff"
        else:
            marks.append(f'<circle cx="{num(x, 1)}" cy="{num(y, 1)}" r="{num(r * 0.72, 1)}" fill="{t["accent"]}" '
                         f'fill-opacity="{0.35 + 0.65 * v:.2f}"/>')
            spark = t["accent"]
        if v >= 0.4:  # a four-point glint on the brightest stars
            arm = r * 1.9
            marks.append(f'<path d="M{num(x - arm, 1)},{num(y, 1)}H{num(x + arm, 1)}M{num(x, 1)},{num(y - arm, 1)}V{num(y + arm, 1)}" '
                         f'stroke="{spark}" stroke-opacity="0.55" stroke-width="0.7"/>')
    # columns fade in from left to right, like the sky darkening
    c.add("".join(f'<g class="col" style="animation-delay:{col * 0.02:.2f}s">{"".join(m)}</g>'
                  for col, m in sorted(columns.items())))
    _, _, tx, ty, _ = days[-1]
    c.add(f'<circle cx="{num(tx, 1)}" cy="{num(ty, 1)}" r="5" fill="none" stroke="{t["red"]}" stroke-width="1.2"/>')

    # each month is labelled above the week of its first Sunday, so a few stray days of a
    # month at the start of the window get no label to crowd the next one
    for col in range(n_weeks):
        sunday = col * 7 - first_row
        if 0 <= sunday < len(counts) and (day := start + dt.timedelta(days=sunday)).day <= 7:
            c.add(c.text(f.sans_medium, day.strftime("%b").upper(), x0 + col * dx - 3, y0 + 6 * dy + 26, 10,
                         t["muted"], tracking=0.08))

    total = (live.get("contributions") or {}).get("total", sum(counts))
    c.add(c.hrule(178, t["rule2"] if night else t["rule"]))
    x = PAD
    c.add(c.text(f.display, f"{total:,}", x, 208, 22, t["label"], features=TABULAR))
    x += f.display.width(f"{total:,}", 22, features=TABULAR) + 6
    c.add(c.text(f.serif, "contributions", x, 208, 17, t["text"]))
    x += f.serif.width("contributions", 17) + 18
    c.add(c.text(f.sans, f"{len(active)} active days · brightest {peak}", x, 207, 12.5, t["muted"], features=TABULAR))
    tw_ = f.sans.width("today", 12)
    c.add(c.text(f.sans, "today", RIGHT, 207, 12, t["muted"], anchor="end"))
    c.add(f'<circle cx="{num(RIGHT - tw_ - 9, 1)}" cy="203" r="4" fill="none" stroke="{t["red"]}" stroke-width="1.2"/>')
    c.add(c.text(f.sans, "one star per day ·", RIGHT - tw_ - 19, 207, 12, t["muted"], anchor="end"))
    return c.render(H, f"Contributions over the past year: {total:,} on {len(active)} days, drawn as a night sky")


# --------------------------------------------------------------------------- main


def main() -> None:
    cfg = tomllib.loads((ROOT / "profile.toml").read_text(encoding="utf-8"))
    fonts = Fonts()
    japanese = cfg["identity"]["epigraph_ja"] + "".join(s["japanese"] for s in cfg["sections"])
    if not (fonts.mincho.supports(japanese) and fonts.mincho_bold.supports(japanese)):
        sys.exit("profile.toml has Japanese the Mincho subset lacks; run: python scripts/prepare_fonts.py ShipporiMincho")
    live = fetch_live(cfg)
    phase = moon_phase(utc_today())
    ASSET_DIR.mkdir(exist_ok=True)
    refresh_snapshot(cfg["links"]["github"])

    files = {"title.svg": build_title(fonts, cfg["identity"])}
    number = 0
    for section in cfg["sections"]:
        key = section["id"]
        if key != "snapshot":
            number += 1
        if key == "log":
            files["backlog.svg"] = build_backlog_scene(fonts, section, number)
        for theme in THEMES:
            palette = chapter_palette(key, theme)
            files[f"menu-{key}-{theme}.svg"] = build_menu_entry(fonts, palette, section)
            if key == "log":
                continue
            for width, variant in LAYOUTS:
                if key == "snapshot":
                    label = build_snapshot_label(fonts, palette, section, width)
                elif section.get("artwork"):
                    label = build_scene_label(fonts, palette, section, number, width)
                else:
                    label = build_data_label(fonts, palette, section, number, width)
                files[f"label-{key}{variant}-{theme}.svg"] = label
    for theme_name in THEMES:
        activity = chapter_palette("activity", theme_name)
        research = chapter_palette("research", theme_name)
        work = chapter_palette("work", theme_name)
        log_palette = chapter_palette("log", theme_name)
        sky = build_sky(fonts, activity, live)
        if sky:
            files[f"sky-{theme_name}.svg"] = sky
        for width, variant in LAYOUTS:
            suffix = f"{variant}-{theme_name}.svg"
            files["interests" + suffix] = build_interests(fonts, research, cfg, width)
            files["dossier" + suffix] = build_dossier(fonts, activity, cfg, live, phase, width)
            if log := build_log(fonts, log_palette, cfg, live, width):
                files["log" + suffix] = log
            for i, project in enumerate(cfg["projects"], start=1):
                files[f"project-{i}" + suffix] = build_project(fonts, work, project, live, width)
    written = 0
    for name, content in files.items():
        path = ASSET_DIR / name
        if not path.exists() or path.read_text(encoding="utf-8") != content:
            path.write_text(content, encoding="utf-8", newline="\n")
            written += 1
    # keep the log and sky assets if the API was unreachable, drop anything else no longer configured
    for stale in ASSET_DIR.glob("*.svg"):
        if stale.name not in files and not stale.name.startswith(("log-", "sky-")):
            stale.unlink()
            print(f"removed stale {stale.name}")
    print(f"built {written} changed asset(s) into {ASSET_DIR.relative_to(ROOT)}/")


if __name__ == "__main__":
    main()
