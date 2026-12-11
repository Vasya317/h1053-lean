"""Render the human result catalogue from the pinned locators and display titles."""

import argparse
import json

from verify import ROOT, unique_roots


def render():
    docs = ROOT / "docs"
    source = docs / "numbered-results.json"
    unique_roots(source)
    rows = json.loads(source.read_bytes())["results"]
    titles = json.loads((docs / "result-titles.json").read_bytes())
    if set(titles) != {row["label"] for row in rows}:
        raise ValueError("Every numbered result must have one display title")
    if not all(title and not any(c in title for c in "|\n\r") for title in titles.values()):
        raise ValueError("Result titles must be nonempty single-line table cells")
    compact = json.loads((docs / "compact-sources.json").read_bytes())["files"]
    record = json.loads((ROOT / "release.json").read_bytes())["record"]
    github = "https://github.com/Vasya317/h1053-lean/blob/v0.1.0/"
    paper = f"https://zenodo.org/records/{record}/files/manuscript.pdf#page="
    guides = {"Theorem 1.1": "THEOREM-1.1.md", "Theorem 1.2": "THEOREM-1.2.md"}
    out = ["# Numbered results in the published article", "",
           "**Compact** declarations can be imported from the pinned Git package. "
           "**Archive** declarations are in the exact restored Zenodo project. "
           "Some rows contain both. Titles are navigational labels, not replacement statements.", "",
           "| Result | Topic | PDF | Lean declaration and availability |", "| --- | --- | --- | --- |"]
    for row in rows:
        label, page = row["label"], row["pdf_page"]
        name = f"[{label}]({guides[label]})" if label in guides else label
        entries = []
        for entry in row["lean_declarations"]:
            path, line = entry["file"], entry["line"]
            declaration = f"`{entry['name']}`"
            if path in compact:
                entries.append(f"**Compact:** [{declaration}]({github}{path}#L{line})")
            else:
                entries.append(f"**Archive:** {declaration} ([restore](REPRODUCE.md), `{path}:{line}`)")
        out.append(f"| {name} | {titles[label]} | [p. {page}]({paper}{page}) | {'<br>'.join(entries)} |")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate docs/RESULTS.md")
    args = parser.parse_args()
    path = ROOT / "docs" / "RESULTS.md"
    expected = render()
    if args.write:
        path.write_text(expected, encoding="utf-8", newline="\n")
    elif path.read_text(encoding="utf-8") != expected:
        raise SystemExit("docs/RESULTS.md is out of sync; run scripts/render_result_index.py --write")
