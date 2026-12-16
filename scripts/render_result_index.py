"""Render the human result catalogue from the pinned locators and display titles."""

import argparse
import hashlib
import json

from verify import ROOT, unique_roots


EDITORIAL_INDEX_SHA256 = "01d50b4d026c5df41d23236b2f0529094a8b0081e9e04e9ecc12275de498ef34"


def render():
    docs = ROOT / "docs"
    source = docs / "numbered-results.json"
    roots = unique_roots(source)
    source_bytes = source.read_bytes()
    rows = json.loads(source_bytes)["results"]
    navigation_bytes = (docs / "numbered-results-navigation.json").read_bytes()
    if hashlib.sha256(navigation_bytes).hexdigest() != EDITORIAL_INDEX_SHA256:
        raise ValueError("The editorial index differs from the published v0.1.1 index")
    navigation = json.loads(navigation_bytes)
    if navigation["published_index_sha256"].lower() != hashlib.sha256(source_bytes).hexdigest():
        raise ValueError("The editorial index must reference the exact v0.1.0 index")
    editorial_rows = navigation["results"]
    if [{k: v for k, v in row.items() if k != "editorial_location"}
        for row in editorial_rows] != rows:
        raise ValueError("The editorial index must preserve the published rows in order")
    titles = json.loads((docs / "result-titles.json").read_bytes())
    if set(titles) != {row["label"] for row in rows}:
        raise ValueError("Every numbered result must have one display title")
    if not all(title and not any(c in title for c in "|\n\r") for title in titles.values()):
        raise ValueError("Result titles must be nonempty single-line table cells")
    compact = json.loads((docs / "compact-sources.json").read_bytes())["files"]
    record = json.loads((ROOT / "release.json").read_bytes())["record"]
    github = "https://github.com/Vasya317/h1053-lean/blob/v0.1.0/"
    archive_paper = f"https://zenodo.org/records/{record}/files/manuscript.pdf#page="
    editorial_paper = "https://zenodo.org/records/25277287/files/H1053-v0.1.1.pdf#page="
    walkthroughs = {
        "Theorem 1.1": "[Paper to Lean](THEOREM-1.1.md)",
        "Theorem 1.2": "[Proof and matrix replay](THEOREM-1.2.md)",
        "Example 1.3": "[Worked computation](TWO-CUBICS.md)",
    }
    applications = {
        "Theorem 1.1": "[Compact Lean application](../examples/consumer/ImportH1053.lean)",
        "Theorem 1.2": "[Archive Lean import](../examples/consumer/ImportMixedH1053.lean)",
        "Example 1.3": "[Direct calculation](TWO-CUBICS.md#compute-the-quotient)",
    }
    uses = {name: [] for name in roots}
    out = [
        "# Paper-to-Lean map", "",
        "All **32 numbered results** link to the current manuscript (v0.1.1), "
        "the proof edition (v0.1.0), and the **41 distinct Lean declarations** "
        "recorded with v0.1.0. Use the individual notes for hypotheses, conclusions "
        "and the role of each result in the proof. "
        "[Find a paper result by Lean name](#lean-to-paper).", "",
        "- **Compact** declarations are available in the pinned Git package. "
        "**Archive** declarations require [restoring the exact Zenodo proof project](REPRODUCE.md).",
        "- The **application** column gives the supplied examples. An archive import "
        "exercises the import route. A matrix replay verifies a specific witness.",
        "- The **Comparator** column records public Comparator evidence for the "
        "result. The archived Lean evidence is a separate record. "
        "[Read what each check establishes](ASSURANCE.md).",
        "- Machine-readable locators: [v0.1.1 navigation](numbered-results-navigation.json) "
        "and [original v0.1.0 index](numbered-results.json).",
        "",
        "| Result and subject | v0.1.1 PDF | v0.1.0 PDF | Lean declaration and access | Walkthrough | Application | Comparator |",
        "| --- | --- | --- | --- | --- | --- | --- |",
    ]
    for row, editorial_row in zip(rows, editorial_rows, strict=True):
        label, page = row["label"], row["pdf_page"]
        editorial_page = editorial_row["editorial_location"]["page"]
        if type(editorial_page) is not int or editorial_page < 1:
            raise ValueError(f"Invalid v0.1.1 page for {label}")
        anchor = label.lower().replace(" ", "-").replace(".", "")
        name = f"[{label}](RESULT-NOTES.md#{anchor})"
        entries = []
        for entry in row["lean_declarations"]:
            path, line = entry["file"], entry["line"]
            declaration = f"`{entry['name']}`"
            uses[entry["name"]].append(
                f"{name} ([v0.1.1 p. {editorial_page}]({editorial_paper}{editorial_page}), "
                f"[v0.1.0 p. {page}]({archive_paper}{page}))"
            )
            if path in compact:
                entries.append(f"**Compact:** [{declaration}]({github}{path}#L{line})")
            else:
                entries.append(f"**Archive:** {declaration} ([restore](REPRODUCE.md), `{path}:{line}`)")
        comparator = (
            "[Hosted replay](ASSURANCE.md#replay-theorem-11-without-rebuilding)"
            if label == "Theorem 1.1" else "No public run"
        )
        out.append(
            f"| {name}: {titles[label]} | [p. {editorial_page}]({editorial_paper}{editorial_page}) "
            f"| [p. {page}]({archive_paper}{page}) | {'<br>'.join(entries)} "
            f"| {walkthroughs.get(label, 'See result note')} | {applications.get(label, 'None supplied')} "
            f"| {comparator} |"
        )
    out.extend(["", "## Lean to paper", "",
                "| Lean declaration | Paper results |", "| --- | --- |"])
    for declaration, results in sorted(uses.items()):
        out.append(f"| `{declaration}` | {'<br>'.join(results)} |")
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
