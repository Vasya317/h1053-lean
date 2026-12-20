"""Render the human result catalogue from the pinned locators and display titles."""

import argparse
import hashlib
import json

from verify import ROOT, sha, unique_roots


EDITORIAL_INDEX_SHA256 = "01d50b4d026c5df41d23236b2f0529094a8b0081e9e04e9ecc12275de498ef34"
CURRENT_INDEX_SHA256 = "51064e4ff492c1ce13890697c17cd0e398d6eaaebb0e378e791d9ee68ddb6e58"



ARCHIVED_DEFINITION_SHA256 = {
    "PublicationFormalization/H1053/ConditionalTwoManuscriptTheorem.lean":
        "0ca51547d27bbd2f4ef5c48677abe7187c4930e901b0b08e99d0d643ab894277",
    "PublicationFormalization/H1053/ConditionalTwoSecondOpen.lean":
        "2ced290daf72c675d0a8152f6fbf51df9fad13fbaf63b598878e307c15413114",
    "PublicationFormalization/H1053/MixedB9ReadOnlyStatement.lean":
        "5b7fac1cd46332abe02ea6c97bf9a9a2aade6e56503852d6e7a60d3585b1f110",
}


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
    receipt_path = "verification/manuscript-location-check-v1.json"
    receipt = json.loads((docs / receipt_path).read_bytes())
    if receipt["navigation_sha256"] != EDITORIAL_INDEX_SHA256 or len(receipt["editions"]) != 2:
        raise ValueError("The manuscript location check has the wrong scope")
    for edition, key in zip(receipt["editions"], ("published", "editorial"), strict=True):
        if (edition["pdf_sha256"] != navigation[f"{key}_pdf_sha256"].lower()
            or edition["tex_sha256"] != navigation[f"{key}_tex_sha256"].lower()
            or edition["locations_verified"] != len(rows)):
            raise ValueError(f"The location check differs from the {key} manuscript")
    current_bytes = (docs / "numbered-results-navigation-v0.1.2.json").read_bytes()
    if hashlib.sha256(current_bytes).hexdigest() != CURRENT_INDEX_SHA256:
        raise ValueError("The v0.1.2 navigation differs from the published archive")
    current = json.loads(current_bytes)
    current_rows = current["results"]
    if current["version"] != "0.1.2" or [
        {k: v for k, v in row.items() if k != "v0_1_2_location"} for row in current_rows
    ] != editorial_rows:
        raise ValueError("The current navigation must preserve all earlier statement and Lean identifiers")
    titles = json.loads((docs / "result-titles.json").read_bytes())
    if set(titles) != {row["label"] for row in rows}:
        raise ValueError("Every numbered result must have one display title")
    if not all(title and not any(c in title for c in "|\n\r") for title in titles.values()):
        raise ValueError("Result titles must be nonempty single-line table cells")
    compact = json.loads((docs / "compact-sources.json").read_bytes())["files"]
    source_snapshots = docs / "lean-sources"
    published_paths = {
        entry["file"]: entry["sha256"].lower()
        for entry in roots.values()
    }
    snapshots = {path.relative_to(source_snapshots).as_posix()
                 for path in source_snapshots.rglob("*.lean")}
    snapshot_hashes = published_paths | ARCHIVED_DEFINITION_SHA256
    required_snapshots = (published_paths.keys() - compact.keys()) | ARCHIVED_DEFINITION_SHA256.keys()
    if not required_snapshots <= snapshots <= snapshot_hashes.keys():
        raise ValueError("The archived source snapshots differ from the indexed and pinned files")
    for path in snapshots:
        if sha(source_snapshots / path) != snapshot_hashes[path]:
            raise ValueError(f"Archived source snapshot has an unexpected SHA-256: {path}")
    record = json.loads((ROOT / "release.json").read_bytes())["record"]
    archive_paper = f"https://zenodo.org/records/{record}/preview/manuscript.pdf?include_deleted=0#page="
    editorial_paper = "https://zenodo.org/records/25277287/preview/H1053-v0.1.1.pdf?include_deleted=0#page="
    current_paper = "https://zenodo.org/records/25433184/preview/H1053-v0.1.2.pdf?include_deleted=0#page="
    walkthroughs = {
        "Theorem 1.1": "[Paper to Lean](THEOREM-1.1.md)",
        "Theorem 1.2": "[Proof and matrix replay](THEOREM-1.2.md)",
        "Example 1.3": "[Worked computation](TWO-CUBICS.md)",
        "Theorem 6.3": "[Width-four proof](ARBITRARY-DEGREES.md#why-the-width-four-result-works)",
        "Corollary 6.7": "[Variable-bound proof](ARBITRARY-DEGREES.md#why-the-variable-bound-works)",
        "Lemma 9.1": "[Low-product argument](EARLY-WINDOW.md#what-survives-in-low-degrees)",
        "Theorem 9.2": "[Prime window and replay](EARLY-WINDOW.md#theorem-92-a-geometrically-prime-comparison-ideal)",
        "Theorem 9.4": "[Product avoidance and replay](EARLY-WINDOW.md#theorem-94-a-first-relation-space-avoiding-products)",
        "Theorem 9.5": "[One equation and rank replay](EARLY-RELATIONS.md#theorem-95-one-equation-in-the-early-window)",
        "Theorem 9.6": "[Dimension criteria and replay](EARLY-RELATIONS.md#theorem-96-a-bound-on-the-dimension-of-early-relations)",
        "Theorem 9.7": "[Two-step profile and replay](PROFILES-AND-POINTS.md#theorem-97-two-steps-of-dimensions)",
        "Theorem 9.8": "[Three-step profile and replay](PROFILES-AND-POINTS.md#theorem-98-a-third-step)",
        "Theorem 9.9": "[Regular window and replay](PROFILES-AND-POINTS.md#theorem-99-a-regular-sequence-in-the-window)",
        "Theorem 9.10": "[Fixed point set and replay](PROFILES-AND-POINTS.md#theorem-910-evaluation-at-a-fixed-point-set)",
        "Theorem 9.11": "[Mixed-rank proof and example](TWO-LATE-DEGREES.md)",
        "Corollary 9.12": "[Two-base comparison](TWO-LATE-DEGREES.md#corollary-912-compare-two-bases)",
    }
    applications = {
        "Theorem 1.1": "[Compact Lean application](../examples/consumer/ImportH1053.lean)",
        "Theorem 1.2": "[Rational Lean application](../examples/consumer/ImportMixedB9Example.lean)"
                       " · [Archive import](../examples/consumer/ImportMixedH1053.lean)"
                       " · [Finite rank replay](../examples/witnesses/README.md#archived-finite-replay-for-theorem-12)",
        "Example 1.3": "[Compact Lean application](../examples/consumer/ImportTwoCubics.lean) · [Direct calculation](TWO-CUBICS.md#compute-the-quotient)",
        "Theorem 6.3": "[Compact Lean application](../examples/consumer/ImportWidthFour.lean) · [Specialization replay](ARBITRARY-DEGREES.md#replay-the-worked-cases)",
        "Corollary 6.7": "[Compact Lean application](../examples/consumer/ImportVariableBound.lean) · [Arithmetic replay](ARBITRARY-DEGREES.md#replay-the-worked-cases)",
        "Theorem 9.2": "[Compact Lean application](../examples/consumer/ImportPrimeWindow.lean) · [Specialization replay](EARLY-WINDOW.md#replay-a-common-specialization)",
        "Theorem 9.4": "[Specialization replay](EARLY-WINDOW.md#replay-a-common-specialization)",
        "Theorem 9.5": "[Specialization replay](EARLY-RELATIONS.md#replay-a-nonreduced-example)",
        "Theorem 9.6": "[Hypotheses replay](EARLY-RELATIONS.md#replay-the-two-inequalities)",
        "Theorem 9.7": "[Profile replay](../examples/worked_ranks.py)",
        "Theorem 9.8": "[Profile replay](../examples/worked_ranks.py)",
        "Theorem 9.9": "[Profile replay](../examples/worked_ranks.py)",
        "Theorem 9.10": "[Fixed-grid pairing replay](PROFILES-AND-POINTS.md#replay-the-fixed-grid-multiplication-ranks)",
        "Theorem 9.11": "[Degree-150 Lean application](../examples/consumer/ImportTwoLateWitness.lean)"
                        " · [Conditional degree-14 case](TWO-LATE-DEGREES.md#conditional-numerical-example)",
        "Corollary 9.12": "[Paired-base Lean application](../examples/consumer/ImportPairedTwoLate.lean)"
                          " · [Explicit transport](TWO-LATE-DEGREES.md#a-paired-base-specialization-in-degree-150)",
    }
    theorem_labels = {row["label"] for row in rows if row["label"].startswith("Theorem ")}
    if not theorem_labels <= walkthroughs.keys() or not theorem_labels <= applications.keys():
        raise ValueError("Every numbered theorem needs a guide and a replay or Lean application")
    other_cases = json.loads((docs / "verification/other-reader-results-v2.json").read_bytes())["results"]
    if set(other_cases) != titles.keys() - theorem_labels:
        raise ValueError("Every other numbered result needs a recorded arithmetic or boundary case")
    fallback = "[Arithmetic or boundary case](REPRODUCE.md#replay-the-remaining-numbered-results)"
    uses = {name: [] for name in roots}
    out = [
        "# Paper-to-Lean map", "",
        "All **32 numbered results** link to the current manuscript (v0.1.2), the preceding editorial edition (v0.1.1), "
        "the proof edition (v0.1.0), and the **41 distinct Lean declarations** "
        "recorded with v0.1.0. Use the individual notes for hypotheses, conclusions "
        "and the role of each result in the proof. "
        "[Find a paper result by Lean name](#lean-to-paper).", "",
        "- **Compact** declarations are available in the pinned Git package. "
        "**Archive** links open [exact source snapshots](lean-sources/README.md). "
        "Import them from the [restored Zenodo proof project](REPRODUCE.md).",
        "- The **application** column links to Lean consumers, archive imports, or "
        "specific arithmetic and boundary checks.",
        "- The **verification** column links to the recorded Comparator, native export, and "
        "kernel evidence. [Read what each check establishes](ASSURANCE.md).",
        "- Machine-readable locators: [v0.1.2 navigation](numbered-results-navigation-v0.1.2.json), [v0.1.1 navigation](numbered-results-navigation.json) "
        "and [original v0.1.0 index](numbered-results.json).",
        f"- The [location receipt]({receipt_path}) records the PDF destinations and "
        "TeX statement boundaries checked against the first two manuscript editions. The current v0.1.2 index is copied from the versioned release archive.",
        "",
        "| Result and subject | v0.1.2 PDF | v0.1.1 PDF | v0.1.0 PDF | Lean declaration and access | Walkthrough | Application | Verification |",
        "| --- | --- | --- | --- | --- | --- | --- | --- |",
    ]
    for row, editorial_row, current_row in zip(rows, editorial_rows, current_rows, strict=True):
        label, page = row["label"], row["pdf_page"]
        editorial_page = editorial_row["editorial_location"]["page"]
        current_page = current_row["v0_1_2_location"]["page"]
        if type(current_page) is not int or current_page < 1:
            raise ValueError(f"Invalid v0.1.2 page for {label}")
        if type(editorial_page) is not int or editorial_page < 1:
            raise ValueError(f"Invalid v0.1.1 page for {label}")
        anchor = label.lower().replace(" ", "-").replace(".", "")
        name = f"[{label}](RESULT-NOTES.md#{anchor})"
        entries = []
        for entry in row["lean_declarations"]:
            path, line = entry["file"], entry["line"]
            declaration = f"`{entry['name']}`"
            uses[entry["name"]].append(
                f"{name} ([v0.1.2 p. {current_page}]({current_paper}{current_page}), "
                f"[v0.1.1 p. {editorial_page}]({editorial_paper}{editorial_page}), "
                f"[v0.1.0 p. {page}]({archive_paper}{page}))"
            )
            if path in compact:
                entries.append(f"**Compact:** [{declaration}](../{path}#L{line})")
            else:
                entries.append(f"**Archive:** [{declaration}](lean-sources/{path}#L{line})")
        verification = (
            "[Hosted replay](ASSURANCE.md#replay-theorem-11-without-rebuilding)"
            if label == "Theorem 1.1" else f"[Evidence](VERIFICATION.md#evidence-{anchor})"
        )
        out.append(
            f"| <a name=\"result-{anchor}\"></a>{name}: {titles[label]} | [p. {current_page}]({current_paper}{current_page}) "
            f"| [p. {editorial_page}]({editorial_paper}{editorial_page}) "
            f"| [p. {page}]({archive_paper}{page}) | {'<br>'.join(entries)} "
            f"| {walkthroughs.get(label, 'See result note')} | {applications.get(label, fallback)} "
            f"| {verification} |"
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
