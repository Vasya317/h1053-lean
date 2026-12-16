"""Render the H1053 verification matrix from the published index and receipts."""

import argparse
import json

from verify import ROOT, sha, unique_roots


ARITHMETIC = {
    "Theorem 1.1": ("specialization", "Five-variable squarefree multiplication ranks"),
    "Theorem 1.2": ("certificate", "Appendix A.1 witness b9u6_001, one matrix over F_2"),
    "Example 1.3": ("calculation", "Two explicit cubics and the repeated-cubic case"),
    "Proposition 6.2": ("calculation", "All 358 bounded-profile dimension margins"),
    "Theorem 6.3": ("specialization", "Maximal-rank specialization over F_101"),
    "Corollary 6.7": ("hypotheses", "Strict variable bound and positive truncation"),
    "Theorem 9.2": ("specialization", "One cubic on a base with a geometrically prime comparison ideal"),
    "Theorem 9.4": ("specialization", "The same cubic on a base with product avoidance"),
    "Theorem 9.5": ("specialization", "Maximal-rank specialization with a nonreduced early equation"),
    "Theorem 9.6": ("hypotheses", "Source and central inequalities for offsets 5 and 3"),
    "Theorem 9.7": ("hypotheses", "Equality of the Hilbert functions and the two-step relation profile"),
    "Theorem 9.8": ("hypotheses", "Divided-power contraction support and the three-step dimensions"),
    "Theorem 9.9": ("hypotheses", "Variable bound and relation dimensions for two quartics"),
    "Theorem 9.10": ("hypotheses", "Grid Hilbert profile and the finite Macaulay inequalities"),
    "Theorem 9.11": ("conditional", "Mixed ranks assuming maximal rank for the degree-(N-9) group"),
    "Corollary 9.12": ("conditional", "The common numerical calculation under the paired-base hypotheses"),
}
CHECKS = (
    ("mathematical_correspondence", "Paper"),
    ("artifact_integrity", "Bytes"),
    ("archived_lean_evidence", "Archive"),
    ("source_build", "Build"),
    ("lean_import", "Import"),
    ("downstream_application", "Application"),
    ("arithmetic_certificate", "Arithmetic"),
    ("statement_comparison", "Comparison"),
    ("comparator", "Comparator"),
    ("kernel_replay", "Kernel replay"),
)
STATE = {
    "documented": "Guide",
    "verified_bytes": "Pinned",
    "archived": "Recorded",
    "compact_rebuild": "Compact",
    "targeted_build": "Targeted",
    "checked": "Checked",
    "retained_objects": "Retained objects",
    "local_consumer": "Local consumer",
    "git_consumer": "Git consumer",
    "archive_application": "Archive application",
    "lean_type_check": "Local type check",
    "specialization": "Specialization",
    "certificate": "Certificate",
    "calculation": "Calculation",
    "hypotheses": "Hypotheses",
    "conditional": "Conditional",
    "hosted_exports": "Hosted exports",
    "unlisted": "Unlisted",
}


def check(state, evidence=None, scope=None):
    row = {"state": state}
    if evidence is not None:
        row["evidence"] = evidence
    if scope is not None:
        row["scope"] = scope
    return row


def catalogue():
    docs = ROOT / "docs"
    index = docs / "numbered-results.json"
    roots = unique_roots(index)
    rows = json.loads(index.read_bytes())["results"]
    archive_path = "verification/published-archive-scope-v1.json"
    archive = json.loads((docs / archive_path).read_bytes())
    release = json.loads((ROOT / "release.json").read_bytes())
    if (
        archive["numbered_index_sha256"] != sha(index)
        or archive["lean_archive"]["sha256"] != release["lean_sha256"]
        or archive["lean_archive"]["mapped_declarations_in_checked_roots"] != len(roots)
        or archive["numbered_results"] != len(rows)
    ):
        raise ValueError("The archived evidence scope differs from the published result index")
    compact_path = "verification/compact-clean-rebuild-v1.json"
    compact = json.loads((docs / compact_path).read_bytes())
    built = set(compact["accepted_declarations"])
    if not built <= roots.keys() or compact["build"]["exit_code"] != 0:
        raise ValueError("Invalid compact-build receipt")
    comparator_path = "verification/theorem-1-1-hosted-comparator-v1.json"
    comparator = json.loads((docs / comparator_path).read_bytes())
    if comparator["job_conclusion"] != "success" or comparator["sandboxed_comparator_exit_code"] != 0:
        raise ValueError("The hosted Comparator evidence has no successful verdict")

    declarations = {}
    for name in sorted(roots):
        declarations[name] = {
            "artifact_integrity": check("verified_bytes", "numbered-results.json", roots[name]["sha256"]),
            "archived_lean_evidence": check("archived", archive_path),
            "source_build": check("compact_rebuild", compact_path) if name in built else check("unlisted"),
            "lean_import": check("unlisted"),
            "downstream_application": check("unlisted"),
            "statement_comparison": check("unlisted"),
            "comparator": check("unlisted"),
            "kernel_replay": check("unlisted"),
        }

    quad = declarations["PublicationFormalization.H1053.h1053QuadraticFull"]
    quad.update(
        lean_import=check("checked", compact_path),
        downstream_application=check(
            "local_consumer", compact_path, "Separate Lake project using a local source dependency"
        ),
        statement_comparison=check("checked", "verification/theorem-1-1-statement-match-v1.json"),
        comparator=check("hosted_exports", comparator_path),
        kernel_replay=check("hosted_exports", comparator_path, "Six recorded kernel checkers"),
    )
    declarations["PublicationFormalization.H1053.h1053MixedB9_manuscript"]["lean_import"] = check(
        "retained_objects", "REPRODUCE.md#c-import-only-theorem-12"
    )
    readers_path = "verification/reader-applications-v2.json"
    readers = json.loads((docs / readers_path).read_bytes())
    compact_run = readers["compact"]
    archive_run = readers["archive_import"]
    for run in (compact_run, archive_run, readers["expanded_package_verification"],
                *readers["new_source_compilations"]):
        require_successful_evidence(run, docs / "verification")
    for name in compact_run["built_declarations"]:
        declarations[name].update(
            source_build=check("targeted_build", readers_path, "Compiled the exact source with retained dependencies"),
            lean_import=check("checked", readers_path),
            downstream_application=check(
                "local_consumer", readers_path, "Separate Lake project using a local source dependency"
            ),
        )
    for name in archive_run["imported_declarations"]:
        declarations[name]["lean_import"] = check("retained_objects", readers_path)
    declarations[archive_run["applied_declaration"]]["downstream_application"] = check(
        "archive_application", readers_path, "Applied from a reader file using the restored proof project"
    )
    git_reader_path = "verification/git-reader-applications-v1.json"
    git_reader = json.loads((docs / git_reader_path).read_bytes())
    require_successful_evidence(git_reader["run"], docs / "verification", git_reader["inputs_sha256"])
    for name in git_reader["applications"]:
        declarations[name]["downstream_application"] = check(
            "git_consumer", git_reader_path, "Independent Git consumer at the exact public revision with retained objects"
        )
    local_receipts = (
        "corollary-6-7-local-check-v1.json",
        "theorem-6-3-local-check-v1.json",
        "theorem-9-2-local-check-v1.json",
    )
    for receipt in local_receipts:
        local_path = "verification/" + receipt
        local = json.loads((docs / local_path).read_bytes())
        type_check = local["local_type_check"]
        for run in (local["source_build"], type_check):
            require_successful_evidence(run, docs / "verification", local["inputs_sha256"])
        if not type_check["strict_type_match"] or not type_check["negative_control_rejected_as_type_mismatch"]:
            raise ValueError(f"The type comparison is incomplete: {receipt}")
        declarations[local["published_declaration"]]["statement_comparison"] = check(
            "lean_type_check", local_path, "Exact type matched and the modified bound was rejected"
        )
    archived_path = "verification/archived-comparator-local-v1.json"
    archived = json.loads((docs / archived_path).read_bytes())
    archived_checks = archived["local_type_controls"]
    for run in (archived_checks, *archived["challenge_checks"].values(),
                archived["solution_checks"]["two_late"]):
        require_successful_evidence(run, docs / "verification", archived["inputs_sha256"])
    if archived["lean_archive_sha256"] != archive["lean_archive"]["sha256"]:
        raise ValueError("The archived comparison route refers to the wrong proof archive")
    for name, scope in archived_checks["negative_controls"].items():
        declarations[name]["statement_comparison"] = check("lean_type_check", archived_path, scope)

    results = []
    for row in rows:
        label = row["label"]
        slug = label.lower().replace(" ", "-").replace(".", "")
        arithmetic = check("unlisted")
        if label in ARITHMETIC:
            state, scope = ARITHMETIC[label]
            evidence = {
                "Theorem 1.2": "THEOREM-1.2.md#replay-the-arithmetic",
                "Example 1.3": "TWO-CUBICS.md#compute-the-quotient",
            }.get(label, "../examples/worked_ranks.py")
            arithmetic = check(state, evidence, scope)
        results.append(
            {
                "label": label,
                "declarations": [entry["name"] for entry in row["lean_declarations"]],
                "checks": {
                    "mathematical_correspondence": check("documented", f"RESULT-NOTES.md#{slug}"),
                    "arithmetic_certificate": arithmetic,
                },
            }
        )
    return {"schema": "h1053-evidence-matrix-v1", "results": results, "declarations": declarations}


def require_successful_evidence(run, log_folder, inputs=None):
    if run["exit_code"] != 0 or sha(log_folder / run["log"]) != run["sha256"]:
        raise ValueError(f"Invalid evidence log: {run['log']}")
    for path, digest in (inputs if inputs is not None else run["inputs_sha256"]).items():
        if sha(ROOT / path) != digest:
            raise ValueError(f"Evidence input digest differs: {path}")


def cell(checks):
    displayed = []
    for item in checks:
        status = STATE[item["state"]]
        if "evidence" in item:
            status = f"[{status}]({item['evidence']})"
        if status not in displayed:
            displayed.append(status)
    return "<br>".join(displayed)


def render(data):
    lines = [
        "# Verification matrix",
        "",
        "This matrix covers all 32 numbered results and their 41 named declarations.",
        "The [machine-readable matrix](verification/result-evidence-v1.json) retains",
        "declaration-level entries and the scope of each arithmetic replay.",
        "",
        "- **Guide** links to the prose correspondence and its statement locators.",
        "- **Pinned** refers to statement and Lean source identifiers in the published index.",
        "- **Recorded** refers to the Lean evidence reported by the original proof archive.",
        "- **Compact** records the source build of 184 local H1053 modules with a pinned",
        "  third-party cache. **Targeted** records the build of selected exact modules with",
        "  retained dependencies. **Retained objects** records an import with existing objects.",
        "- **Local consumer** links to the completed application from the separate Lake project.",
        "  **Git consumer** records an application from a public Git revision using retained objects.",
        "  **Archive application** links to a reader example using the restored proof project.",
        "- **Local type check** records a Lean type match and a rejected negative control.",
        "- **Hosted exports** links to the recorded comparison or kernel checks of an export.",
        "  The [assurance guide](ASSURANCE.md) gives the exact comparison and replay scope.",
        "- **Unlisted** indicates a check without a receipt listed here. Two entries in one cell",
        "  reflect different statuses across the declarations of that result.",
        "",
        "| Result | " + " | ".join(title for _, title in CHECKS) + " |",
        "| " + " | ".join(["---"] * (len(CHECKS) + 1)) + " |",
    ]
    for row in data["results"]:
        locator = row["checks"]["mathematical_correspondence"]["evidence"]
        anchor = locator.split("#", 1)[1]
        cells = [f'<a name="evidence-{anchor}"></a>[{row["label"]}]({locator})']
        for key, _ in CHECKS:
            checks = (
                [row["checks"][key]] if key in row["checks"]
                else [data["declarations"][name][key] for name in row["declarations"]]
            )
            cells.append(cell(checks))
        lines.append("| " + " | ".join(cells) + " |")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate the public matrix files")
    args = parser.parse_args()
    data = catalogue()
    generated = {
        "docs/VERIFICATION.md": render(data),
        "docs/verification/result-evidence-v1.json": json.dumps(data, indent=2) + "\n",
    }
    for name, content in generated.items():
        path = ROOT / name
        if args.write:
            path.write_text(content, encoding="utf-8", newline="\n")
        elif path.read_text(encoding="utf-8") != content:
            raise SystemExit(f"{name} is out of sync. Run scripts/render_evidence.py --write.")
