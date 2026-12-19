"""Reconcile the archived Theorem 1.2 rank directions and Lean proof locators."""

import argparse
from collections import Counter
from contextlib import closing
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re
import sqlite3
import zipfile

from replay_finite import PINNED, bind_endpoints, digest, read, require


ROOT = "PublicationFormalization.H1053.h1053MixedB9_manuscript"
HEADER = re.compile(
    r"(?m)^[ \t]*(?:(?:public|private|protected|noncomputable)\s+)*"
    r"(?:theorem|lemma|def|abbrev)\s+([\w.]+)(?=\s|[:({\[])"
)


@lru_cache(maxsize=None)
def hilbert_coefficients(cubics, quadrics):
    coefficients = [1]
    for capacity in [2] * cubics + [1] * quadrics:
        updated = [0] * (len(coefficients) + capacity)
        for degree, coefficient in enumerate(coefficients):
            for exponent in range(capacity + 1):
                updated[degree + exponent] += coefficient
        coefficients = updated
    return coefficients


def rank_directions(endpoint_rows, rank_rows):
    ranks = {row["path"]: row for row in rank_rows}
    roster = bind_endpoints(endpoint_rows, ranks)
    balance = Counter()
    positive_shifts, changed_edges = 0, 0
    margin = None
    for endpoint in endpoint_rows:
        p, s, u = (endpoint[key] for key in ("p", "s", "u"))
        coefficients = hilbert_coefficients(p, s)
        socle = len(coefficients) - 1
        target_dimension = coefficients[u]
        source_dimension = sum(count * coefficients[i] for i, count in enumerate(endpoint["m"]))
        direction = endpoint["rank_type"]
        require((source_dimension >= target_dimension if direction == "cover"
                 else source_dimension <= target_dimension), "Rank direction disagrees with exact dimensions")
        balance[direction + ("_square" if source_dimension == target_dimension else "_strict")] += 1
        for path, pairs in endpoint["edges"]:
            rank = ranks[path]
            require(rank["H"] == target_dimension
                    and rank["D"] == sum(count * coefficients[i] for i, count in enumerate(rank["m"])),
                    f"Archived witness dimensions differ: {path}")
            shifted = False
            for a, b in pairs:
                # Injectivity of L^(a-b) from degree b to a, or its dual
                # surjectivity, requires that a+b does not exceed the socle.
                require(0 <= b <= a and a + b <= socle, f"Lefschetz range fails: {path}")
                if a != b:
                    shifted = True
                    positive_shifts += 1
                    difference = socle - a - b
                    margin = difference if margin is None else min(margin, difference)
            changed_edges += shifted
    return {**roster, "dimension_balance": dict(sorted(balance.items())),
            "strict_degree_shifts": positive_shifts, "edges_with_strict_shifts": changed_edges,
            "minimum_socle_margin_for_strict_shifts": margin}


def sections(source):
    headers = list(HEADER.finditer(source))
    declarations = {}
    offset, line = 0, 1
    for i, entry in enumerate(headers):
        start = entry.start()
        end = headers[i + 1].start() if i + 1 < len(headers) else len(source)
        line += source.count("\n", offset, start)
        declarations[entry[1]] = line, source[start:end]
        offset = start
    return declarations


def source_links(scope, archive):
    by_file = {}
    links = {}
    for request, row in sorted(scope.items()):
        file = row["source"]
        if file not in by_file:
            bytes_ = archive.read(file)
            by_file[file] = sha256(bytes_).hexdigest(), sections(bytes_.decode("utf-8"))
        actual, declarations = by_file[file]
        require(actual == row["source_sha256"].lower(), f"Different archived source bytes: {file}")
        references = []
        for name in row["declarations"]:
            namespace, leaf = name.rsplit(".", 1)
            require(leaf in declarations, f"Missing archived declaration: {name}")
            line, body = declarations[leaf]
            target = name
            proof_line = line
            if request.startswith(("b8:", "b9u5:")):
                require("f06ArchiveRank_lateWitness" in body, f"Missing rank bridge: {name}")
                identifiers = re.findall(r"(?m)^\s*refine \(([\w.]+) K\)\.trans\b", body)
                rank, = [identifier for identifier in identifiers if identifier.lower().endswith("archiverank")]
                require(rank in declarations, f"Missing reachable rank declaration: {rank}")
                target = namespace + "." + rank
                proof_line = declarations[rank][0]
            references.append({"archived_name": name, "archived_line": line,
                               "proof_name": target, "proof_line": proof_line})
        require(references, f"Missing proof locators: {request}")
        links[request] = {"source": file, "source_sha256": actual, "references": references}
    return links


def graph_membership(plan, expected_sha, graph_sha, links):
    plan = plan.resolve(strict=True)
    require(digest(plan) == expected_sha, "Unexpected V55 target plan bytes")
    companions = {str(plan) + suffix for suffix in ("-wal", "-journal")}
    require(not any(Path(path).exists() for path in companions), "The V55 target plan is not immutable")
    with closing(sqlite3.connect(plan.as_uri() + "?mode=ro&immutable=1", uri=True)) as db:
        roots = db.execute("SELECT root,graph_sha256,nodes FROM binding").fetchall()
        require(roots == [(ROOT, graph_sha, 2718342)], "Different rooted V55 dependency graph")
        checked = set()
        for row in links.values():
            module = row["source"].removesuffix(".lean").replace("/", ".")
            for reference in row["references"]:
                name = reference["proof_name"]
                if (module, name) in checked:
                    continue
                require(db.execute(
                    "SELECT 1 FROM objects JOIN targets USING(idx) WHERE module=? AND name=?", (module, name)
                ).fetchall() == [(1,)], f"Declaration is missing from the rooted proof graph: {name}")
                checked.add((module, name))
    return {"graph_sha256": graph_sha.lower(), "plan_sha256": expected_sha,
            "distinct_rank_declarations_on_rooted_graph": len(checked)}


def audit(folder, plan=None, plan_sha=None):
    for name in ("endpoint-witness-map.json", "rank-protocol-index.json", "mathematical-scope.json",
                 "H1053-Lean-source.zip"):
        require(digest(folder / name) == PINNED[name], f"Different published input: {name}")
    dimensions = rank_directions(read(folder / "endpoint-witness-map.json")["rows"],
                                 read(folder / "rank-protocol-index.json")["rows"])
    scope = read(folder / "mathematical-scope.json")["rank_requests"]
    with zipfile.ZipFile(folder / "H1053-Lean-source.zip") as archive:
        manifest = json.loads(archive.read("MANIFEST.json"))
        require(archive.read("mathematical-scope.json") == (folder / "mathematical-scope.json").read_bytes(),
                "The archive and separate scope indexes differ")
        links = source_links(scope, archive)
    direct = sum(all(item["archived_name"] == item["proof_name"] for item in row["references"])
                 for row in links.values())
    require((len(links), direct) == (274, 65), "Different direct and adapted witness roster")
    graph_sha = manifest["disk_graph_replay"]["object_graph_sha256"]
    summary = {"rank_directions": dimensions, "source_requests": len(links), "direct_requests": direct,
               "adapted_requests": len(links) - direct, "source_files": len({row["source"] for row in links.values()}),
               "source_links_sha256": sha256((json.dumps(links, sort_keys=True) + "\n").encode()).hexdigest()}
    if plan:
        summary["rooted_proof_graph"] = graph_membership(plan, plan_sha, graph_sha, links)
    return summary, links


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("published", type=Path)
    parser.add_argument("--target-plan", type=Path, help="Optional SQLite roster of the exact rooted V55 proof graph")
    parser.add_argument("--target-plan-sha256")
    parser.add_argument("--expected", type=Path, help="Compare the reproduced scope with a recorded receipt")
    parser.add_argument("--write-locators", type=Path, help="Create a source locator index")
    args = parser.parse_args()
    if bool(args.target_plan) != bool(args.target_plan_sha256):
        parser.error("--target-plan and --target-plan-sha256 must be supplied together")
    summary, links = audit(args.published, args.target_plan, args.target_plan_sha256)
    if args.expected:
        expected = read(args.expected)["result"]
        require(summary == {key: expected[key] for key in summary}, "The recorded replay evidence differs")
    if args.write_locators:
        with args.write_locators.open("x", encoding="utf-8", newline="\n") as out:
            out.write(json.dumps(links, sort_keys=True) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
