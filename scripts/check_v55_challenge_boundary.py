"""Audit the complete Challenge interface and its single intentional placeholder."""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from check_v55_export_axioms import scan
from check_v55_repaired_exports import CONFIG, verify_v55_repaired_exports
from count_v55_repaired_export import count
from verify import ROOT, sha


EXPRESSION_CHILDREN = {
    "app": ("fn", "arg"), "lam": ("type", "body"), "forallE": ("type", "body"),
    "letE": ("type", "value", "body"), "proj": ("struct",),
}
EXPRESSION_LEAVES = {"sort", "bvar", "natVal", "strVal"}
DECLARATIONS = {"axiom", "def", "thm", "opaque", "quot", "inductive"}


def expression_fields(value, prefix=""):
    if isinstance(value, dict):
        for key, child in value.items():
            path = f"{prefix}.{key}" if prefix else key
            if key in ("type", "value", "rhs") and type(child) is int:
                yield path, child
            elif isinstance(child, (dict, list)):
                yield from expression_fields(child, path)
    elif isinstance(value, list):
        for index, child in enumerate(value):
            yield from expression_fields(child, f"{prefix}[{index}]")


def references_to_placeholder(path, expected, target):
    names = [()]
    flags = bytearray()
    references = []
    digest, size = sha256(), 0
    target_segments = tuple(target.split("."))
    with path.open("rb") as stream:
        for raw in stream:
            digest.update(raw)
            size += len(raw)
            row = json.loads(raw)
            if "in" in row:
                part = row.get("str", row.get("num"))
                if row["in"] != len(names) or not 0 <= part["pre"] < len(names):
                    raise ValueError("Invalid name index in the Challenge")
                names.append(names[part["pre"]] + (part.get("str", part.get("i")),))
            elif "ie" in row:
                if row["ie"] != len(flags):
                    raise ValueError("Invalid expression index in the Challenge")
                kind = next(key for key in row if key != "ie")
                value = row[kind]
                flag = 0
                if kind == "const":
                    name = names[value["name"]]
                    if name == ("sorryAx",):
                        flag = 1
                    elif name == target_segments:
                        flag = 2
                elif kind in EXPRESSION_CHILDREN:
                    for field in EXPRESSION_CHILDREN[kind]:
                        flag |= flags[value[field]]
                elif kind not in EXPRESSION_LEAVES:
                    raise ValueError(f"Unknown Challenge expression kind: {kind}")
                flags.append(flag)
            elif next(iter(row)) in DECLARATIONS:
                kind, declaration = next(iter(row.items()))
                bodies = ([body for group in declaration.values() for body in group]
                          if kind == "inductive" else [declaration])
                for body in bodies:
                    for field, index in expression_fields(body):
                        flag = flags[index]
                        if flag:
                            references.append({"declaration": ".".join(map(str, names[body["name"]])),
                                               "kind": kind, "field": field,
                                               "references_sorryAx": bool(flag & 1), "references_target": bool(flag & 2)})
    if {"size_bytes": size, "sha256": digest.hexdigest()} != expected:
        raise ValueError("The complete Challenge differs from the pinned export")
    wanted = [{"declaration": target, "kind": "thm", "field": "value", "references_sorryAx": True,
               "references_target": False}]
    if references != wanted:
        raise ValueError("The Challenge placeholder is used outside the declared target proof")
    return references


def main(challenge, repair_receipt):
    transfer = verify_v55_repaired_exports(repair_receipt)
    config_path = ROOT / CONFIG
    config = json.loads(config_path.read_bytes())
    target, = config["theorem_names"]
    expected = transfer["exports"]["challenge"]
    allowed = {tuple(name.split(".")) for name in (*config["permitted_axioms"], "sorryAx")}
    axioms = scan(challenge, expected, allowed)
    if not axioms["all_exported_axioms_permitted"] or {tuple(row["segments"]) for row in axioms["axioms"]} != allowed:
        raise ValueError("The exact Challenge has an unexpected axiom inventory")
    report = {"scope": "Complete Challenge interface and intentional placeholder; independent Solution verdicts are recorded separately.",
              "assembly_sha256": transfer["assembly_sha256"], "configuration_sha256": sha(config_path),
              "challenge_source_sha256": sha(ROOT / "comparator/archived/MixedB9Challenge.lean"),
              "target": target, "axiom_inventory": axioms, "declaration_inventory": count(challenge, expected),
              "placeholder_references": references_to_placeholder(challenge, expected, target)}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("challenge", type=Path)
    cli.add_argument("repair_receipt", type=Path)
    args = cli.parse_args()
    main(args.challenge.resolve(strict=True), args.repair_receipt.resolve(strict=True))
