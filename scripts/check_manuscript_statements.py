"""Reconcile both pinned TeX editions and the 41 published Lean source locators."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from verify import ROOT, unique_roots


def digest(value):
    return sha256(value).hexdigest().upper()


def block(lines, meta):
    return "\n".join(lines[meta["tex_first_line"] - 1:meta["tex_last_line"]])


def check(original_tex, editorial_tex):
    docs = ROOT / "docs"
    index = docs / "numbered-results.json"
    original = json.loads(index.read_bytes())
    navigation = json.loads((docs / "numbered-results-navigation.json").read_bytes())
    expected_roots = unique_roots(index)
    if digest(index.read_bytes()) != navigation["published_index_sha256"]:
        raise ValueError("The original result index differs from the editorial navigation pin")
    before_raw, after_raw = [path.read_bytes() for path in (original_tex, editorial_tex)]
    if (digest(before_raw) != navigation["published_tex_sha256"]
            or digest(after_raw) != navigation["editorial_tex_sha256"]):
        raise ValueError("A TeX edition differs from the published navigation pin")
    before = before_raw.decode("utf-8").splitlines()
    after = after_raw.decode("utf-8").splitlines()
    seen = set()
    for old, new in zip(original["results"], navigation["results"], strict=True):
        label = old["label"]
        a, b = block(before, old), block(after, new["editorial_location"])
        hashes = [digest((a + ending).replace("\n", newline).encode("utf-8"))
                  for newline in ("\n", "\r\n") for ending in ("", "\n")]
        if (new["label"] != label or old["statement_sha256"] not in hashes
                or old["lean_declarations"] != new["lean_declarations"]):
            raise ValueError(f"{label}: frozen statement or Lean index binding differs")
        if a != b:
            raise ValueError(f"{label}: statement text differs between the two editions")
        for declaration in old["lean_declarations"]:
            name, path = declaration["name"], declaration["file"]
            if name in seen:
                continue
            source = ROOT / path
            if not source.is_file():
                source = docs / "lean-sources" / path
            raw = source.read_bytes()
            if digest(raw) != declaration["sha256"]:
                raise ValueError(f"{label}: wrong exact source: {path}")
            line = raw.decode("utf-8").splitlines()[declaration["line"] - 1]
            if not re.search(r"(?<!\w)" + re.escape(name.rsplit(".", 1)[-1]) + r"(?!\w)", line):
                raise ValueError(f"{label}: declaration name absent from the pinned line: {path}")
            seen.add(name)
        print(f"{label}: identical pinned statement text")
    if seen != set(expected_roots):
        raise ValueError("The reconciliation did not cover all distinct Lean source locators")
    print(f"PASS: {len(original['results'])} identical numbered statements and {len(seen)} exact Lean source locators.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("original_tex", type=Path)
    cli.add_argument("editorial_tex", type=Path)
    args = cli.parse_args()
    check(args.original_tex, args.editorial_tex)
