"""Reproduce the exact complete Solution axiom inventory after the V55 repair."""

import argparse
import json
from pathlib import Path

from check_v55_export_axioms import scan
from check_v55_repaired_exports import verify_v55_repaired_exports
from verify import ROOT, sha


def main(solution, receipt):
    transfer = verify_v55_repaired_exports(receipt)
    configuration = ROOT / "comparator/archived/mixed-b9.json"
    allowed = {tuple(name.split(".")) for name in json.loads(configuration.read_bytes())["permitted_axioms"]}
    report = scan(solution, transfer["exports"]["solution"], allowed)
    report.update(member="solution", assembly_sha256=transfer["assembly_sha256"], config_sha256=sha(configuration))
    print(json.dumps(report, indent=2))
    return int(not report["all_exported_axioms_permitted"] or {tuple(row["segments"]) for row in report["axioms"]} != allowed)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("solution", type=Path)
    cli.add_argument("repair_receipt", type=Path)
    args = cli.parse_args()
    raise SystemExit(main(args.solution.resolve(strict=True), args.repair_receipt.resolve(strict=True)))
