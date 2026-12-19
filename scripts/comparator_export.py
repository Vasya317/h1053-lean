"""Export all comparison targets from the pinned Lean 4.36 workspace."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess


# Lake.Check.builtinTargets and primitiveTargets in the pinned toolchain.
PRIMITIVES = (
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft",
    "Nat.shiftRight", "String.ofList", "Char.ofNat", "List", "eagerReduce",
    "Nat", "String", "String.mk", "Char", "optParam", "autoParam", "semiOutParam", "outParam",
)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=("challenge", "solution"))
    parser.add_argument("output", type=Path)
    parser.add_argument("--config", type=Path, default=Path("comparator.json"))
    args = parser.parse_args()
    config = json.loads(args.config.read_text(encoding="utf-8"))
    axioms = config["permitted_axioms"]
    quotient = ("Quot", "Quot.mk", "Quot.lift", "Quot.ind") if "Quot.sound" in axioms else ()
    targets = (*quotient, *config["theorem_names"], *axioms, *PRIMITIVES, *config["definition_names"])
    command = ["lake", "env", "leanexport", config[f"{args.kind}_module"], "--", *targets]
    with args.output.open("xb") as stream:
        subprocess.run(command, stdout=stream, check=True)
    digest = hashlib.sha256()
    with args.output.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    print(f"{args.kind}: {args.output.stat().st_size} bytes, SHA-256 {digest.hexdigest()}", flush=True)


if __name__ == "__main__":
    main()
