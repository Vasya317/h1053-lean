"""Build a separate Lake consumer using an exact public Git revision."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
PUBLISHED_REV = "8404958d3b1aac56c92da4385758d9f1d236e009"
REPO = "https://github.com/Vasya317/h1053-lean.git"
PACKAGE = "publication_formalization"


def git_dependency(revision):
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise ValueError("Use a full, lowercase Git SHA, not a branch or tag")
    return f'''[[require]]
name = "{PACKAGE}"
git = "{REPO}"
rev = "{revision}"
'''


def project_config(revision, smoke=False):
    target = "SmokeH1053" if smoke else "ImportH1053"
    return f'''name = "h1053_external_consumer"
reservoir = false
defaultTargets = ["{target}"]

[leanOptions]
warningAsError = true

{git_dependency(revision)}
[[lean_lib]]
name = "{target}"
'''.encode()


def pins(manifest):
    return {entry["name"]: (entry["type"], entry.get("url"), entry.get("rev"), entry.get("subDir"))
            for entry in json.loads(manifest.read_bytes())["packages"]}


def check(work, revision, bootstrap, smoke):
    config = project_config(revision, smoke)
    target = "SmokeH1053" if smoke else "ImportH1053"
    example = f"{target}.lean"
    files = {
        "lakefile.toml": config,
        "lean-toolchain": (ROOT / "lean-toolchain").read_bytes(),
        example: (ROOT / "examples/consumer" / example).read_bytes(),
    }
    if work.exists() and any(work.iterdir()) and not (work / "lakefile.toml").is_file():
        raise ValueError("Choose a new or previously initialized consumer directory")
    work.mkdir(parents=True, exist_ok=True)
    for name, data in files.items():
        dest = work / name
        if dest.exists() and dest.read_bytes() != data:
            raise ValueError(f"Not overwriting a different {dest}; choose another directory")
        if not dest.exists():
            with dest.open("xb") as stream:
                stream.write(data)

    # Check pins before downloading the optional third-party cache, only once.
    update_env = {**os.environ, "MATHLIB_NO_CACHE_ON_UPDATE": "1"}
    subprocess.run(["lake", "update", PACKAGE], cwd=work, env=update_env, check=True)
    got = pins(work / "lake-manifest.json")
    package_pin = got.pop(PACKAGE, None)
    source = work / ".lake" / "packages" / PACKAGE
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True).strip()
    if package_pin != ("git", REPO, revision, None) or head != revision:
        raise ValueError(f"Lake did not resolve the exact Git dependency {revision}")
    if (source / "lean-toolchain").read_text().strip() != files["lean-toolchain"].decode().strip():
        raise ValueError("The consumer and Git dependency use different Lean toolchains")
    if got != pins(source / "lake-manifest.json"):
        raise ValueError("Resolved transitive Git dependencies differ from the published lockfile")
    if bootstrap:
        subprocess.run(["lake", "exe", "cache", "get"], cwd=work, check=True)
    subprocess.run(["lake", "build", "--fail-fast", target], cwd=work, check=True)
    print(f"PASS: {target} built in an external Lake project using {REPO}@{revision}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work_dir", type=Path, help="New directory or resume an identical consumer")
    parser.add_argument("--revision", default=PUBLISHED_REV, help="Full Git SHA; defaults to v0.1.0")
    parser.add_argument("--bootstrap", action="store_true", help="Download pinned third-party Mathlib caches")
    parser.add_argument("--smoke", action="store_true", help="Build only the light rank and pairing imports")
    args = parser.parse_args()
    check(args.work_dir.resolve(), args.revision, args.bootstrap, args.smoke)
