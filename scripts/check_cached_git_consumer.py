"""Apply the compact H1053 results from a public Git checkout using retained objects."""

import argparse
import json
import subprocess
from pathlib import Path

from check_git_consumer import PACKAGE, REPO, git_dependency
from verify import ROOT, sha


APPLICATIONS = (
    "ImportH1053", "ImportTwoCubics", "ImportWidthFour",
    "ImportVariableBound", "ImportPrimeWindow",
)


def git(work, *args):
    return subprocess.check_output(["git", "-C", str(work), *args], text=True).strip()


def write_exact(path, data):
    if path.exists():
        if path.read_bytes() != data:
            raise ValueError(f"{path.name} differs from the requested Git consumer")
    else:
        path.write_bytes(data)


def check(work, cache, revision):
    config = '''name = "h1053_external_consumer"
reservoir = false
defaultTargets = []

[leanOptions]
warningAsError = true

''' + git_dependency(revision)
    package = work / ".lake" / "packages" / PACKAGE
    package.parent.mkdir(parents=True, exist_ok=True)
    if not package.exists():
        subprocess.run(["git", "clone", "--no-tags", "--no-checkout", REPO, str(package)], check=True)
        git(package, "checkout", "--detach", revision)
    if git(package, "remote", "get-url", "origin") != REPO or git(package, "rev-parse", "HEAD") != revision:
        raise ValueError("The installed source does not match the exact public Git pin")
    if git(package, "status", "--porcelain"):
        raise ValueError("The installed Git source has local changes")

    inventory = json.loads((package / "docs" / "compact-sources.json").read_bytes())["files"]
    for path, digest in inventory.items():
        if sha(cache / path) != digest:
            raise ValueError(f"Retained workspace differs from the release source: {path}")
    for name in ("PublicationFormalization.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        if (cache / name).read_bytes() != (package / name).read_bytes():
            raise ValueError(f"Retained workspace has different build inputs: {name}")

    manifest = json.loads((package / "lake-manifest.json").read_bytes())
    overrides = []
    for pin in manifest["packages"]:
        dependency_source = cache / ".lake" / "packages" / pin["name"]
        if git(dependency_source, "rev-parse", "HEAD") != pin["rev"] or git(dependency_source, "status", "--porcelain"):
            raise ValueError(f"Retained dependency checkout differs from the Git pin: {pin['name']}")
        pin["inherited"] = True
        overrides.append({
            "name": pin["name"], "scope": pin["scope"], "inherited": True, "type": "path",
            "dir": dependency_source.as_posix(), "configFile": pin["configFile"],
            "manifestFile": pin["manifestFile"],
        })
    manifest["name"] = "h1053_external_consumer"
    manifest["packages"].insert(0, {
        "name": PACKAGE, "scope": "", "inherited": False, "type": "git", "url": REPO,
        "rev": revision, "inputRev": revision, "subDir": None,
        "configFile": "lakefile.toml", "manifestFile": "lake-manifest.json",
    })
    write_exact(work / "lakefile.toml", config.encode())
    write_exact(work / "lean-toolchain", (package / "lean-toolchain").read_bytes())
    write_exact(work / "lake-manifest.json", (json.dumps(manifest, indent=2) + "\n").encode())
    paths = work / "retained-dependency-paths.json"
    write_exact(paths, (json.dumps({"version": manifest["version"], "packages": overrides}, indent=2) + "\n").encode())

    source_objects = cache / ".lake" / "build" / "lib" / "lean"
    if not (source_objects / "PublicationFormalization.olean").is_file():
        raise ValueError("Build the compact package in the retained workspace first")
    library = package / ".lake" / "build" / "lib" / "lean"
    for source in source_objects.rglob("*"):
        if source.is_file() and any(part in source.suffixes for part in (".olean", ".ilean", ".ir")):
            target = library / source.relative_to(source_objects)
            target.parent.mkdir(parents=True, exist_ok=True)
            write_exact(target, source.read_bytes())

    for name in APPLICATIONS:
        example = name + ".lean"
        write_exact(work / example, (package / "examples" / "consumer" / example).read_bytes())
        subprocess.run(
            ["lake", "--packages", paths.name, "env", "lean", "-j1", "-DwarningAsError=true", example],
            cwd=work, check=True,
        )
        print(f"PASS: {name} in the independent Git consumer from {revision}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work_dir", type=Path, help="A separate local Lake consumer directory")
    parser.add_argument("--revision", required=True, help="Exact 40-character public Git SHA")
    parser.add_argument("--retained-workspace", type=Path, default=ROOT,
                        help="Checkout with matching sources, pinned dependencies and built proof objects")
    args = parser.parse_args()
    check(args.work_dir.resolve(), args.retained_workspace.resolve(strict=True), args.revision)
