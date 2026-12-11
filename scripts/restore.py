"""Restore the DOI-bound H1053 artifact without executing any archive member."""
import argparse
import hashlib
import json
import re
import shutil
import stat
import tempfile
import urllib.request
import zipfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
RELEASE = json.loads((ROOT / "release.json").read_bytes())
MIB = 1024 * 1024
LEAN_ARCHIVE = "H1053-Lean-source.zip"


def is_verified(path, expected):
    if not path.is_file() or path.stat().st_size != expected["size"]:
        return False
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest() == expected["sha256"]


def get_part(directory, local, index, received):
    name = f"{RELEASE['archive']['name']}.{index:03d}"
    dest = directory / name
    if is_verified(dest, received):
        print(f"Verified existing {name}", flush=True)
        return dest
    if dest.exists():
        raise ValueError(f"Existing part failed its hash, move it aside and rerun: {dest}")
    if local is not None:
        candidate = local / name
        if not is_verified(candidate, received):
            raise ValueError(f"Local part failed its hash: {candidate}")
        return candidate
    url = f"https://zenodo.org/records/{RELEASE['record']}/files/{name}?download=1"
    request = urllib.request.Request(url, headers={"User-Agent": "H1053-Lean-companion/0.1.0"})
    with tempfile.NamedTemporaryFile(dir=directory, suffix=".part", delete=False) as tmp:
        pending = Path(tmp.name)
    try:
        with urllib.request.urlopen(request, timeout=90) as response, pending.open("wb") as file:
            total = 0
            while block := response.read(8 * MIB):
                total += len(block)
                if total > received["size"]:
                    raise ValueError(f"Unexpected download length: {name}")
                file.write(block)
        if not is_verified(pending, received):
            raise ValueError(f"Downloaded part failed its hash: {name}")
        pending.replace(dest)
    finally:
        pending.unlink(missing_ok=True)
    print(f"Verified downloaded {name}", flush=True)
    return dest


def reconstruct(directory, local, workers):
    directory.mkdir(parents=True, exist_ok=True)
    spec = RELEASE["archive"]
    archive = directory / spec["name"]
    if is_verified(archive, spec):
        print(f"PASS: verified existing {archive.name}")
        return archive
    if archive.exists():
        raise ValueError(f"Existing archive failed its hash, move it aside and rerun: {archive}")
    with ThreadPoolExecutor(max_workers=workers) as pool:
        tasks = [pool.submit(get_part, directory, local, i, spec)
                 for i, spec in enumerate(RELEASE["parts"], 1)]
        parts = [job.result() for job in tasks]
    with tempfile.NamedTemporaryFile(dir=directory, suffix=".part", delete=False) as tmp:
        pending = Path(tmp.name)
    try:
        with pending.open("wb") as out:
            for path in parts:
                with path.open("rb") as inp:
                    shutil.copyfileobj(inp, out, length=8 * MIB)
        if not is_verified(pending, spec):
            raise ValueError("Reassembled archive failed its published hash")
        pending.replace(archive)
    finally:
        pending.unlink(missing_ok=True)
    print(f"PASS: all six parts and the reconstructed archive match the DOI-bound hashes")
    return archive


def checked_members(z):
    seen = set()
    files = set()
    for info in z.infolist():
        parts = info.filename.removesuffix("/").split("/")
        if any(not p or p in {".", ".."} or p.endswith((" ", "."))
               or re.search(r'[\\:*?"<>|\x00-\x1f]', p)
               or re.fullmatch(r"(?i)(?:CON|PRN|AUX|NUL|COM[1-9]|LPT[1-9])(?:\..*)?", p)
               for p in parts):
            raise ValueError(f"Unsafe archive path: {info.filename}")
        key = "/".join(parts).casefold()
        if key in seen:
            raise ValueError(f"Duplicate archive path: {info.filename}")
        seen.add(key)
        mode = stat.S_IFMT(info.external_attr >> 16)
        if mode not in (0, stat.S_IFREG, stat.S_IFDIR) or info.flag_bits & 1:
            raise ValueError(f"Not a plain unencrypted archive entry: {info.filename}")
        if not info.is_dir():
            files.add(key)
        yield info, parts
    for key in seen:
        while "/" in key:
            key = key.rsplit("/", 1)[0]
            if key in files:
                raise ValueError(f"Archive file used as a parent: {key}")


def unpack(archive, destination, selection=None):
    if destination.exists():
        raise FileExistsError(f"Refusing to overwrite {destination}")
    with zipfile.ZipFile(archive) as z, tempfile.TemporaryDirectory(dir=destination.parent) as temp:
        selected = [(info, parts) for info, parts in checked_members(z)
                    if not info.is_dir() and (selection is None or selection(info.filename))]
        temporary = Path(temp) / "tree"
        temporary.mkdir()
        for info, parts in selected:
            path = temporary.joinpath(*parts)
            path.parent.mkdir(parents=True, exist_ok=True)
            with z.open(info) as inp, path.open("xb") as out:
                shutil.copyfileobj(inp, out, length=MIB)
        temporary.rename(destination)
    print(f"Extracted {len(selected):,} files: {destination}")


def restore_lean(directory, bundle):
    source = bundle / LEAN_ARCHIVE
    with source.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != RELEASE["lean_sha256"]:
            raise ValueError("Lean source archive failed its hash")
    configs = {"lean-toolchain", "lakefile.toml", "lake-manifest.json", "README.md"}
    unpack(source, directory / "lean", lambda name: name.endswith(".lean") or name in configs)
    print("Large graph and manifest remain accessible in the exact source ZIP.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--from-parts", type=Path, help="Use verified local parts, without downloading")
    parser.add_argument("--jobs", type=int, choices=range(1, 7), default=2)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--verify-only", action="store_true", help="Do not extract any member")
    modes.add_argument("--lean", action="store_true", help="Also extract a complete Lake source project")
    args = parser.parse_args()
    directory = args.directory.resolve()
    bundle = directory / "published"
    archive = reconstruct(directory, args.from_parts, args.jobs)
    if not args.verify_only and not bundle.exists():
        unpack(archive, bundle)
    if args.lean:
        restore_lean(directory, bundle)
