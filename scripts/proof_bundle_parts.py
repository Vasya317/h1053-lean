"""Transfer one exact proof-export archive as bounded, hash-verified parts."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
from tempfile import NamedTemporaryFile, TemporaryDirectory


MANIFEST = "proof-export-parts-v1.json"
CHUNK = 1024**2
DEFAULT_PART_BYTES = 512 * CHUNK
SAFE_ARCHIVE = re.compile(r"[a-z0-9][a-z0-9.-]*\.tar\.gz\Z")
DIGEST = re.compile(r"[0-9a-f]{64}\Z")


def transfer(source, destination, length, whole):
    digest = sha256()
    remaining = length
    while remaining:
        block = source.read(min(remaining, CHUNK))
        if not block:
            raise ValueError("A proof archive or part ended before its recorded size")
        whole.update(block)
        digest.update(block)
        destination.write(block)
        remaining -= len(block)
    return digest.hexdigest()


def part_name(archive, index):
    return f"{archive}.part{index:04d}"


def publish_new(temporary, output):
    if os.name == "nt":
        temporary.rename(output)
    else:
        os.link(temporary, output)
        temporary.unlink()


def compare_part(source, path, length, whole):
    if path.resolve(strict=True) != path or not path.is_file() or path.stat().st_size != length:
        raise ValueError(f"Invalid retained proof archive part: {path.name}")
    digest = sha256()
    remaining = length
    with path.open("rb") as part:
        while remaining:
            block = source.read(min(remaining, CHUNK))
            if not block or block != part.read(len(block)):
                raise ValueError(f"Retained proof archive part differs: {path.name}")
            whole.update(block)
            digest.update(block)
            remaining -= len(block)
        if part.read(1):
            raise ValueError(f"Retained proof archive part grew: {path.name}")
    return digest.hexdigest()


def split_bundle(archive, output, expected, part_bytes=DEFAULT_PART_BYTES, *, resume=False):
    if not SAFE_ARCHIVE.fullmatch(archive.name) or not DIGEST.fullmatch(expected) or part_bytes <= 0:
        raise ValueError("Expected a .tar.gz archive name, SHA-256 and positive part size")
    size = archive.stat().st_size
    if not size:
        raise ValueError("The exact proof archive is empty")
    output.mkdir(exist_ok=resume)
    if output.resolve(strict=True) != output or not output.is_dir():
        raise ValueError("Choose a canonical local directory for the proof parts")
    whole = sha256()
    parts = []
    with TemporaryDirectory(prefix=".proof-part-", dir=output.parent) as stage, archive.open("rb") as source:
        stage = Path(stage)
        for index, offset in enumerate(range(0, size, part_bytes), start=1):
            name = part_name(archive.name, index)
            length = min(part_bytes, size - offset)
            path = output / name
            if resume and path.exists():
                digest = compare_part(source, path, length, whole)
            else:
                pending = stage / name
                with pending.open("xb") as part:
                    digest = transfer(source, part, length, whole)
                publish_new(pending, path)
            parts.append({"file": name, "bytes": length, "sha256": digest})
        if source.read(1) or whole.hexdigest() != expected:
            raise ValueError("The proof archive differs from the exact input SHA-256")
        extra = {path.name for path in output.iterdir()} - {MANIFEST, *(row["file"] for row in parts)}
        if extra:
            raise ValueError(f"Unexpected files in the proof parts directory: {sorted(extra)}")
        record = {"schema": MANIFEST.removesuffix(".json"),
                  "archive": {"file": archive.name, "bytes": size, "sha256": expected},
                  "parts": parts}
        data = (json.dumps(record, indent=2) + "\n").encode("utf-8")
        manifest = output / MANIFEST
        if resume and manifest.exists():
            if manifest.resolve(strict=True) != manifest or manifest.read_bytes() != data:
                raise ValueError("The retained proof-parts manifest differs")
        else:
            pending = stage / MANIFEST
            pending.write_bytes(data)
            publish_new(pending, manifest)
    print(f"PASS: {len(parts)} parts; manifest SHA-256 {sha256(data).hexdigest()}", flush=True)
    return record


def manifest_record(path, expected):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != expected:
        raise ValueError("The proof-parts manifest SHA-256 differs")
    record = json.loads(raw)
    archive, parts = record["archive"], record["parts"]
    if (record["schema"] != MANIFEST.removesuffix(".json")
            or not SAFE_ARCHIVE.fullmatch(archive["file"]) or not DIGEST.fullmatch(archive["sha256"])
            or type(archive["bytes"]) is not int or archive["bytes"] <= 0 or not parts):
        raise ValueError("Invalid proof-parts manifest")
    for index, row in enumerate(parts, start=1):
        if (row["file"] != part_name(archive["file"], index) or type(row["bytes"]) is not int
                or row["bytes"] <= 0 or not DIGEST.fullmatch(row["sha256"])):
            raise ValueError(f"Invalid proof archive part at position {index}")
    if sum(row["bytes"] for row in parts) != archive["bytes"]:
        raise ValueError("The part sizes do not cover the proof archive")
    return record


def join_bundle(manifest, output, manifest_sha256):
    record = manifest_record(manifest, manifest_sha256)
    archive, parts = record["archive"], record["parts"]
    if output.name != archive["file"] or output.exists():
        raise ValueError("Choose a fresh output using the exact proof archive name")
    whole = sha256()
    with NamedTemporaryFile(dir=output.parent, suffix=".unverified", delete=False) as dest:
        temporary = Path(dest.name)
        for row in parts:
            path = manifest.parent / row["file"]
            if path.resolve(strict=True) != path or not path.is_file() or path.stat().st_size != row["bytes"]:
                raise ValueError(f"Invalid proof archive part: {row['file']}")
            with path.open("rb") as part:
                digest = transfer(part, dest, row["bytes"], whole)
                if part.read(1) or digest != row["sha256"]:
                    raise ValueError(f"Proof part SHA-256 differs: {row['file']}")
    if temporary.stat().st_size != archive["bytes"] or whole.hexdigest() != archive["sha256"]:
        raise ValueError("The reconstructed proof archive differs")
    publish_new(temporary, output)
    print(f"PASS: reconstructed archive SHA-256 {archive['sha256']}", flush=True)
    return record


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="action", required=True)
    split = commands.add_parser("split")
    split.add_argument("archive", type=Path)
    split.add_argument("output", type=Path)
    split.add_argument("--archive-sha256", required=True)
    split.add_argument("--part-bytes", type=int, default=DEFAULT_PART_BYTES)
    join = commands.add_parser("join")
    join.add_argument("manifest", type=Path)
    join.add_argument("output", type=Path)
    join.add_argument("--manifest-sha256", required=True)
    args = cli.parse_args()
    if args.action == "split":
        split_bundle(args.archive.resolve(strict=True), args.output.absolute(), args.archive_sha256, args.part_bytes)
    else:
        join_bundle(args.manifest.resolve(strict=True), args.output.absolute(), args.manifest_sha256)
