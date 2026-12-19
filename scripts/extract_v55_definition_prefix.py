"""Reproduce the exact comparison prefix from the assembled Solution export."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from shutil import copyfileobj
from tempfile import TemporaryFile


BLOCK_SIZE = 8 * 1024 * 1024


def pin(record):
    size, digest = record["size_bytes"], record["sha256"]
    if (type(size) is not int or size <= 0 or not isinstance(digest, str)
            or not re.fullmatch(r"[a-f0-9]{64}", digest)):
        raise ValueError("Invalid size or SHA-256 in the prefix receipt")
    return size, digest


def extract(solution, receipt, output):
    expected_size, expected_digest = pin(receipt["exports"]["solution"])
    prefix_size, prefix_digest = pin(receipt["prefix"])
    if prefix_size >= expected_size:
        raise ValueError("The comparison input must be a strict prefix of the Solution")
    with solution.open("rb") as source, TemporaryFile(dir=output.parent) as prefix:
        whole_hash, prefix_hash = sha256(), sha256()
        total = 0
        while block := source.read(BLOCK_SIZE):
            whole_hash.update(block)
            if total < prefix_size:
                part = block[:prefix_size - total]
                prefix.write(part)
                prefix_hash.update(part)
            total += len(block)
            if total > expected_size:
                raise ValueError("The Solution exceeds its pinned size")
        if total != expected_size or whole_hash.hexdigest() != expected_digest:
            raise ValueError("The complete Solution does not match the pinned size and SHA-256")
        if prefix_hash.hexdigest() != prefix_digest:
            raise ValueError("The extracted prefix does not match its pinned SHA-256")
        prefix.seek(0)
        target = output.open("xb")
        try:
            with target:
                copyfileobj(prefix, target, BLOCK_SIZE)
        except BaseException:
            output.unlink()
            raise
    print(f"PASS: exact {prefix_size} byte prefix, SHA-256 {prefix_digest}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solution", type=Path)
    parser.add_argument("prefix_receipt", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    extract(args.solution, json.loads(args.prefix_receipt.read_bytes()), args.output)


if __name__ == "__main__":
    main()
