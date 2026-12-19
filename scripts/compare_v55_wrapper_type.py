"""Compare the exported theorem wrapper with bounded-memory indexed reads."""

import argparse
from contextlib import ExitStack
from functools import lru_cache
from hashlib import file_digest, sha256
import json
from pathlib import Path
import re


INDEX = re.compile(rb'"(in|il|ie)":(\d+)[,}]')
WRAPPER = "PublicationFormalization.H1053.h1053CompanionTheorem12"
ENCODER = json.JSONEncoder(ensure_ascii=False, sort_keys=True, separators=(",", ":"))


class Export:
    def __init__(self, stream, size):
        self.stream = stream
        self.size = size

    def locate(self, section, target, upper):
        low, high = 0, upper
        while low < high:
            mid = (low + high) // 2
            if mid:
                self.stream.seek(mid - 1)
                if self.stream.read(1) != b"\n":
                    self.stream.readline()
            else:
                self.stream.seek(0)
            while (offset := self.stream.tell()) < high:
                raw = self.stream.readline()
                match = next((hit for hit in INDEX.finditer(raw) if hit[1].decode() == section), None)
                if match is None:
                    continue
                record = json.loads(raw)
                if section not in record:
                    continue
                index = record.pop(section)
                if index == target:
                    return offset, record
                if index < target:
                    low = self.stream.tell()
                else:
                    high = offset
                break
            else:
                high = mid
        raise ValueError(f"Missing export index {section}={target}")

    @lru_cache(maxsize=16384)
    def node(self, section, index, upper):
        if index == 0 and section in ("in", "il"):
            return f"{section}:0"
        offset, record = self.locate(section, index, upper)
        (kind, body), = record.items()
        mapper = ReferenceMapper(self, offset)
        canonical = mapper.primitive(section, kind, body)
        return sha256(ENCODER.encode({kind: canonical}).encode("utf-8")).hexdigest()

    @lru_cache(maxsize=256)
    def name_parts(self, index, upper):
        if index == 0:
            return ()
        offset, record = self.locate("in", index, upper)
        (kind, body), = record.items()
        return (*self.name_parts(body["pre"], offset), body["str" if kind == "str" else "i"])

    def theorem(self, name):
        # Both exports target this wrapper and put its declaration near the end.
        start = max(0, self.size - 2**21)
        self.stream.seek(start)
        raw_tail = self.stream.read()
        offset = self.size
        for line in reversed(raw_tail.splitlines(keepends=True)):
            offset -= len(line)
            if not line.startswith((b'{"thm":', b'{"axiom":')):
                continue
            (kind, body), = json.loads(line).items()
            if self.name_parts(body["name"], offset) != tuple(name.split(".")):
                continue
            mapper = ReferenceMapper(self, offset)
            return kind, {"name": name, "levels": [mapper.name(v) for v in body["levelParams"]],
                          "type": mapper.expression(body["type"])}, sha256(line).hexdigest()
        raise ValueError(f"Wrapper declaration absent from the export tail: {name}")


class ReferenceMapper:
    def __init__(self, export, upper):
        self.export = export
        self.upper = upper

    def name(self, value):
        return self.export.node("in", value, self.upper)

    def level(self, value):
        return self.export.node("il", value, self.upper)

    def expression(self, value):
        return self.export.node("ie", value, self.upper)

    def primitive(self, section, kind, value):
        if section == "in" and kind in ("str", "num"):
            return dict(value, pre=self.name(value["pre"]))
        if section == "il":
            if kind == "succ":
                return self.level(value)
            if kind in ("max", "imax"):
                return list(map(self.level, value))
            if kind == "param":
                return self.name(value)
        if section == "ie":
            if kind in ("bvar", "natVal", "strVal"):
                return value
            if kind == "sort":
                return self.level(value)
            if kind == "const":
                return dict(value, name=self.name(value["name"]), us=list(map(self.level, value["us"])))
            if kind == "app":
                return dict(value, fn=self.expression(value["fn"]), arg=self.expression(value["arg"]))
            if kind in ("lam", "forallE", "letE"):
                result = dict(value, name=self.name(value["name"]), type=self.expression(value["type"]),
                              body=self.expression(value["body"]))
                if kind == "letE":
                    result["value"] = self.expression(value["value"])
                return result
            if kind == "proj":
                return dict(value, typeName=self.name(value["typeName"]), struct=self.expression(value["struct"]))
            if kind == "mdata":
                return dict(value, expr=self.expression(value["expr"]))
        raise ValueError(f"Unknown primitive: {section}/{kind}")


def check_stream(stream, expected):
    stream.seek(0)
    if file_digest(stream, "sha256").hexdigest() != expected["sha256"] or stream.tell() != expected["size_bytes"]:
        raise ValueError(f"Size or SHA-256 differs for {Path(stream.name).name}")


def compare(paths, expected):
    with ExitStack() as stack:
        streams = {kind: stack.enter_context(path.open("rb")) for kind, path in paths.items()}
        for kind, stream in streams.items():
            check_stream(stream, expected[kind])
        wrappers = {kind: Export(stream, expected[kind]["size_bytes"]).theorem(WRAPPER)
                    for kind, stream in streams.items()}
        for kind, stream in streams.items():
            check_stream(stream, expected[kind])
    challenge, solution = wrappers["challenge"], wrappers["solution"]
    if challenge[0] != "thm" or challenge[:2] != solution[:2]:
        raise ValueError("The exact theorem wrapper types or level parameters differ")
    return {"scope": "Exact exported wrapper type and level parameter structure",
            "exports": expected, "wrapper": challenge[1], "kind": challenge[0],
            "declaration_sha256": {kind: row[2] for kind, row in wrappers.items()}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("exports", type=Path)
    args = parser.parse_args()
    expected = json.loads(args.receipt.read_bytes())["exports"]
    paths = {kind: args.exports / f"{kind}.ndjson" for kind in ("challenge", "solution")}
    result = compare(paths, expected)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
