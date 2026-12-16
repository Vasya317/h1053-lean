"""Materialize/check an exact GF(2) elimination transcript for saved witnesses.

No seed is searched. Output is additive, one JSON per original case. Each
transcript is externally checkable from its frozen input and this program.
"""
import argparse
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json
import numpy as np

ROOT = Path(__file__).resolve().parent / "frozen_inputs"
HERE = Path(__file__).resolve().parent
MASK = (1 << 64) - 1


def mix(x):
    x = (x + 0x9E3779B97F4A7C15) & MASK
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & MASK
    return (x ^ (x >> 31)) & MASK


def bit_vector(values, seed):
    with np.errstate(over="ignore"):
        x = (values ^ np.uint64(seed)) + np.uint64(0x9E3779B97F4A7C15)
        x = (x ^ (x >> np.uint64(30))) * np.uint64(0xBF58476D1CE4E5B9)
        x = (x ^ (x >> np.uint64(27))) * np.uint64(0x94D049BB133111EB)
        return ((x ^ (x >> np.uint64(31))) & np.uint64(1)).astype(np.uint8)


@lru_cache(None)
def basis(caps, degree):
    ans, vec = [], [0] * len(caps)
    def visit(i, left):
        if i == len(caps):
            if left == 0:
                ans.append(tuple(vec))
            return
        for value in range(min(caps[i], left) + 1):
            vec[i] = value
            visit(i + 1, left - value)
    visit(0, degree)
    return tuple(ans)


def packed(v):
    code = sum(x << (2 * i) for i, x in enumerate(v))
    support = sum((x > 0) << i for i, x in enumerate(v))
    doubles = sum((x == 2) << i for i, x in enumerate(v))
    return code, support, doubles


def get_cases(group):
    if group == "b7":
        name, u = "457_B7_MOD2_WITNESSES.json", 4
        raw = (ROOT / name).read_bytes()
        doc = json.loads(raw)
        assert doc["source_sha256"] == sha256((ROOT / "456_B7_EXHAUSTIVE_RESIDUAL.json").read_bytes()).hexdigest()
        rows = doc["rows"]
        assert len(rows) == 43
        return u, name, sha256(raw).hexdigest(), rows
    pairs = {"b8": ("688_B8_WITNESS_PLAN.json", "689_B8_MOD2_WITNESSES.jsonl", 5, 27),
             "b9u6": ("713_B9_U6_WITNESS_PLAN.json", "714_B9_U6_MOD2_WITNESSES.jsonl", 6, 22),
             "b9u5": ("729_B9_U5_WITNESS_PLAN.json", "730_B9_U5_MOD2_WITNESSES.jsonl", 5, 182)}
    plan_name, name, u, count = pairs[group]
    raw, plan = (ROOT / name).read_bytes(), (ROOT / plan_name).read_bytes()
    records = [json.loads(line) for line in raw.splitlines()]
    cases = json.loads(plan)["rows"]
    assert records[0]["source_sha256"] == sha256(plan).hexdigest()
    assert records[0]["count"] == count == len(cases) == len(records) - 1
    for index, (case, row) in enumerate(zip(cases, records[1:]), 1):
        assert row["index"] == index and all(row[k] == case[k] for k in ("p", "s", "H", "D", "counts"))
    return u, name, sha256(raw).hexdigest(), records[1:]


def matrix_rows(case, u):
    p, s = case["p"], case["s"]
    caps = (2,) * p + (1,) * s
    assert 2 * len(caps) <= 64
    N = sum(caps)
    # Descending target order is the complement of ascending deficit order.
    deficits = basis(caps, u)
    targets = [tuple(c - x for c, x in zip(caps, d)) for d in deficits]
    assert len(targets) == case["H"] and all(sum(t) == N - u for t in targets)
    gamma = np.array([packed(x)[0] for x in deficits], dtype=np.uint64)
    target_info = [packed(x) for x in targets]
    supports = np.array([v[1] for v in target_info], dtype=np.uint64)
    doubles = np.array([v[2] for v in target_info], dtype=np.uint64)
    counts, seed = case["counts"], case["witness"]["seed"]
    sources = [basis(caps, a) for a in range(len(counts))]
    D = sum(counts[a] * len(sources[a]) for a in range(len(counts)))
    assert D == case["D"] and all(N-u-a >= 0 for a in range(len(counts)) if counts[a])
    matrix = np.empty((len(targets), D), dtype=np.uint8)
    offset = 0
    for a, source in enumerate(sources):
        keys = [mix(seed ^ (a << 48) ^ j) for j in range(counts[a])]
        for i, q in enumerate(source):
            code, support, double = packed(q)
            valid = ((supports & np.uint64(support)) == np.uint64(support))
            valid &= ((doubles & np.uint64(double)) == np.uint64(double))
            values = gamma + np.uint64(code)
            for j, key in enumerate(keys):
                matrix[:, offset + j * len(source) + i] = bit_vector(values, key) * valid
        offset += counts[a] * len(source)
    assert offset == D
    data = np.packbits(matrix, axis=1, bitorder="little")
    raw = data.tobytes()
    digest = sha256(raw).hexdigest()
    assert digest == case["witness"]["matrix_sha256"]
    return [int.from_bytes(row.tobytes(), "little") for row in data], digest


def eliminate(rows, expected=None):
    pivots, decisions = {}, []
    for idx, source in enumerate(rows):
        value = source
        while value:
            low = value & -value
            if low not in pivots:
                pivots[low] = value
                break
            value ^= pivots[low]
        col = low.bit_length() - 1 if value else -1
        decisions.append(col)
        if expected is not None:
            assert col == expected[idx]
    return decisions, len(pivots)


def execute(group, index, verify):
    u, source, source_hash, cases = get_cases(group)
    assert 1 <= index <= len(cases)
    case = cases[index - 1]
    assert case["status"] == "PASS"
    dest = HERE / "rank_certificates" / f"{group}_{index:03}.json"
    rows, digest = matrix_rows(case, u)
    recorded = json.loads(dest.read_bytes()) if verify else None
    decisions, rank = eliminate(rows, recorded["row_pivots"] if recorded else None)
    assert rank == case["witness"]["rank"] == min(case["H"], case["D"])
    result = {"kind": "GF2_LOWPIVOT_TRANSCRIPT_V1", "group": group, "index": index,
              "source": source, "source_sha256": source_hash, "u": u,
              "p": case["p"], "s": case["s"], "counts": case["counts"],
              "H": case["H"], "D": case["D"], "seed": case["witness"]["seed"],
              "matrix_sha256": digest, "rank": rank, "row_pivots": decisions}
    if verify:
        assert result == recorded
    else:
        dest.parent.mkdir(exist_ok=True)
        with dest.open("x", encoding="utf-8", newline="\n") as out:
            json.dump(result, out, separators=(",", ":"), ensure_ascii=False)
            out.write("\n")
    print(group, index, "VERIFIED" if verify else "SAVED", "rank", rank,
          "size", (case["H"], case["D"]), "path", dest, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("group", choices=("b7", "b8", "b9u6", "b9u5"))
    parser.add_argument("index", type=int)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    execute(args.group, args.index, args.verify)
