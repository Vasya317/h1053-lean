"""Reconstruct the two degree-82 multiplication pairings for Theorem 9.10."""

import argparse
from fractions import Fraction
import json
from pathlib import Path

from verify import HERE, digest, grid, lagrange, rank_mod_101, require, unpack


def product_evaluation(point, factors):
    value = Fraction(1)
    for coordinate, factor in zip(point, factors, strict=True):
        value *= sum(Fraction(a, b) * coordinate**i for i, (a, b) in enumerate(factor))
    return value


def pairings(case):
    original = grid(case)
    axes = [range(n) for n in unpack(case["node_counts"])]
    n = len(axes)
    support = [
        (0,) * n,
        *(tuple(int(i == j) for i in range(n)) for j in range(n)),
        (2,) + (0,) * (n - 1),
    ]
    indicators = [[lagrange(coordinate, axis) for coordinate, axis in zip(p, axes, strict=True)]
                  for p in support]
    samples = [[product_evaluation(p, factors) for factors in indicators] for p in support]
    require(samples == [[int(i == j) for j in range(n + 2)] for i in range(n + 2)],
            "The exact tensor product indicators do not separate the chosen points")
    values_81 = [int(sum(row[:-1])) for row in samples]
    # Homogenize the last degree-81 indicator and multiply it by the
    # homogenizing variable. That coordinate is 1 on the entire grid.
    values_82 = [int(row[-1]) for row in samples]
    require(case["dual_degree"] == 6 and case["socle"] == 88, "Wrong pairing degrees")
    # Columns are homogeneous versions of 1, the affine coordinates
    # and x_1(x_1 - 1), all at degree six.
    targets = [[1, *p, p[0] * (p[0] - 1)] for p in support]
    multipliers = [[1, *p] for p in support]
    weights = [1] * len(support)
    first = [
        [sum(weight * form * target[i] * linear[j]
             for weight, form, target, linear in zip(weights, values_81, targets, multipliers, strict=True))
         for j in range(n + 1)]
        for i in range(n + 2)
    ]
    second = [sum(weight * form * target[i]
                  for weight, form, target in zip(weights, values_82, targets, strict=True))
              for i in range(n + 2)]
    joint = [row + [value] for row, value in zip(first, second, strict=True)]
    first_rank = rank_mod_101([row.copy() for row in first])
    total_rank = rank_mod_101([row.copy() for row in joint])
    require((first_rank, total_rank) == (n + 1, n + 2), "The multiplication pairings lost rank")
    require(first_rank == original["first_rank"] and total_rank == original["rank"],
            "The constructed pairings disagree with the evaluation witness")
    return {"first_rank": first_rank, "joint_rank": total_rank,
            "degree_six_target_dimension": case["hilbert"][-1],
            "quotient_dimension": original["quotient_dimension"],
            "first_pairing_sha256": digest(first), "joint_pairing_sha256": digest(joint)}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--expected", type=Path, help="Compare against the pinned pairing receipt")
    args = cli.parse_args()
    inputs = json.loads((HERE / "cases.json").read_bytes())
    result = pairings(inputs["9.10"])
    if args.expected:
        require(result == json.loads(args.expected.read_bytes())["result"], "Pinned pairing result differs")
    print(json.dumps(result, indent=2))
