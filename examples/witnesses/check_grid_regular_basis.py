"""Verify the bounded grid basis and exact rational rank minors for Theorem 9.10."""

import argparse
import json
from itertools import product
from math import comb, prod
from pathlib import Path

from check_dense_rank_minors import determinant
from verify import HERE, digest, require, unpack


def coordinate_equation(size):
    coefficients = [1]
    for node in range(size):
        expanded = [0] * (len(coefficients) + 1)
        for exponent, coefficient in enumerate(coefficients):
            expanded[exponent] -= node * coefficient
            expanded[exponent + 1] += coefficient
        coefficients = expanded
    require(coefficients[-1] == 1 and len(coefficients) == size + 1, "The coordinate equation is not monic")
    require(all(sum(c * node**i for i, c in enumerate(coefficients)) == 0 for node in range(size)),
            "A grid node fails its coordinate equation")
    return coefficients


def filtered_dimension(degree, groups):
    variables = sum(groups.values())
    result = 0
    for counts in product(*(range(multiplicity + 1) for multiplicity in groups.values())):
        shift = sum(size * count for size, count in zip(groups, counts, strict=True))
        if shift <= degree:
            multiplicity = prod(comb(n, k) for n, k in zip(groups.values(), counts, strict=True))
            result += (-1)**sum(counts) * multiplicity * comb(degree - shift + variables, variables)
    return result


def multiply_pairing(target, source):
    return [[sum(a * b for a, b in zip(left, right, strict=True)) for right in zip(*source, strict=True)]
            for left in zip(*target, strict=True)]


def certificate(case, recorded_pairing):
    sizes = unpack(case["node_counts"])
    require(sizes == [4] * 3 + [7] * 12 and case["socle"] == 88 and case["dual_degree"] == 6,
            "The grid or the evaluated degree differs")
    groups = {size: sizes.count(size) for size in sorted(set(sizes))}
    axes = {}
    for size, count in groups.items():
        vandermonde = [[node**i for i in range(size)] for node in range(size)]
        minor = determinant(vandermonde)
        require(minor > 0, "A coordinate evaluation matrix is singular")
        axes[str(size)] = {"coordinates": count, "homogeneous_equation_coefficients": coordinate_equation(size),
                           "vandermonde_determinant": minor}

    top = sum(size - 1 for size in sizes)
    cardinality = prod(sizes)
    profile = [filtered_dimension(d, groups) for d in range(7)]
    require(filtered_dimension(top - 1, groups) == cardinality - 1
            and filtered_dimension(top, groups) == cardinality == filtered_dimension(88, groups)
            and profile == [1, *case["hilbert"]], "The bounded monomial basis has the wrong dimensions")

    variables = len(sizes)
    earlier = [(0,) * variables, *(tuple(int(i == j) for j in range(variables)) for i in range(variables))]
    extra = (2,) + (0,) * (variables - 1)
    target = [[1, *point, point[0] * (point[0] - 1)] for point in [*earlier, extra]]
    first_support = [[1, *point] for point in earlier]
    source = [[*row, 0] for row in first_support] + [[0] * (variables + 1) + [1]]
    first = multiply_pairing(first_support, first_support)
    joint = multiply_pairing(target, source)
    minors = determinant(first), determinant(joint)
    require(minors == (1, 2), "The exact rational rank minors differ")
    require(digest(joint) == recorded_pairing["joint_pairing_sha256"], "The joint pairing digest differs")
    restricted_first = [row[:-1] for row in joint]
    require(digest(restricted_first) == recorded_pairing["first_pairing_sha256"],
            "The first pairing digest differs")
    quotient = profile[6] - len(joint)
    require(quotient == case["quotient"] == recorded_pairing["quotient_dimension"],
            "The exact minors give a different degree-82 quotient dimension")
    return {"axes": axes, "grid_points": cardinality, "constant_apolar_weight": 1,
            "evaluation_surjective_from_degree": top, "hilbert_profile_through_six": profile,
            "socle_degree": 88, "dual_degree": 6, "multiplication_degree": 82,
            "form_degrees": [81, 82], "complementary_degrees_for_eval_through_seven": [81, 88],
            "first_minor_determinant": minors[0], "joint_minor_determinant": minors[1],
            "first_rank": len(first), "joint_rank": len(joint), "quotient_dimension": quotient}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--expected", type=Path, help="Compare against the pinned grid basis receipt")
    args = cli.parse_args()
    cases = json.loads((HERE / "cases.json").read_bytes())
    receipt = HERE.parent.parent / "docs/verification/theorem-9-10-pairing-v1.json"
    result = certificate(cases["9.10"], json.loads(receipt.read_bytes())["result"])
    if args.expected:
        require(result == json.loads(args.expected.read_bytes())["result"], "The pinned grid basis result differs")
    print(json.dumps(result, indent=2))
