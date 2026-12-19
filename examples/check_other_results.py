"""Replay concrete specializations and boundary tests for the twenty other results."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import comb
from pathlib import Path

from worked_ranks import (
    conditional_ranks, linear_block_margins, monomial_basis, power_of_linear_sum,
    prime_window, rank_mod_101, specialization_ranks,
)


def match(actual, expected, message):
    if actual != expected:
        raise ValueError(f"{message}: got {actual}, expected {expected}")
    return actual


def mul(left, right):
    return tuple(a + b for a, b in zip(left, right, strict=True))


def coordinates(targets, images):
    return [[int(target in image) for image in images] for target in targets]


def rank(matrix):
    return rank_mod_101([list(row) for row in matrix]) if matrix else 0


def two_cubics():
    basis = monomial_basis((1, 1, 2))
    f, g = (1, 0, 2), (0, 1, 2)
    ranks, quotients = specialization_ranks(basis, [(3, {f: 1}), (3, {g: 1})])
    # Two equal generators give the same ideal as one copy.
    repeated = specialization_ranks(basis, [(3, {f: 1})])
    expected = [1, 3, 4, 1, 0]
    match(quotients, expected, "Two cubics")
    match(repeated[1], [1, 3, 4, 2, 0], "Coincident cubics")
    match([len(layer)-value for layer, value in zip(basis, ranks, strict=True)], expected,
          "Rank-to-dimension conversion")
    degree_three_rows = [term for term in (f, g) if term in basis[3]]
    degree_three_minor = match(coordinates(degree_three_rows, [[f], [g]]),
                               [[1, 0], [0, 1]], "Degree-three image minor")
    target = basis[4][0]
    degree_four_source = (0, 1, 0)
    if degree_four_source not in basis[1]:
        raise ValueError("The chosen degree-four multiplier is outside the degree-one basis")
    degree_four_minor = match(coordinates([target], [[mul(f, degree_four_source)]]),
                              [[1]], "Degree-four image minor")
    (a, b), (c, d) = degree_three_minor
    open_product = match((a * d - b * c) * degree_four_minor[0][0], 1,
                         "Common nonzero rank-minor product")
    dual = [tuple(a-b for a, b in zip(target, x, strict=True)) for x in basis[3]]
    pairing = [[int(mul(x, y) == target) for y in dual] for x in basis[3]]
    match(pairing, [[int(i == j) for j in range(3)] for i in range(3)], "Complement pairing")
    return {
        "Example 1.3": {"distinct": quotients, "coincident": repeated[1]},
        "Lemma 3.1": {
            "ranks": ranks, "truncation": expected, "empty": [len(layer) for layer in basis],
            "degree_three_rows": degree_three_rows, "degree_three_minor": degree_three_minor,
            "degree_four_source": degree_four_source, "degree_four_row": target,
            "degree_four_minor": degree_four_minor, "common_open_product": open_product,
        },
        "Lemma 3.2": {"pairing": pairing},
    }


def padding():
    basis = monomial_basis((1,) * 5)
    terms = [(1, 1, 0, 0, 0), (0, 0, 1, 1, 0)]
    columns = [[mul(t, b) for t in terms] for b in basis[1]]
    original = match(rank(coordinates(basis[3], columns)), 5, "Unpadded column rank")
    for monomial in basis[3]:
        proposed = columns + [[monomial]]
        if rank(coordinates(basis[3], proposed)) > len(columns):
            columns = proposed
    match(len(columns), 10, "Square completion")
    match(rank(coordinates(basis[3], columns)), 10, "Padded rank")
    return {"original_rank": original, "padded_rank": 10, "additional_columns": columns[5:]}


def centered_averaging():
    function = (1, -1, 0, 0, 0, 0)
    pair_values = [Fraction(function[i] + function[j], 2) for i, j in combinations(range(6), 2)]
    norm0 = Fraction(sum(x*x for x in function), 6)
    norm1 = sum(x*x for x in pair_values) / len(pair_values)
    return {"squared_norm_ratio": str(match(norm1 / norm0, Fraction(2, 5), "Centered norm"))}


def lefschetz():
    basis = monomial_basis((1, 2, 2))
    polynomial = power_of_linear_sum(basis, 3)
    matrix = [[polynomial.get(tuple(a-b for a, b in zip(target, source, strict=True)), 0)
               for source in basis[1]] for target in basis[4]]
    return {"u": 1, "t": 4, "rank_mod_101": match(rank(matrix), 3, "Integral Lefschetz minor")}


def shortening():
    basis = monomial_basis((2, 2))
    x = (1, 0)

    def survivors(layer):
        return [term for term in layer if term[1] < 2]

    quotient_rank = rank(coordinates(survivors(basis[3]), [[mul(t, x)] for t in survivors(basis[2])]))
    kernel = len(survivors(basis[2])) - quotient_rank
    original = rank(coordinates(basis[3], [[mul(t, (2, 0))] for t in basis[1]]))
    short_basis = monomial_basis((1, 2))
    shortened = rank(coordinates(short_basis[3], [[mul(t, (2, 0))] for t in short_basis[1]]))
    match((kernel, original, shortened), (1, 1, 0), "Kernel bound and rank normalization")
    return {"Lemma 6.4": {"kernel": kernel, "lower_bound": str(Fraction(2, 3))},
            "Lemma 6.5": {"rank_fractions": [str(Fraction(original, 2)), str(Fraction(shortened, 2))]}}


def tail_rank():
    basis = monomial_basis((1,) * 12)
    power = power_of_linear_sum(basis, 9)
    matrix = [[power.get(tuple(a-b for a, b in zip(target, source, strict=True)), 0)
               for source in basis[1]] for target in basis[10]]
    margin = 1 - Fraction(2, 11) - Fraction(2, 12) - Fraction(2, 11)
    return {"margin": str(margin), "rank_mod_101": match(rank(matrix), 12, "Coordinate-tail rank")}


def shadow():
    basis = monomial_basis((2,) * 6)
    generator = (2, 0, 0, 0, 0, 0)
    targets = set(basis[9])
    images = {mul(generator, term) for term in basis[7]} & targets
    t = Fraction(len(images), len(targets))
    v = Fraction(1, len(basis[2]))
    contraction = Fraction(2 * 3, (6 - 2) * (6 - 3))
    bound = contraction * t / (1 - t + contraction * t)
    match(v <= bound and t < 1, True, "Cubic shadow bound")
    return {"shadow": len(images), "target": len(targets), "v": str(v), "upper_bound": str(bound)}


def transport():
    n = 14
    indices = set(range(n))
    first, second, third = Counter(), Counter(), Counter()
    for pair in combinations(range(n), 2):
        for i in indices.difference(pair):
            first[pair] += 1
            second[i] += 1
            third[tuple(sorted(indices.difference(pair, (i,))))] += 1
    h, m, size = comb(n, 2), n, sum(first.values())
    match((set(first.values()), set(second.values()), set(third.values())), ({12}, {78}, {3}),
          "Exact transport marginals")
    contraction = Fraction(2, (n - 2) * (n - 1))
    nu = Fraction(max(third.values()), size)
    lhs = (2 * nu * m + 2 * nu * h / (1 - Fraction(m, h))) / (1 - contraction)
    match(h > m and 0 <= lhs <= 1, True, "Transport admissibility")
    return {"first_dimension": h, "second_dimension": m, "third_count": len(third),
            "admissibility_lhs": str(lhs), "monomial_rank": n - 2}


def cokernel():
    basis = monomial_basis((2, 1))
    x, y, f = (1, 0), (0, 1), (2, 0)
    matrix = coordinates(basis[3], [[mul(b, f)] for b in (x, y)])
    match(matrix, [[0, 1]], "Full image with one kernel generator")
    tau = rank(coordinates(basis[3], [[mul(x, f)], [mul(x, mul(x, y))]]))
    match(tau, 1, "Coefficient variation rank")
    product = mul(x, x)
    if product not in basis[2]:
        raise ValueError("The equality boundary must have a nonzero kernel product")
    ideal_dimensions = [len({mul(x, b) for b in basis[d - 1]}.intersection(basis[d]))
                        if d else 0 for d in range(4)]
    match(ideal_dimensions, [0, 1, 2, 1], "Principal kernel-product ideal")
    bounds = [tau * len(layer) for layer in basis]
    match(all(actual <= bound for actual, bound in zip(ideal_dimensions, bounds, strict=True)),
          True, "Kernel-product component bound")
    return {
        "Lemma 8.1": {"matrix": matrix, "kernel_dimension": 1, "variation_rank": tau},
        "Proposition 8.2": {"variation_rank": tau, "annihilator_dimension_in_degree_zero": 0},
        "Corollary 8.3": {"minimum_rank": 1, "t_times_v_minus_t": tau, "nonzero_product": product},
        "Corollary 8.4": {"dimensions": ideal_dimensions, "bounds": bounds},
    }


def free_window():
    basis = monomial_basis((2, 2, 2))
    ranks, quotient = specialization_ranks(basis, [(4, power_of_linear_sum(basis, 4))])
    match(ranks, [0, 0, 0, 0, 1, 3, 1], "Cubic-basis free window")
    return {"multiplication_ranks_mod_101": ranks, "quotient_dims": quotient}


def cases():
    margins = linear_block_margins()
    width, variables = 5, 19
    lhs = width**2 + 3 * width
    exact_bound = 2 * variables + 1
    weakened_bound = 2 * variables + 3
    exact, weakened = match((lhs < exact_bound, lhs < weakened_bound), (False, True),
                            "Strict variable-bound control")
    return {
        **two_cubics(), "Proposition 4.1": padding(), "Lemma 5.1": centered_averaging(),
        "Lemma 6.1": lefschetz(), "Proposition 6.2": {"bounded_profiles": margins},
        **shortening(), "Proposition 6.6": tail_rank(),
        "Corollary 6.7": {"B": width, "n": variables, "lhs": lhs, "exact_bound": exact_bound,
                         "weakened_bound": weakened_bound, "admitted": exact, "weakened_admits": weakened},
        "Proposition 7.1": shadow(), "Proposition 7.2": transport(), **cokernel(),
        "Lemma 9.1": {"prime_base_witness": prime_window()}, "Corollary 9.3": free_window(),
        "Corollary 9.12": {"conditional_first_group": conditional_ranks()},
    }


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--expected", type=Path, help="Compare against a recorded replay receipt")
    args = cli.parse_args()
    results = cases()
    match(len(results), 20, "Number of numbered non-theorem cases")
    payload = json.dumps(results, ensure_ascii=True, indent=2)
    if args.expected:
        expected = json.loads(args.expected.read_bytes())["results"]
        match(json.loads(payload), expected, "Pinned result calculations")
    print(payload)
