"""Verify exact integer minors for the four dense H1053 specializations."""

import argparse
from hashlib import sha256
from itertools import product
import json
from math import comb
from pathlib import Path

from check_profile_formula import hilbert_coefficients, polynomial_ring_dimension
from verify import HERE, digest, require


THEOREMS = "1.1", "6.3", "9.5", "9.6"
PRIME = 101


def matrix_layers(case):
    capacities = case["capacities"]
    socle = sum(capacities)
    basis = [[] for _ in range(socle + 1)]
    for exponents in product(*(range(capacity + 1) for capacity in capacities)):
        basis[sum(exponents)].append(exponents)
    power = case["power"]
    terms = {}
    for exponents in basis[power]:
        remaining, coefficient = power, 1
        for exponent in exponents:
            coefficient *= comb(remaining, exponent)
            remaining -= exponent
        terms[exponents] = coefficient
    monomial = tuple(case["monomial"])
    forms = [(power, terms), (sum(monomial), {monomial: 1})]
    matrices = []
    for degree, targets in enumerate(basis):
        indices = {exponents: i for i, exponents in enumerate(targets)}
        columns = [(terms, source) for order, terms in forms
                   if order <= degree for source in basis[degree - order]]
        matrix = [[0] * len(columns) for _ in targets]
        for j, (terms, source) in enumerate(columns):
            for exponents, coefficient in terms.items():
                image = tuple(a + b for a, b in zip(source, exponents, strict=True))
                if image in indices:
                    matrix[indices[image]][j] = coefficient
        matrices.append([len(targets), len(columns), matrix])
    return [order for order, _ in forms], matrices


def choose_minor(matrix, width):
    residues = [[entry % PRIME for entry in row] for row in matrix]
    row_indices = list(range(len(matrix)))
    pivot_columns = []
    for column in range(width):
        rank = len(pivot_columns)
        pivot = next((i for i in range(rank, len(matrix)) if residues[i][column]), None)
        if pivot is None:
            continue
        residues[rank], residues[pivot] = residues[pivot], residues[rank]
        row_indices[rank], row_indices[pivot] = row_indices[pivot], row_indices[rank]
        lead = residues[rank]
        inv = pow(lead[column], -1, PRIME)
        for i in range(rank + 1, len(matrix)):
            ratio = residues[i][column] * inv % PRIME
            residues[i] = [(a - ratio * b) % PRIME for a, b in zip(residues[i], lead, strict=True)]
        pivot_columns.append(column)
    return row_indices[:len(pivot_columns)], pivot_columns


def determinant(matrix):
    """Use fraction-free elimination on the selected integer minor."""
    if not matrix:
        return 1
    values = [row.copy() for row in matrix]
    sign, divisor = 1, 1
    for column in range(len(values) - 1):
        pivot = next((i for i in range(column, len(values)) if values[i][column]), None)
        if pivot is None:
            return 0
        if column != pivot:
            values[column], values[pivot] = values[pivot], values[column]
            sign = -sign
        lead = values[column][column]
        for i in range(column + 1, len(values)):
            for j in range(column + 1, len(values)):
                entry, remainder = divmod(lead * values[i][j] - values[i][column] * values[column][j], divisor)
                require(remainder == 0, "Inexact division in the integer determinant")
                values[i][j] = entry
            values[i][column] = 0
        divisor = lead
    return sign * values[-1][-1]


def early_hypotheses(label, capacities, offsets, h):
    socle, n, bound = sum(capacities), len(capacities), max(offsets)
    require(socle > 2 * bound and h == h[::-1] and h[-1] == 1, "The socle or Hilbert hypotheses failed")
    if label == "1.1":
        require(all(cap == 1 for cap in capacities), "The quadratic base differs")
    elif label == "6.3":
        require(bound == 4 and all(cap >= 1 for cap in capacities), "The width-four base differs")
    elif label == "9.5":
        delta = min(capacities) + 1
        require(n >= 3 and delta >= 3 and 1 <= bound - delta <= delta - 2,
                "The one-relation bounds failed")
        require(sum(cap + 1 <= bound for cap in capacities) == 1,
                "More than one generator contributes to the early window")
        return {"relation_degree": delta, "early_window": bound}
    elif label == "9.6":
        rho = polynomial_ring_dimension(n, bound) - h[bound]
        center = bound // 2
        upper = [{"u": u, "source": sum(h[offset - u] for offset in offsets if u <= offset),
                  "target_minus_early_relations": h[u] - rho} for u in range(center + 1, bound + 1)]
        center_bound = polynomial_ring_dimension(n, bound - center) - rho
        require(all(row["source"] <= row["target_minus_early_relations"] for row in upper)
                and center_bound >= h[center], "The two early-relation inequalities failed")
        return {"early_ideal_dimension": rho, "upper_bounds": upper,
                "central_bound": center_bound, "central_target": h[center]}
    return {"early_window": bound}


def check(label, case, expected):
    degrees, matrices = matrix_layers(case)
    capacities = case["capacities"]
    h = hilbert_coefficients(capacities)
    socle = sum(capacities)
    offsets = [socle - degree for degree in degrees]
    hypothesis_data = early_hypotheses(label, capacities, offsets, h)
    require(digest(matrices) == expected["matrix_sha256"], f"{label}: different integer matrices")
    first_zero = None
    ranks, quotients, minors = [], [], []
    for degree, (height, width, matrix) in enumerate(matrices):
        require(height == h[degree] and width == sum(h[degree - d] for d in degrees if d <= degree),
                f"{label}: unexpected matrix dimensions in degree {degree}")
        old_rows, columns = choose_minor(matrix, width)
        rank = len(columns)
        require(rank == min(height, width), f"{label}: nonmaximal rank in degree {degree}")
        if rank:
            det = determinant([[matrix[i][j] for j in columns] for i in old_rows])
            require(det % PRIME != 0, f"{label}: the selected minor vanished modulo 101")
            minors.append({"degree": degree, "shape": [height, width], "rows": old_rows, "columns": columns,
                           "integer_determinant": str(det), "determinant_mod_101": det % PRIME})
        coefficient = height - width
        if coefficient <= 0 and first_zero is None:
            first_zero = degree
        quotient = height - rank
        require(quotient == (coefficient if first_zero is None else 0),
                f"{label}: specialization does not match positive truncation in degree {degree}")
        ranks.append(rank)
        quotients.append(quotient)
    require(ranks == expected["ranks"] and quotients == expected["quotient_dimensions"],
            f"{label}: different pinned ranks or quotient dimensions")
    return {"base_degrees": [cap + 1 for cap in capacities], "late_degrees": degrees, "offsets": offsets,
            "socle_degree": socle, "hypotheses": hypothesis_data, "ranks": ranks, "quotient_dimensions": quotients,
            "first_nonpositive_formula_degree": first_zero, "matrix_sha256": expected["matrix_sha256"],
            "minors": minors}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expected", type=Path, help="Compare against the pinned application receipt")
    args = parser.parse_args()
    fixture = (HERE / "cases.json").read_bytes()
    expected = json.loads((HERE / "expected.json").read_bytes())
    require(sha256(fixture).hexdigest() == expected["inputs_sha256"], "Different witness fixture")
    cases = json.loads(fixture)
    output = {"prime": PRIME, "theorems": {label: check(label, cases[label], expected["results"][label])
                                           for label in THEOREMS}}
    if args.expected:
        receipt = json.loads(args.expected.read_bytes())
        require(output == receipt["result"], "Different dense integer minor certificates")
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
