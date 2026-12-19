"""Replay concrete arithmetic witnesses for the twelve H1053 theorems."""

import argparse
from collections import Counter, defaultdict, deque
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from math import comb
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from worked_ranks import (
    base_coefficients, early_relation_dimensions, monomial_basis,
    power_of_linear_sum, rank_mod_101,
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(value):
    return sha256(json.dumps(value, separators=(",", ":"), ensure_ascii=True).encode()).hexdigest()


def dense(case):
    basis = monomial_basis(case["capacities"])
    monomial = tuple(case["monomial"])
    first_degree = case["power"]
    forms = [(first_degree, power_of_linear_sum(basis, first_degree)),
             (sum(monomial), {monomial: 1})]
    matrices, ranks, quotients = [], [], []
    for degree, targets in enumerate(basis):
        columns = [(polynomial, exponent) for form_degree, polynomial in forms
                   if form_degree <= degree for exponent in basis[degree - form_degree]]
        matrix = [[polynomial.get(tuple(t - s for t, s in zip(target, source, strict=True)), 0)
                   for polynomial, source in columns] for target in targets]
        matrices.append([len(targets), len(columns), matrix])
        rank = rank_mod_101([row.copy() for row in matrix])
        require(rank == min(len(targets), len(columns)), f"Nonmaximal rank in degree {degree}")
        ranks.append(rank)
        quotients.append(len(targets) - rank)
    require(not any(ranks[:first_degree]), "Nonzero rank before the first late degree")
    require(ranks[first_degree:] == case["rank_tail"], "Unexpected ranks")
    require(quotients[first_degree:] == case["quotient_tail"], "Unexpected quotient dimensions")
    if case["capacities"] == [2, 5, 5, 5, 5]:
        upper, central = early_relation_dimensions()
        require(all(source <= target for _, source, target in upper)
                and central[0] >= central[1], "Early-relation inequalities failed")
    return {"ranks": ranks, "quotient_dimensions": quotients, "matrix_sha256": digest(matrices)}


def prime_window(case):
    basis = monomial_basis(case["capacities"])
    form = case["form"]
    require([len(layer) for layer in basis] == case["hilbert"], "Unexpected Hilbert profile")
    matrices, ranks = [], []
    for degree, targets in enumerate(basis):
        images = []
        for source in basis[degree - sum(form)] if degree >= sum(form) else []:
            i, j, k = (a + b for a, b in zip(source, form, strict=True))
            carry, remainder = divmod(k, 2)
            images.append((i + carry, j + carry, remainder))
        matrix = [[int(target == image) for image in images] for target in targets]
        matrices.append([len(targets), len(images), matrix])
        ranks.append(rank_mod_101([row.copy() for row in matrix]))
    require(ranks == case["ranks"], "Unexpected normal-monomial multiplication ranks")
    quotients = [len(layer) - rank for layer, rank in zip(basis, ranks, strict=True)]
    return {"ranks": ranks, "quotient_dimensions": quotients, "matrix_sha256": digest(matrices)}


def unpack(pairs):
    return [value for value, count in pairs for _ in range(count)]


def sparse(case):
    capacities = unpack(case["capacities"])
    n = len(capacities)
    hilbert = base_coefficients(capacities)
    delta = min(capacities) + 1
    offset = case["offset"]
    u = case["dual_degree"]
    first_count, second_count = case["groups"]
    dimensions = [comb(n + d - 1, d) - hilbert[d]
                  for d in range(delta, delta + len(case["early_ideal"]))]
    require(dimensions == case["early_ideal"], "Unexpected early ideal profile")
    require(len(hilbert) - 1 == case["socle"] > 2 * offset, "Socle degree hypothesis failed")
    require(hilbert[u] == case["target"], "Unexpected dimension in the dual degree")

    rows, columns = defaultdict(set), defaultdict(set)
    forms = bytearray()
    for group in range(first_count + second_count):
        degree = offset - int(group >= first_count) - u
        for source in combinations_with_replacement(range(n), degree):
            if (group, source) in columns:
                continue
            ordered = sorted(range(n), key=lambda i: sha256(bytes([case["seed"], u, group, *source, i])).digest())
            complement = sorted([*source, *ordered[:u]])
            require(all(power <= capacities[i] for i, power in Counter(complement).items()),
                    "A complementary monomial exceeds a coordinate capacity")
            forms.extend([group, *complement])
            for multiplier in set(combinations(complement, degree)):
                target = complement.copy()
                for i in multiplier:
                    target.remove(i)
                row, column = tuple(target), (group, multiplier)
                require(column not in rows[row], "Repeated matrix entry")
                rows[row].add(column)
                columns[column].add(row)

    form_hash = sha256(forms).hexdigest()
    require(form_hash == case["forms_sha256"], "Unexpected specialization SHA-256")
    first = first_count * hilbert[offset - u]
    width = first + second_count * hilbert[offset - 1 - u]
    require(len(columns) == width == case["rank"], "The witness did not cover all multiplier columns")
    matrix_hash = digest([(row, sorted(columns_at_row)) for row, columns_at_row in sorted(rows.items())])
    pivots = []
    queue = deque(row for row in sorted(rows) if len(rows[row]) == 1)
    while queue:
        row = queue.popleft()
        if not rows[row]:
            continue
        column, = rows[row]
        pivots.append((row, column))
        for affected in sorted(columns.pop(column)):
            rows[affected].remove(column)
            if len(rows[affected]) == 1:
                queue.append(affected)
    require(not columns and len(pivots) == width, "The selected minor is not triangular")
    if "first_rank" in case:
        require(first == case["first_rank"], "Unexpected first-group rank")
    return {"degree": case["socle"] - u, "first_rank": first, "rank": width,
            "quotient_dimension": hilbert[u] - width, "matrix_sha256": matrix_hash,
            "pivot_sha256": digest(pivots), "forms_sha256": form_hash}


def lagrange(node, nodes):
    coefficients = [Fraction(1)]
    for other in nodes:
        if node == other:
            continue
        denominator = node - other
        expanded = [Fraction(0)] * (len(coefficients) + 1)
        for i, coefficient in enumerate(coefficients):
            expanded[i] -= coefficient * other / denominator
            expanded[i + 1] += coefficient / denominator
        coefficients = expanded
    require(all(sum(c * value**i for i, c in enumerate(coefficients)) == (value == node)
                for value in nodes), "Lagrange evaluation failed")
    return [(c.numerator, c.denominator) for c in coefficients]


def grid(case):
    nodes = [range(count) for count in unpack(case["node_counts"])]
    n = len(nodes)
    sufficient_degree = sum(len(coordinates) - 1 for coordinates in nodes)
    socle = case["socle"]
    form_degrees = [socle - 7, socle - 6]
    require(n == 15 and form_degrees == case["form_degrees"]
            and form_degrees[0] == sufficient_degree, "Unexpected grid interpolation degree")
    filtered = base_coefficients([len(coordinates) - 1 for coordinates in nodes])
    profile = [sum(filtered[:degree + 1]) for degree in range(1, 7)]
    require(profile == case["hilbert"], "Unexpected filtered grid Hilbert profile")

    first_points = [(0,) * n, *(tuple(int(i == j) for i in range(n)) for j in range(n))]
    other = (2,) + (0,) * (n - 1)
    points = [*first_points, other]
    require(len(set(points)) == len(points), "Duplicate interpolation point")
    require(all(all(value in coordinates for value, coordinates in zip(point, nodes, strict=True))
                for point in points), "Point outside the grid")
    indicators = [[lagrange(value, coordinates) for value, coordinates in zip(point, nodes, strict=True)]
                  for point in points]
    require(all(sum(len(factor) - 1 for factor in indicator) == sufficient_degree for indicator in indicators),
            "Unexpected degree for an indicator polynomial")
    # In the affine chart each product is the indicator of its point.
    # Homogenize it at degree 81; multiplying by the homogenizing variable gives degree 82.
    first_matrix = [[1, *point] if point != other else [0] * (n + 1) for point in points]
    matrix = [[*row, int(point == other)] for row, point in zip(first_matrix, points, strict=True)]
    first_rank = rank_mod_101([row.copy() for row in first_matrix])
    rank = rank_mod_101([row.copy() for row in matrix])
    quotient = profile[case["dual_degree"] - 1] - rank
    require(first_rank == case["first_rank"] and rank == case["rank"] and quotient == case["quotient"],
            "Unexpected multiplication ranks in the grid example")
    return {"degree": socle - case["dual_degree"], "first_rank": first_rank, "rank": rank,
            "quotient_dimension": quotient, "matrix_sha256": digest(matrix),
            "forms_sha256": digest({"degrees": form_degrees, "points": points, "indicators": indicators})}


def archived_rank(case):
    folder = HERE.parent / "rank-witness"
    for entry in (folder / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        expected, file = entry.split()
        require(sha256((folder / file).read_bytes()).hexdigest() == expected, f"Hash mismatch: {file}")
    group, index = case["group"], case["index"]
    transcript = json.loads((folder / "rank_certificates" / f"{group}_{index:03}.json").read_bytes())
    require([transcript["H"], transcript["D"]] == case["shape"] and transcript["rank"] == case["rank"]
            and transcript["matrix_sha256"] == case["matrix_sha256"], "Unexpected archived matrix")
    command = [sys.executable, "-B", "rank_protocol.py", group, str(index), "--verify"]
    require(not sys.flags.optimize, "Run the archived verifier without Python optimization")
    subprocess.run(command, cwd=folder, check=True, stdout=sys.stderr)
    return {"rank": case["rank"], "shape": case["shape"], "matrix_sha256": case["matrix_sha256"]}


CHECKS = {"dense": dense, "prime_window": prime_window, "sparse": sparse,
          "grid": grid, "archived_rank": archived_rank}


def main():
    raw = (HERE / "cases.json").read_bytes()
    cases = json.loads(raw)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--theorem", choices=cases, help="Replay one theorem's example")
    args = parser.parse_args()
    expected = json.loads((HERE / "expected.json").read_bytes())
    input_hash = sha256(raw).hexdigest()
    require(input_hash == expected["inputs_sha256"], "Witness input SHA-256 mismatch")
    require(set(cases) == set(expected["results"]), "Witness result labels differ")
    selected = [args.theorem] if args.theorem else cases
    results = {}
    for label in selected:
        result = CHECKS[cases[label]["kind"]](cases[label])
        require(result == expected["results"][label], f"Rank, matrix or certificate mismatch for {label}")
        results[label] = result
    print(json.dumps({"inputs_sha256": input_hash, "results": results}, indent=2))


if __name__ == "__main__":
    main()
