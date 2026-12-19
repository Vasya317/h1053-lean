"""Reconstruct the first and combined multiplication minors in Theorem 9.11."""

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from heapq import heapify, heappop, heappush
from itertools import combinations_with_replacement
import json
from pathlib import Path

from check_profile_formula import hilbert_coefficients, polynomial_ring_dimension
from verify import HERE, digest, require, unpack


def bounded_sources(bounds, degree, index=0, prefix=()):
    if index == len(bounds):
        if degree == 0:
            yield prefix
        return
    coordinate, limit = bounds[index]
    for exponent in range(min(limit, degree) + 1):
        yield from bounded_sources(bounds, degree - exponent, index + 1, prefix + (coordinate,) * exponent)


def exponents(support, n):
    powers = [0] * n
    for index in support:
        powers[index] += 1
    return tuple(powers)


def generate_forms(case, n):
    encoded = bytearray()
    forms = []
    first, second = case["groups"]
    u = case["dual_degree"]
    for group in range(first + second):
        degree = case["offset"] - int(group >= first) - u
        covered = set()
        for source in combinations_with_replacement(range(n), degree):
            if source in covered:
                continue
            order = sorted(range(n), key=lambda i: sha256(bytes([case["seed"], u, group, *source, i])).digest())
            complement = tuple(sorted((*source, *order[:u])))
            bounds = sorted(Counter(complement).items())
            covered.update(bounded_sources(bounds, degree))
            encoded.extend((group, *complement))
            forms.append((group, complement))
    require(sha256(encoded).hexdigest() == case["forms_sha256"], "Different fixed form coefficients")
    return forms


def multiplication_rows(forms, capacities, source_degrees, target):
    rows = defaultdict(set)
    for group, complement in forms:
        exps = exponents(complement, len(capacities))
        require(all(a <= b for a, b in zip(exps, capacities, strict=True)), "A form exceeds the base capacities")
        form = tuple(b - a for a, b in zip(exps, capacities, strict=True))
        degree = source_degrees[group]
        require(sum(form) + degree == target, "A form has the wrong homogeneous degree")
        # A product survives precisely when its multiplier fits the
        # remaining capacity in each variable.
        for source in bounded_sources(sorted(Counter(complement).items()), degree):
            powers = exponents(source, len(capacities))
            product = tuple(a + b for a, b in zip(form, powers, strict=True))
            require(sum(product) == target
                    and all(a <= b for a, b in zip(product, capacities, strict=True)),
                    "A product has the wrong target degree or exceeds a coordinate capacity")
            column = (group, source)
            require(column not in rows[product], "A coefficient was counted twice")
            rows[product].add(column)
    return rows


def triangular_minor(rows, expected_columns):
    active = {row: set(columns) for row, columns in rows.items()}
    inverse = defaultdict(set)
    for row, columns in active.items():
        for column in columns:
            inverse[column].add(row)
    require(inverse.keys() == expected_columns, "The multiplication matrix misses a source column")
    available = [row for row, columns in active.items() if len(columns) == 1]
    heapify(available)
    pivots = []
    while available:
        row = heappop(available)
        if not active[row]:
            continue
        column, = active[row]
        pivots.append((row, column))
        for member in inverse.pop(column):
            active[member].remove(column)
            if len(active[member]) == 1:
                heappush(available, member)
    require(not inverse and len(pivots) == len(expected_columns), "No full triangular minor found")
    column_order = {column: index for index, (_, column) in enumerate(pivots)}
    for index, (row, column) in enumerate(pivots):
        require(column in rows[row] and all(column_order[item] <= index for item in rows[row]),
                "The proposed minor is not unit lower triangular")
    return {"size": len(pivots), "determinant_in_pivot_order": 1, "pivot_sha256": digest(pivots)}


def check(case, expected):
    capacities = unpack(case["capacities"])
    n, socle, u = len(capacities), sum(capacities), case["dual_degree"]
    first, second = case["groups"]
    require((n, socle, u, first, second) == (21, 156, 6, 4, 5), "Different Theorem 9.11 specialization")
    h = hilbert_coefficients(capacities)
    early_ideal = [polynomial_ring_dimension(n, degree) - h[degree] for degree in range(9)]
    require(h == h[::-1] and h[-1] == 1 and early_ideal == [0] * 5 + case["early_ideal"],
            "The homogeneous pure-power base has a different profile")
    offsets = [9] * first + [8] * second
    source_degrees = [offset - u for offset in offsets]
    target = socle - u
    bases = [set(combinations_with_replacement(range(n), degree)) for degree in source_degrees]
    require(all(len(basis) == h[degree] for basis, degree in zip(bases, source_degrees, strict=True)),
            "Unexpected degree-two or degree-three monomial basis")
    column_basis = {(group, source) for group, basis in enumerate(bases) for source in basis}
    first_basis = {entry for entry in column_basis if entry[0] < first}
    forms = generate_forms(case, n)
    actual_rows = multiplication_rows(forms, capacities, source_degrees, target)
    deficit_rows = {
        tuple(i for i, power in enumerate(row) for _ in range(capacities[i] - power)): columns
        for row, columns in actual_rows.items()
    }
    matrix_hash = digest([(row, sorted(columns)) for row, columns in sorted(deficit_rows.items())])
    require(matrix_hash == expected["matrix_sha256"], "Different multiplication entries or column identities")
    first_rows = {row: columns & first_basis for row, columns in actual_rows.items()}
    first_minor = triangular_minor(first_rows, first_basis)
    combined_minor = triangular_minor(actual_rows, column_basis)
    ranks = first_minor["size"], combined_minor["size"]
    predicted = min(h[u], first * h[9-u]), min(h[u], first * h[9-u] + second * h[8-u])
    quotient = h[target] - ranks[1]
    require(ranks == predicted == (expected["first_rank"], expected["rank"])
            and quotient == expected["quotient_dimension"], "The two exact ranks disagree with the theorem formula")
    coefficient_table = [[] for _ in offsets]
    for group, complement in forms:
        powers = exponents(complement, n)
        coefficient_table[group].append({
            "exponents": [capacity - power for capacity, power in zip(capacities, powers, strict=True)],
            "coefficient": 1,
        })
    summary = {"base_degrees": [capacity + 1 for capacity in capacities], "socle_degree": socle,
               "early_ideal_dimensions": early_ideal, "target_degree": target, "target_dimension": h[target],
               "first_form_degree": socle - 9, "first_source_degree": 9 - u, "first_source_dimension": h[9-u],
               "second_form_degree": socle - 8, "second_source_degree": 8 - u, "second_source_dimension": h[8-u],
               "forms_sha256": case["forms_sha256"], "coefficient_table_sha256": digest(coefficient_table),
               "matrix_sha256": matrix_hash, "first_minor": first_minor, "combined_minor": combined_minor,
               "added_rank_modulo_first_image": ranks[1] - ranks[0], "quotient_dimension": quotient}
    return summary, coefficient_table


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expected", type=Path, help="Compare against the pinned application receipt")
    parser.add_argument("--write-forms", type=Path, help="Create a fixed list of rational generator coefficients")
    args = parser.parse_args()
    fixture = (HERE / "cases.json").read_bytes()
    expected = json.loads((HERE / "expected.json").read_bytes())
    require(sha256(fixture).hexdigest() == expected["inputs_sha256"], "Different witness fixture")
    result, forms = check(json.loads(fixture)["9.11"], expected["results"]["9.11"])
    if args.expected:
        receipt = json.loads(args.expected.read_bytes())
        require(result == receipt["result"], "Different degree-150 multiplication certificate")
    if args.write_forms:
        with args.write_forms.open("x", encoding="utf-8", newline="") as out:
            json.dump(forms, out, ensure_ascii=True, separators=(",", ":"))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
