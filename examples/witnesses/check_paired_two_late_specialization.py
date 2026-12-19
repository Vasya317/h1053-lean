"""Transport the certified degree-150 maps to a second base for Corollary 9.12."""

import argparse
from collections import defaultdict
from hashlib import sha256
import json
from math import comb
from pathlib import Path

from check_profile_formula import hilbert_coefficients
from check_two_late_specialization import check
from verify import HERE, digest, require, unpack


def shear(polynomial, sign):
    """Apply the graded substitution x_0 -> x_0 + sign*x_1."""
    transformed = defaultdict(int)
    for (x, y, *other), coefficient in polynomial.items():
        for added in range(x + 1):
            term = (x - added, y + added, *other)
            transformed[term] += coefficient * comb(x, added) * sign**added
    return {term: value for term, value in transformed.items() if value}


def transport(polynomial, degree):
    require(polynomial and all(sum(term) == degree for term in polynomial), "Invalid homogeneous input form")
    moved = shear(polynomial, 1)
    require(all(sum(term) == degree for term in moved) and shear(moved, -1) == polynomial,
            "The substitution did not preserve the homogeneous form and its inverse")
    return moved


def coefficient_table(polynomials):
    return [[{"exponents": term, "coefficient": value} for term, value in sorted(poly.items())]
            for poly in polynomials]


def check_pair(case, expected):
    first, forms = check(case, expected)
    capacities = unpack(case["capacities"])
    n = len(capacities)
    base = [{tuple(degree if i == variable else 0 for i in range(n)): 1}
            for variable, degree in enumerate(first["base_degrees"])]
    transformed_base = [transport(poly, degree) for poly, degree in zip(base, first["base_degrees"], strict=True)]
    distinguishing_term = (4, 1) + (0,) * (n - 2)
    distinguishing_coefficient = transformed_base[0].get(distinguishing_term)
    require(distinguishing_coefficient == 5
            and all(a <= b for a, b in zip(distinguishing_term, capacities, strict=True)),
            "The transformed first generator does not distinguish the two ideals")

    degrees = [first["first_form_degree"]] * case["groups"][0] + [first["second_form_degree"]] * case["groups"][1]
    original_forms = [{tuple(item["exponents"]): item["coefficient"] for item in polynomial} for polynomial in forms]
    transported_forms = [transport(poly, degree) for poly, degree in zip(original_forms, degrees, strict=True)]
    basis = hilbert_coefficients(capacities)
    require(basis[0] == 1 and basis[-1] == 1 and len(basis) == first["socle_degree"] + 1,
            "Different initial or socle Hilbert coefficient")
    common = {"hilbert_degree_zero": basis[0], "socle_degree": first["socle_degree"],
              "hilbert_coefficients_through_socle_sha256": digest(basis),
              "first_rank": first["first_minor"]["size"], "joint_rank": first["combined_minor"]["size"],
              "degree_150_quotient_dimension": first["quotient_dimension"]}
    moved = {"base": coefficient_table(transformed_base), "late_forms": coefficient_table(transported_forms)}
    return {"target_degree": first["target_degree"], "invariant_data": common,
            "first_base_degrees": first["base_degrees"], "first_late_forms_sha256": first["coefficient_table_sha256"],
            "transported_base_sha256": digest(moved["base"]),
            "transported_late_forms_sha256": digest(moved["late_forms"]),
            "distinct_ideal_exponents": distinguishing_term,
            "distinct_ideal_coefficient": distinguishing_coefficient}, moved


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expected", type=Path, help="Compare against the pinned application receipt")
    parser.add_argument("--write-transport", type=Path, help="Create the transported base and late coefficient tables")
    args = parser.parse_args()
    fixture = (HERE / "cases.json").read_bytes()
    expected = json.loads((HERE / "expected.json").read_bytes())
    require(sha256(fixture).hexdigest() == expected["inputs_sha256"], "Different witness fixture")
    result, moved = check_pair(json.loads(fixture)["9.11"], expected["results"]["9.11"])
    output = json.dumps(result, indent=2)
    if args.expected:
        receipt = json.loads(args.expected.read_bytes())
        require(json.loads(output) == receipt["result"], "Different paired-base certificate")
    if args.write_transport:
        with args.write_transport.open("x", encoding="utf-8", newline="") as out:
            json.dump(moved, out, ensure_ascii=True, separators=(",", ":"))
    print(output)


if __name__ == "__main__":
    main()
