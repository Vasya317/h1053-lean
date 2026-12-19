"""Match the sparse rank certificates for 9.7-9.9 to the Lean Hilbert formula."""

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from math import comb
from pathlib import Path

from verify import HERE, digest, require, sparse, unpack


def polynomial_ring_dimension(variables, degree):
    return comb(variables + degree - 1, degree) if degree >= 0 else 0


def hilbert_coefficients(capacities):
    """Use inclusion-exclusion on the exponent upper bounds."""
    numerator = {0: 1}
    for capacity, count in sorted(Counter(capacities).items()):
        factor = {j * (capacity + 1): (-1) ** j * comb(count, j) for j in range(count + 1)}
        product = defaultdict(int)
        for i, a in numerator.items():
            for j, b in factor.items():
                product[i + j] += a * b
        numerator = product
    n = len(capacities)
    return [sum(c * polynomial_ring_dimension(n, degree - shift) for shift, c in numerator.items())
            for degree in range(sum(capacities) + 1)]


def check_case(label, case, expected):
    capacities = unpack(case["capacities"])
    n, delta, socle = len(capacities), min(capacities) + 1, sum(capacities)
    bound, dual_degree = case["offset"], case["dual_degree"]
    r = bound - delta
    generator_variables = [i for i, cap in enumerate(capacities) if cap + 1 <= bound]
    m = len(generator_variables)
    require(all(capacities[i] + 1 == delta for i in generator_variables),
            f"{label}: unexpected generator degree in the early window")
    if label == "9.7":
        require(n >= 16 and delta >= 4 and r == 2 and m == 3, "9.7: hypotheses fail")
    elif label == "9.8":
        require(n >= 21 and delta >= 5 and r == 3 and m == 3, "9.8: hypotheses fail")
    else:
        require(m >= 2 and r >= 1 and n >= (2 * m - 1) * r + 2 * m and delta >= r + 2,
                "9.9: regular-window inequalities fail")
    require(socle == case["socle"] and socle > 2 * bound and bound < 2 * delta,
            f"{label}: wrong socle degree or early window")
    require(case["groups"] == [1, 1], f"{label}: expected two fixed offsets")

    h = hilbert_coefficients(capacities)
    require(h == h[::-1] and h[-1] == 1, f"{label}: incorrect Hilbert symmetry or top dimension")
    early = [polynomial_ring_dimension(n, t) - h[t] for t in range(bound + 1)]
    for degree, dimension in enumerate(early):
        require(dimension == m * polynomial_ring_dimension(n, degree - delta),
                f"{label}: incorrect early ideal dimension in degree {degree}")
    require(early[delta:] == case["early_ideal"], f"{label}: early dimensions differ")

    first, second = socle - bound, socle - (bound - 1)
    layer = socle - dual_degree
    require(second <= layer <= socle < first + second, f"{label}: invalid replay layer")
    q = [h[t] - (h[t - first] if t >= first else 0) - (h[t - second] if t >= second else 0)
         for t in range(layer + 1)]
    require(min(q) > 0, f"{label}: truncation would change the coefficient in the replay layer")
    witness = sparse(case)
    require(witness == expected and witness["degree"] == layer and witness["first_rank"] == h[layer - first]
            and witness["rank"] == h[layer - first] + h[layer - second]
            and witness["quotient_dimension"] == q[layer],
            f"{label}: certified rank or quotient differs from the theorem formula")
    return {"variables": n, "first_relation_degree": delta, "window_bound": bound, "socle_degree": socle,
            "early_generator_coordinate_indices": generator_variables, "early_ideal_dimensions": early,
            "late_degrees": [first, second], "checked_layer": layer, "base_dimension": h[layer],
            "source_dimensions": [h[layer - first], h[layer - second]], "matrix_rank": witness["rank"],
            "quotient_dimension": q[layer], "minimum_untruncated_coefficient": min(q),
            "coefficient_prefix_sha256": digest(q), "matrix_sha256": witness["matrix_sha256"],
            "pivot_sha256": witness["pivot_sha256"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expected", type=Path, help="Compare against the pinned application receipt")
    args = parser.parse_args()
    raw = (HERE / "cases.json").read_bytes()
    cases = json.loads(raw)
    expected = json.loads((HERE / "expected.json").read_bytes())
    require(sha256(raw).hexdigest() == expected["inputs_sha256"], "Witness input SHA-256 mismatch")
    result = {label: check_case(label, cases[label], expected["results"][label]) for label in ("9.7", "9.8", "9.9")}
    if args.expected:
        receipt = json.loads(args.expected.read_bytes())
        root = HERE.parents[1]
        for path, digest_value in receipt["run"]["inputs_sha256"].items():
            require(sha256((root / path).read_bytes()).hexdigest() == digest_value, f"Input SHA-256 differs: {path}")
        require(result == receipt["results"], "Pinned profile applications differ")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
