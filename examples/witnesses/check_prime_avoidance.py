"""Check the shared quadratic base and the late cubic in Theorems 9.2 and 9.4."""

import argparse
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

from verify import HERE, digest, prime_window, require


def reduce_product(left, right, caps):
    x, y, z = (a + b for a, b in zip(left, right, strict=True))
    pairs, remainder = divmod(z, 2)
    normal = (x + pairs, y + pairs, remainder)
    return normal if all(e <= cap for e, cap in zip(normal, caps, strict=True)) else None


def determinant(matrix):
    a, b, c = matrix
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def certificate(case):
    caps, form = case["capacities"], case["form"]
    require(caps == [2, 2, 1] and form == [1, 1, 1], "Unexpected complete intersection or late form")
    variables = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    basis = sorted(product(*(range(cap + 1) for cap in caps)), key=lambda a: (sum(a), a))
    products = [[reduce_product(exponent, variable, caps) for exponent in basis] for variable in variables]
    for column in products:
        surviving = [image for image in column if image is not None]
        require(len(surviving) == len(set(surviving)), "A variable action is not injective on its surviving monomials")
    socle = [exponent for exponent, images in zip(basis, zip(*products, strict=True), strict=True)
             if all(image is None for image in images)]
    socle_degree = sum(caps)
    require(socle == [tuple(caps)] and socle_degree == 5, "Unexpected common annihilator of the variables")
    delta, offset, degree = 2, 2, sum(form)
    require(socle_degree > 2 * delta and degree == socle_degree - offset, "Socle bound or late-form degree differs")

    # This is the matrix of second derivatives of xy - z^2 in (x, y, z).
    # A product of two linear forms has a Hessian of rank at most two.
    terms = [((1, 1, 0), 1), ((0, 0, 2), -1)]
    hessian = [[sum(c * a[i] * (a[j] - int(i == j)) for a, c in terms) for j in range(3)] for i in range(3)]
    hessian_det = determinant(hessian)
    require(hessian_det == 2, "The quadratic avoidance determinant differs")

    h = [sum(sum(exponent) == d for exponent in basis) for d in range(socle_degree + 1)]
    images = []
    ranks = [0] * (socle_degree + 1)
    for exponent in basis:
        image = reduce_product(exponent, form, caps)
        images.append(image)
        if image is not None:
            ranks[sum(image)] += 1
    surviving = [image for image in images if image is not None]
    require(len(surviving) == len(set(surviving)), "Surviving multiples of the late cubic are not independent")
    quotient = [dimension - rank for dimension, rank in zip(h, ranks, strict=True)]
    coefficients = [dimension - (h[d - degree] if d >= degree else 0) for d, dimension in enumerate(h)]
    first_zero = next(d for d, value in enumerate(coefficients) if value <= 0)
    require(first_zero == 4 and quotient == coefficients[:first_zero] + [0] * (len(h) - first_zero),
            "The ranks do not reproduce the positively truncated coefficients")
    return {"delta": delta, "offset": offset, "socle_degree": socle_degree,
            "socle_basis_exponents": [list(a) for a in socle], "variable_actions_sha256": digest(products),
            "late_form_exponents": form, "late_form_degree": degree, "normal_basis_sha256": digest(basis),
            "quadratic_hessian": hessian, "quadratic_hessian_determinant": hessian_det,
            "hilbert_dimensions": h, "multiplication_ranks": ranks,
            "multiplication_images_sha256": digest(images), "first_nonpositive_degree": first_zero,
            "quotient_dimensions": quotient}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expected", type=Path, help="Compare against the pinned application receipt")
    args = parser.parse_args()
    inputs = (HERE / "cases.json").read_bytes()
    cases = json.loads(inputs)
    witness = json.loads((HERE / "expected.json").read_bytes())
    require(sha256(inputs).hexdigest() == witness["inputs_sha256"], "Witness input SHA-256 differs")
    case = cases["9.2"]
    require(case == cases["9.4"], "The prime and avoidance examples use different inputs")
    arithmetic = prime_window(case)
    require(arithmetic == witness["results"]["9.2"] == witness["results"]["9.4"], "Rank fixture differs")
    result = certificate(case)
    require(result["multiplication_ranks"] == arithmetic["ranks"]
            and result["quotient_dimensions"] == arithmetic["quotient_dimensions"], "Ranks or quotient dimensions differ")
    if args.expected:
        receipt = json.loads(args.expected.read_bytes())
        root = HERE.parents[1]
        for path, digest_value in receipt["run"]["inputs_sha256"].items():
            require(sha256((root / path).read_bytes()).hexdigest() == digest_value, f"Input SHA-256 differs: {path}")
        require(result == receipt["result"], "Pinned prime-window and avoidance results differ")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
