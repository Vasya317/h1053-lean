"""Reproduce the arithmetic for the companion's worked rank examples."""

from collections import Counter
from itertools import product
from math import comb, factorial, prod


def rank_mod_101(matrix):
    """Compute row rank over the prime field with 101 elements."""
    pivot_row = 0
    for column in range(len(matrix[0])):
        pivot = next(
            (row for row in range(pivot_row, len(matrix)) if matrix[row][column] % 101),
            None,
        )
        if pivot is None:
            continue
        matrix[pivot_row], matrix[pivot] = matrix[pivot], matrix[pivot_row]
        pivot_values = matrix[pivot_row]
        inverse = pow(pivot_values[column] % 101, -1, 101)
        for row in range(pivot_row + 1, len(matrix)):
            ratio = matrix[row][column] * inverse % 101
            matrix[row] = [
                (value - ratio * pivot_value) % 101
                for value, pivot_value in zip(matrix[row], pivot_values, strict=True)
            ]
        pivot_row += 1
    return pivot_row


def monomial_basis(capacities):
    basis = [[] for _ in range(sum(capacities) + 1)]
    for exponent in product(*(range(capacity + 1) for capacity in capacities)):
        basis[sum(exponent)].append(exponent)
    return basis


def power_of_linear_sum(basis, degree):
    return {
        exponent: factorial(degree) // prod(factorial(i) for i in exponent)
        for exponent in basis[degree]
    }


def specialization_ranks(basis, forms):
    ranks, quotient = [], []
    for degree, targets in enumerate(basis):
        columns = [
            (form, exponent)
            for form_degree, form in forms
            if form_degree <= degree
            for exponent in basis[degree - form_degree]
        ]
        matrix = [
            [
                form.get(tuple(t - s for t, s in zip(target, source, strict=True)), 0)
                for form, source in columns
            ]
            for target in targets
        ]
        rank = rank_mod_101(matrix)
        if rank != min(len(targets), len(columns)):
            raise RuntimeError(f"The specialization has nonmaximal rank in degree {degree}")
        ranks.append(rank)
        quotient.append(len(targets) - rank)
    return ranks, quotient


def quadratic_base():
    """Verify (L^3, x1*x2*x4*x5) modulo the five coordinate squares."""
    basis = monomial_basis((1, 1, 1, 1, 1))
    return specialization_ranks(basis, [(3, power_of_linear_sum(basis, 3)), (4, {(1, 1, 0, 1, 1): 1})])


def width_four():
    """Verify ((x+y+z)^5, x^3*y^3) modulo (x^4,y^4,z^4)."""
    basis = monomial_basis((3, 3, 3))
    return specialization_ranks(basis, [(5, power_of_linear_sum(basis, 5)), (6, {(3, 3, 0): 1})])


def base_coefficients(capacities):
    base = [1]
    for capacity in capacities:
        base = [
            sum(base[i - j] for j in range(capacity + 1) if 0 <= i - j < len(base))
            for i in range(len(base) + capacity)
        ]
    return base


def late_sum_coefficients(base, degrees):
    extended = base + [0] * max(degrees, default=0)
    return [
        value - sum(base[index - degree] for degree in degrees if 0 <= index - degree < len(base))
        for index, value in enumerate(extended)
    ]


def variable_bound():
    """Check Corollary 6.7's boundary and calculate the predicted series tail."""
    bound = 5
    applies = [bound**2 + 3 * bound < 2 * n + 1 for n in (19, 20)]
    base = base_coefficients([3] * 20)
    coefficients = late_sum_coefficients(base, [55, 56])
    stop = next(i for i, coefficient in enumerate(coefficients) if coefficient <= 0)
    return applies, coefficients[55 : stop + 1], stop


def conditional_ranks():
    """Evaluate the two-late-degree formula assuming the first group has maximal rank."""
    h3, h4, h5 = comb(23, 3), comb(24, 4), comb(25, 5) - 3
    first = min(h5, 4 * h4)
    return first, [(a, min(h5, first + a * h3), max(0, h5 - first - a * h3)) for a in (4, 5, 6)]


def prime_window():
    """Multiply by xyz in Q[x,y,z]/(xy-z^2,x^3,y^3) in the normal monomial basis."""
    basis = [[] for _ in range(6)]
    for exponent in product(range(3), range(3), range(2)):
        basis[sum(exponent)].append(exponent)
    ranks = [0, 0, 0]
    for sources in basis[:3]:
        image = set()
        for i, j, k in sources:
            carry, remainder = divmod(k + 1, 2)
            target = i + 1 + carry, j + 1 + carry, remainder
            if target[0] < 3 and target[1] < 3:
                image.add(target)
        ranks.append(len(image))
    return ranks, [len(layer) - rank for layer, rank in zip(basis, ranks, strict=True)]


def one_relation():
    """Verify ((x+y+z)^6, x^2*y^4*z) modulo (x^3,y^5,z^5)."""
    basis = monomial_basis((2, 4, 4))
    return specialization_ranks(basis, [(6, power_of_linear_sum(basis, 6)), (7, {(2, 4, 1): 1})])


def early_relation_dimensions():
    """Check Theorem 9.6 on a five-variable base with offsets 5 and 3."""
    base = base_coefficients([2, 5, 5, 5, 5])
    relation_dimension = comb(6, 2)
    offsets = (5, 3)
    checks = [
        (u, sum(base[b - u] for b in offsets if b >= u), base[u] - relation_dimension)
        for u in (3, 4, 5)
    ]
    central = comb(7, 3) - relation_dimension, base[2]
    return checks, central


def two_step_profile():
    """Compare the two Hilbert series in the paper at d=2 and n=16."""
    pure_power = base_coefficients([3] * 3 + [6] * 13)
    residual_series = base_coefficients([1] * 3 + [6] * 13)
    auxiliary_series = (1, 3, 3, 1)
    substituted = [
        sum(weight * residual_series[degree - 2 * i]
            for i, weight in enumerate(auxiliary_series)
            if 0 <= degree - 2 * i < len(residual_series))
        for degree in range(len(pure_power))
    ]
    if substituted != pure_power:
        raise RuntimeError("The two-step bases have different Hilbert functions")
    return len(pure_power) - 1, [comb(15 + d, d) - pure_power[d] for d in (4, 5, 6)]


def three_step_profile():
    """Check the early divided-power contractions in the paper's 21-variable base."""
    terms = [(36, 3, 3, 3), (0, 15, 15, 15)]
    images = [[] for _ in range(9)]
    for exponent in product(range(9), repeat=4):
        x, y, z, t = exponent
        degree = sum(exponent)
        if degree > 8:
            continue
        image = [
            tuple(a - b for a, b in zip(term, exponent, strict=True))
            for term in terms
            if all(a >= b for a, b in zip(term, exponent, strict=True))
        ]
        if bool(image) != (x == 0 or max(y, z, t) <= 3):
            raise RuntimeError("The divided-power annihilator has an unexpected early monomial")
        if image:
            images[degree].append(image)
    for layer in images:
        counts = Counter(term for image in layer for term in image)
        if any(not any(counts[term] == 1 for term in image) for image in layer):
            raise RuntimeError("An early contraction lost its unique support term")
    other_layers = base_coefficients([8] * 17)
    hilbert = [
        sum(len(images[i]) * other_layers[degree - i] for i in range(degree + 1))
        for degree in range(9)
    ]
    return 45 + 17 * 8, [comb(20 + d, d) - hilbert[d] for d in range(9)]


def linear_block_margins():
    """Recompute the bounded-profile margins in Proposition 6.2."""
    groups = []
    for n in range(4, 10):
        margins = []
        for cubics in range(n + 1):
            base = base_coefficients([1] * (n - cubics) + [2] * cubics)
            for u in range(2, n - 1):
                if n + cubics < 2 * u + 3:
                    continue
                dimension = base[u]
                for d in range(1, u + 1):
                    saturated = dimension * comb(n - d, u - d) // comb(n, u)
                    stratum = d * (n - d) + saturated - 1
                    margins.append(dimension * (n - d) - n * stratum)
        groups.append((n, len(margins), min(margins)))
    return groups


def regular_window_profile():
    """Check the regular-window inequalities for the example with two quartics."""
    n, m, depth, delta = 10, 2, 2, 4
    hilbert = base_coefficients([delta - 1] * m + [6] * (n - m))
    threshold = (2 * m - 1) * depth + 2 * m
    dimensions = [comb(n + d - 1, d) - hilbert[d] for d in range(delta, delta + depth + 1)]
    return n >= threshold, len(hilbert) - 1, dimensions


def macaulay_raise(value, degree):
    raised = 0
    while value:
        upper = degree
        while comb(upper + 1, degree) <= value:
            upper += 1
        value -= comb(upper, degree)
        raised += comb(upper + 1, degree + 1)
        degree -= 1
    return raised


def stable_points():
    """Count the grid's filtered Newton basis and check the finite growth bounds."""
    counts = [3] * 3 + [6] * 12
    affine_basis = base_coefficients(counts)
    profile = [sum(affine_basis[: degree + 1]) for degree in range(1, 7)]
    checks = [
        all(macaulay_raise(c, 3) <= (3873 * c + 815) // 816 for c in range(1, 816)),
        all(macaulay_raise(macaulay_raise(macaulay_raise(c, 2), 3), 4) <= (15456 * c + 135) // 136
            for c in range(1, 136)),
        all(comb(c + 5, 6) <= (53856 * c + 15) // 16 for c in range(1, 16)),
        all(macaulay_raise(c, 2) <= 6 * c for c in range(1, 137)),
    ]
    if not all(checks):
        raise RuntimeError("A published stable-points growth bound failed")
    return sum(counts), profile


if __name__ == "__main__":
    ranks, quotient = quadratic_base()
    print(f"Theorem 1.1 witness ranks: {ranks}")
    print(f"Theorem 1.1 quotient dimensions: {quotient}")
    print(f"Proposition 6.2 (variables, cases, least margin): {linear_block_margins()}")
    ranks, quotient = width_four()
    print(f"Theorem 6.3 witness ranks over F_101: {ranks}")
    print(f"Theorem 6.3 quotient dimensions over Q: {quotient}")
    applies, tail, stop = variable_bound()
    print(f"Corollary 6.7 with B=5 at n=19 and n=20: {applies}")
    print(f"Corollary 6.7 predicted coefficients from degree 55 through degree {stop}: {tail}")
    ranks, quotient = prime_window()
    print(f"Theorems 9.2 and 9.4 specialization ranks: {ranks}")
    print(f"Theorems 9.2 and 9.4 specialization quotient dimensions: {quotient}")
    ranks, quotient = one_relation()
    print(f"Theorem 9.5 witness ranks over F_101: {ranks}")
    print(f"Theorem 9.5 quotient dimensions over Q: {quotient}")
    checks, central = early_relation_dimensions()
    print(f"Theorem 9.6 (u, source dimension, injectivity bound): {checks}")
    print(f"Theorem 9.6 (central bound, target dimension): {central}")
    print(f"Theorem 9.7 (common socle degree, two-step relation dimensions): {two_step_profile()}")
    print(f"Theorem 9.8 (socle degree, early relation dimensions): {three_step_profile()}")
    print(f"Theorem 9.9 (variable bound, socle degree, early relation dimensions): {regular_window_profile()}")
    print(f"Theorem 9.10 (surjectivity degree, grid Hilbert profile): {stable_points()}")
    first, results = conditional_ranks()
    print(f"Theorem 9.11 and Corollary 9.12 assumed first-group rank: {first}")
    print(f"Conditional (additional forms, mixed rank, quotient dimension): {results}")
