# Reading Theorem 1.1 in Lean

Start with [page 2 of the published paper](https://zenodo.org/records/25042269/files/manuscript.pdf#page=2)
and [the exact theorem declaration](../PublicationFormalization/H1053/QuadLinearHilbertSeries.lean#L102).
Lean represents the Hilbert-series equality coefficient by coefficient.

The [worked Lean example](../examples/consumer/ImportH1053.lean) uses `ℚ`,
`n = 5`, `B = 2` and offsets `1, 2`. The conclusion `.1` is the fixed
squarefree-base formula; `.2` is the jointly general regular-quadric formula.
The formulas are linked in the table for reading directly in a browser.

| In the paper | In the declaration or its definitions |
| --- | --- |
| A characteristic-zero field | `[Field K] [CharZero K] [Infinite K]`. Infinitude follows from characteristic zero for fields; it is an explicit Lean typeclass here. |
| An arbitrary fixed finite list of offsets, with repetitions and the empty list allowed | `[Fintype I]` and `b : I → Nat`, with `∀ i, b i ≤ B`. No injectivity of `b` or nonemptiness of `I` is assumed. |
| The squarefree base, with `n > 2B` | `hN : 2*B<n` and `List.replicate n 1`: the entries are the defining exponents minus one. Its top degree is `n`. |
| A common nonempty coefficient open for every layer | Both conclusion predicates give a nonzero-evaluation witness for a polynomial in the coefficient parameters and put the universal layer quantifier inside its nonvanishing locus. The open can depend on the fixed list. |
| The quotient in the fixed monomial setting | [`F06MixedHilbertSumFormula`](../PublicationFormalization/H1053/F05B6LargeHilbertSeries.lean#L33) computes each layer in the polynomial ring modulo the degree component of the combined ideal. |
| The quotient for jointly general quadrics and late forms | [`F06JointRegularHilbertFormula`](../PublicationFormalization/H1053/F06JointRegularLargeDimension.lean#L14) uses both families in one coefficient space, with regularity for the quadrics on the same open. |
| Positive truncation | Coefficient `T` is used only if every coefficient through `T` is positive; otherwise the dimension is zero. |

The joint predicate is written as a product of the late factors, while the
displayed formula in the paper uses their sum. These are not asserted equal
as polynomials. The published Lean lemma
[`f06Baseline_positiveTruncation_product_eq_sum`](../PublicationFormalization/H1053/F06HilbertSeries.lean#L78)
identifies their **positive truncations** under the degree bound. The
declaration of Theorem 1.1 uses this lemma to pass between the two forms.

This is a guide to the correspondence, not an independent peer review or
an additional claim outside the two conclusions of Theorem 1.1.
