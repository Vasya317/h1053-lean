# Reading Theorem 1.2 in Lean

Start with [page 2 of the published paper](https://zenodo.org/records/25042269/files/manuscript.pdf#page=2).
The exact declaration is `PublicationFormalization.H1053.h1053MixedB9_manuscript`
in `PublicationFormalization/H1053/F06MixedB9ManuscriptCheckedV55.lean`,
line 28 of the restored archive. This is not a declaration in the compact
Git package.

| In the paper | What to look for in Lean |
| --- | --- |
| The base is fixed, with `dᵢ ∈ {2, 3}`. | The `MixedB9Statement` formulation uses defining exponents minus one (`1` or `2`). It does not assert the mixed result for jointly general quadrics and cubics. |
| A fixed finite list of late degrees `eᵢ = N - bᵢ`, where `0 ≤ bᵢ ≤ B`, `B ≤ 9` and `N > 2B`. | `MixedB9Statement` quantifies over the finite index type and offsets, with the top degree computed from the exponents minus one. The list is fixed before choosing the coefficient open. |
| Over a characteristic-zero field, the Hilbert series is the positive truncation of `H_A(t) (1 - ∑ᵢ t^(N-bᵢ))`. | The conclusion is `F06MixedHilbertSumFormula`, also used on the fixed-base side of [Theorem 1.1](THEOREM-1.1.md). Lean states the coefficient equalities on a common coefficient open. |

The final declaration applies `mixedB9Statement_of_ranksAfterP7S6`, then
fills the remaining finite-rank fields with checked results from the
archived witness modules. Those ranks are part of the proof, not additional
hypotheses on a user of this theorem. See the [archive walkthrough](archive-guide.md)
for one example of a rank certificate.

Use the [targeted restore and build instructions](REPRODUCE.md#c-import-only-theorem-12)
and the [import example](../examples/consumer/ImportMixedH1053.lean).
The published artifact reports the original Lean check; the companion's
download verification and the Comparator replay of **Theorem 1.1** do not
stand in for a new cold build of **Theorem 1.2**.
