# Reading Theorem 1.1 in Lean

Start with [page 2 of the current paper](https://zenodo.org/records/25433184/preview/H1053-v0.1.2.pdf?include_deleted=0#page=2)
or [page 2 of the proof edition](https://zenodo.org/records/25042269/preview/manuscript.pdf?include_deleted=0#page=2)
and [the exact theorem declaration](../PublicationFormalization/H1053/QuadLinearHilbertSeries.lean#L102).
Lean represents the Hilbert-series equality coefficient by coefficient.

## What the two conclusions say

Over a characteristic-zero field, fix a finite list $0\le b_i\le B$
with $n>2B$. The degrees of the late forms are $n-b_i$. On the
squarefree monomial base $k[x_1,\ldots,x_n]/(x_1^2,\ldots,x_n^2)$
the quotient by jointly general late forms has series
$[(1+t)^n(1-\sum_i t^{n-b_i})]_+$. The same formula holds in the
polynomial ring after imposing $n$ defining quadrics and the late forms,
with both families chosen jointly generally. Both conclusions allow
repeated offsets and the empty list.

## Why the quadratic proof works

For a nonempty list let $B_0=\max_i b_i$. In target degree $n-u$,
the source of block $i$ has degree $a_i=b_i-u$ when $b_i\ge u$.
There are no active sources for $u>B_0$. For $2u\le B_0$, take the
offset-$B_0$ form to be a power of $L=\sum_j x_j$. Its transpose
for the socle pairing is injective by the Boolean Lefschetz calculation,
so that block alone spans the target.

In the remaining layers, $0\le a_i<u$ and $n>2(a_i+u)$.
The squarefree rank-stratum argument starts at $n_0=2(a_i+u)+1$.
To propagate the normalized rank bound, delete a variable. Writing
$w=v+x_jz$ and $q=p+x_jq'$ shows that the image contains the contribution
of $v$ on degree $a_i-1$ in the kernel of projection and maps onto
the image of $v$ on degree $a_i$. The standard monomials of a quotient
are closed under divisibility, which bounds the normalized ranks after
deletion. Counting how many deletion projections preserve each independent
coordinate gives the dimension inequality in Section 5. The resulting
rank-stratum bound fits Proposition 4.1. Lemma 3.1 combines the nonzero
minors across the finitely many layers.

For the joint assertion, the regular-quadric locus is open and contains
the coordinate squares. On that locus the base Hilbert function is
constant. In each degree the rank of the ambient combined matrix is
the dimension of the base ideal plus the rank of the late map in the
quotient. The witnesses at the coordinate squares supply ambient minors
that persist on a joint nonempty open.

## Replay the five-variable example

The [worked Lean example](../examples/consumer/ImportH1053.lean) uses `ℚ`,
`n = 5`, `B = 2` and offsets `1, 2`. The conclusion `.1` is the fixed
squarefree-base formula; `.2` is the jointly general regular-quadric formula.
For a concrete specialization on the fixed base, choose $L^3$ for
$L=x_1+\cdots+x_5$ and choose $x_1x_2x_4x_5$ for the degree-four
form. The matrix of multiplication by $L^3$ from degree 1 to 4
has rows indexed by the variable omitted from each degree-four
monomial. The entry is zero if that variable is the multiplier, and
six otherwise. It is $6(J_5-I_5)$ with determinant
$24(-6)^4\ne0$, where $J_5$ is the all-ones matrix. The cubic spans
the target in degree 4 and the quotient vanishes in every higher
degree. Its dimensions in degrees 0 through 5 are $(1,5,10,9,0,0)$.
`python -B examples/worked_ranks.py` reproduces the layer ranks.
The [Comparator replay](ASSURANCE.md#replay-theorem-11-without-rebuilding)
uses the recorded Lean exports for both conclusions.

## Paper-to-Lean correspondence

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

See the [paper-to-Lean map](RESULTS.md) for all statement locators and
the [assurance guide](ASSURANCE.md) for the scope of the existing checks.
