# Theorem 1.2: From late forms to a rank certificate

[Current manuscript, p. 3](https://zenodo.org/records/25277287/files/H1053-v0.1.1.pdf#page=3)
· [Proof edition, p. 2](https://zenodo.org/records/25042269/files/manuscript.pdf#page=2)
· [Appendix A.1, p. 73](https://zenodo.org/records/25277287/files/H1053-v0.1.1.pdf#page=73)

## What the theorem says

Over a field $k$ of characteristic zero, fix the monomial algebra
$A=k[x_1,\ldots,x_n]/(x_1^{d_1},\ldots,x_n^{d_n})$ with $d_i\in\{2,3\}$.
Put $N=\sum_i(d_i-1)$ and $h_s=\dim_k A_s$, setting $A_s=0$ outside degrees
$0$ through $N$. Fix any finite list of offsets $0\le b_j\le B$, with
$B\le9$ and $N>2B$. The degrees of the late forms $f_j$ are $N-b_j$.
The offset list can contain repetitions or be empty.

On one nonempty Zariski-open subset of the product of those coefficient
spaces, the quotient series is

$$H_{A/(f_j)}(t)=\left[H_A(t)\left(1-\sum_j t^{N-b_j}\right)\right]_+.$$

The bracket keeps the terms before the first nonpositive coefficient. The
base is the stated fixed monomial algebra. The [quadratic theorem](THEOREM-1.1.md)
also has a conclusion about jointly general defining quadrics.

## From multiplication to Hilbert coefficients

In the target degree $N-u$, the $j$th form contributes only when $b_j\ge u$.
A multiplier must have degree $(N-u)-(N-b_j)=b_j-u$, so the map is

$$
\Phi_{N-u}:\bigoplus_{b_j\ge u}A_{b_j-u}\longrightarrow A_{N-u},
\qquad (q_j)_j\longmapsto\sum_j f_jq_j.
$$

Its image is the component of the generated ideal in that degree. The
monomial socle pairing identifies $h_{N-u}=h_u$, and maximal rank means
$\operatorname{rank}\Phi_{N-u}=\min(h_u,\sum_{b_j\ge u}h_{b_j-u})$.
Subtracting this from $h_u$ yields the nonnegative part of the untruncated
coefficient. The first nonpositive coefficient forces the quotient to vanish
in that degree. Since the algebra is generated in degree one, it also vanishes
in every higher degree. The empty list gives $H_A(t)$ directly.

For each layer, one specialization of maximal rank supplies a nonzero minor
as a polynomial in the coefficients. Take the minor to be $1$ in a rank-zero
layer. The product of these polynomials is nonzero and has a nonvanishing
point over the infinite field $k$. Its nonvanishing locus gives the common
open for all layers even when different specializations witness different
layers.

## How one witness covers two lists

The proof combines general rank estimates, reductions of degree lists and
explicit matrix witnesses for finite cases. Appendix A.1 shows one
surjectivity case. Six cubic and seven quadratic factors give $N=19$ and
$H_A(t)=(1+t+t^2)^6(1+t)^7$. At $u=6$ the target is $A_{13}$.
The coefficients give $h_2=84$, $h_3=358$ and $h_{13}=h_6=5531$.

1. List the active blocks by the multiplicities of source degrees
   $0,1,2,3$. The list $(0,0,2,15)$ gives two generators of degree 11 and
   fifteen of degree 10, since each source and generator degree sum to 13.
   The matrix has 5531 rows and $2\cdot84+15\cdot358=5538$ columns.
2. The stored seed fixes integer coefficients equal to zero or one in those
   generators. In the monomial bases, an entry is the coefficient of the
   row monomial divided by the column monomial, or zero when it is
   indivisible. The replay reconstructs this matrix modulo 2, checks its
   digest and verifies 5531 pivots. A full-size minor of the integer matrix
   is therefore odd. The same specialization has full row rank in
   characteristic zero.
3. For the second list $(0,0,1,16)$, let $g$ be one of the first list's
   degree-11 forms. With $L=\sum_i x_i$, multiplication
   $L:A_{10}\to A_{11}$ is surjective. Its transpose for the socle pairing
   is $L:A_8\to A_9$, which is injective by Lemma 6.1 since
   $8\le9\le N-8$. Choose $f\in A_{10}$ with $Lf=g$. Then
   $gA_2=f(LA_2)\subseteq fA_3$. The other blocks keep their images, so the
   modified list also spans the target at this specialization. A full-size
   minor gives a nonempty open for that second list.

### Replay the arithmetic

The [pinned witness directory](../examples/rank-witness/) contains the four
files from the v0.1.1 editorial archive and their
[SHA-256 digests](../examples/rank-witness/SHA256SUMS). From a checkout,
use Python with assertions enabled and NumPy 2.3.5:

```sh
python -m pip install numpy==2.3.5
cd examples/rank-witness
python -B rank_protocol.py b9u6 1 --verify
```

Leave `PYTHONOPTIMIZE` unset and omit `-O` and `-OO`. The output starts
with `b9u6 1 VERIFIED rank 5531 size (5531, 5538)`.
The command tests the matrix in step 2. The transfer in step 3 is a
characteristic-zero argument. The full proof contains the reductions and
remaining witnesses that cover the other lists and layers.

## Find the exact Lean statement

The declaration is `PublicationFormalization.H1053.h1053MixedB9_manuscript`
at line 28 of
`PublicationFormalization/H1053/F06MixedB9ManuscriptCheckedV55.lean`
in the [v0.1.0 proof archive](https://doi.org/10.5281/zenodo.25042269).

| In the paper | In Lean |
| --- | --- |
| Characteristic zero and the fixed monomial base | The `MixedB9Statement` formulation uses defining exponents minus one, so each entry is `1` or `2`. |
| Offset list and range | The statement quantifies over a finite index type and offsets, `B ≤ 9` and `2 * B < N`, with top degree computed from the exponents minus one. |
| One open for the entire Hilbert series | [`F06MixedHilbertSumFormula`](../PublicationFormalization/H1053/F05B6LargeHilbertSeries.lean#L33) expresses the layer dimensions coefficient by coefficient on the common nonvanishing locus. |
| Rank inputs to the proof | The declaration applies `mixedB9Statement_of_ranksAfterP7S6` and fills the remaining rank fields from the archived witness modules. |

Use the [targeted restore route](REPRODUCE.md#c-import-only-theorem-12) and
[Lean import example](../examples/consumer/ImportMixedH1053.lean) for the
full declaration. The [assurance guide](ASSURANCE.md) records the distinct
checks for the compact library and the public Comparator replay of Theorem 1.1.
The [result map](RESULTS.md) covers the other results and identifies their
evidence and availability.
