# Theorem 1.2: From late forms to a rank certificate

[Current manuscript, p. 3](https://zenodo.org/records/25433184/preview/H1053-v0.1.2.pdf?include_deleted=0#page=3)
· [Proof edition, p. 2](https://zenodo.org/records/25042269/preview/manuscript.pdf?include_deleted=0#page=2)
· [Appendix A.1, p. 73](https://zenodo.org/records/25433184/preview/H1053-v0.1.2.pdf?include_deleted=0#page=73)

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

## Which layers need finite evidence

For a nonempty list set $B_0=\max_j b_j$. This is an attained maximum, so a
block with offset $B_0$ is available, and $N\ge2B_0+1$.

| Layer | How the proof settles its rank |
| --- | --- |
| $u>B_0$ | Every source degree is negative and the rank is zero. |
| $u=B_0$ | Every active source is $A_0$. Independently choose its image in $A_{N-u}$ to attain the smaller of the two dimensions. |
| $0\le u<B_0$, $2u\le B_0$ | Specialize an offset-$B_0$ form to $L^{N-B_0}$ for $L=\sum_i x_i$. The transpose of its block is multiplication by $L^{N-B_0}:A_u\to A_{N-B_0+u}$. Lemma 6.1 applies because $u\le N-B_0+u\le N-u$, so this block is surjective. |
| $u=B_0-1$, $B_0\ge3$ | The active sources have degree zero or one, $u\ge2$, and $N\ge2u+3$. Proposition 6.2 gives the combined rank of those direct and linear blocks. |
| $B_0/2<u\le B_0-2$ | The maximum source degree $a=B_0-u$ satisfies $2\le a<u$ and $u+a<N/2$. Apply the coordinate bound or the profile and endpoint analysis below. |

The last row first occurs at $B_0=5$. The possible $u$ are $3$ for $B_0=5$,
$4$ for $B_0=6$, $4,5$ for $B_0=7$, $5,6$ for $B_0=8$, and $5,6,7$ for
$B_0=9$. For each of these nine pairs, the numerical inequality of
Proposition 6.6 holds above a threshold in the number of variables. Below
the threshold there are finitely many quadratic and cubic factor counts to
consider. The case $B_0=5$ uses lower-shadow and annihilator bounds. The
cases $6\le B_0\le9$ use bounds at the first two socle degrees,
$2B_0+1$ and $2B_0+2$, then propagate the available bounds by shortening.
Local estimates sharpen the weaker profiles.

The remaining tests distinguish injectivity when the source dimension is
the smaller one and surjectivity when the target dimension is the smaller
one. The finite coverage analysis assigns an explicit matrix witness or a
valid transfer to each remaining endpoint list. For example, when a known
surjective specialization has a linear block $fA_1$, $\dim A_1$ new direct
columns can be specialized to the products of $f$ with a basis of $A_1$.
They have the same span. For an injective specialization, direct columns
can extend the independent list up to the target dimension. These arguments
explain how the coverage can include more lists than physical matrices.
The [v0.1.1 manuscript](https://zenodo.org/records/25277287/files/H1053-v0.1.1.pdf)
gives the threshold table, the full layer assembly in Section 6, and the
finite inputs in Appendix A.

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

## Replay the published finite index

The [full finite replay](verification/mixed-b9-finite-replay-v1.json) records 274 independent reductions
and checks their archived bindings for all 402 rank obligations and 387 lists. The
[reader command](../examples/witnesses/README.md#archived-finite-replay-for-theorem-12) also checks the
403 indexed degree assignments and reports the historical status-file digest mismatch.

The [rank-direction and proof binding check](verification/mixed-b9-finite-proof-bindings-v1.json)
recomputes the source and target dimensions for each obligation from
`(1+t+t²)^p(1+t)^s`. Among the 285 surjectivity obligations, 117 have equal
dimensions. Among the 117 injectivity obligations, 15 have equal dimensions.
Twelve indexed assignments strictly raise a source degree from $b$ to
$a$. In all twelve, the bound $a+b\le N$ needed for Lefschetz injectivity
and its dual surjectivity holds. The smallest margin $N-a-b$ is 14.

The same check locates the Lean declarations for all 274 transcripts.
For 65 requests, the scope index points directly to declarations on the
proof graph rooted at `h1053MixedB9_manuscript`. In the other 209, the
indexed Lean witness uses an archived rank declaration in the same source
file. Those rank declarations are on the rooted graph. The public command
reconstructs the dimensions and source locators, and can write their full
index with `--write-locators`.

## Find the exact Lean statement

The declaration is `PublicationFormalization.H1053.h1053MixedB9_manuscript`
at line 28 of
`PublicationFormalization/H1053/F06MixedB9ManuscriptCheckedV55.lean`
in the [v0.1.0 proof archive](https://doi.org/10.5281/zenodo.25042269).

| In the paper | In Lean |
| --- | --- |
| Characteristic zero and the fixed monomial base | The [`MixedB9Statement`](lean-sources/PublicationFormalization/H1053/MixedB9ReadOnlyStatement.lean#L9) formulation uses defining exponents minus one, so each entry is `1` or `2`. |
| Offset list and range | The statement quantifies over a finite index type and offsets, `B ≤ 9` and `2 * B < N`, with top degree computed from the exponents minus one. |
| One open for the entire Hilbert series | [`F06MixedHilbertSumFormula`](../PublicationFormalization/H1053/F05B6LargeHilbertSeries.lean#L33) expresses the layer dimensions coefficient by coefficient on the common nonvanishing locus. |
| Rank inputs to the proof | The declaration applies `mixedB9Statement_of_ranksAfterP7S6` and fills the remaining rank fields from the archived witness modules. |

Use the [targeted restore route](REPRODUCE.md#c-import-only-theorem-12) to
build the named declaration and run its
[Lean import example](../examples/consumer/ImportMixedH1053.lean).
The [Lean application over the rationals](../examples/consumer/ImportMixedB9Example.lean)
uses seven quadrics and six cubics, so the top degree is $7+2\cdot6=19$.
It supplies a finite list of seventeen offsets, two equal to 8 and
fifteen equal to 9, with $2\cdot9<19$. The conclusion is the fixed-base
Hilbert-sum formula for that list. See the
[application receipt](verification/theorem-1-2-reader-application-v1.json)
and the [verification matrix](VERIFICATION.md#evidence-theorem-12) for the
recorded commands and proof-export status.
## Reconstruct the complete proof export

The [complete restoration guide](REPRODUCE.md#reconstruct-the-complete-theorem-12-proof-export)
gives the exact archive parts, SHA-256 checks and reconstruction commands.
The restored Solution has the same exported theorem type and checked
definition dependencies. Its [restoration receipt](verification/theorem-1-2-v55-repaired-exports-v2.json)
records the two changed proof closures and their individual independent
kernel checks. Theorem 1.2 combines an exact exported-type, definition-dependency
and permitted-axiom comparison with independent Leck verification. Stock Leck
v0.5.0 establishes completion of 2,761,516 groups. The selected-group v0.5.6
build verifies the complementary 26,043 groups of the same ordered Solution.
The stock Linux Comparator is an additional reproduction route. The
[whole-export evidence](VERIFICATION.md#evidence-theorem-12) records the
complete partitioned kernel coverage and its scope.

The [result map](RESULTS.md) covers the other results and identifies their
evidence and availability.
