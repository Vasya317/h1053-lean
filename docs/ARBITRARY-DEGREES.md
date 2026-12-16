# Arbitrary defining degrees: Theorem 6.3 and Corollary 6.7

[Theorem 6.3, v0.1.1 p. 24](https://zenodo.org/records/25277287/preview/H1053-v0.1.1.pdf?include_deleted=0#page=24)
· [v0.1.0 p. 22](https://zenodo.org/records/25042269/preview/manuscript.pdf?include_deleted=0#page=22)
· [Corollary 6.7, v0.1.1 p. 32](https://zenodo.org/records/25277287/preview/H1053-v0.1.1.pdf?include_deleted=0#page=32)
· [v0.1.0 p. 31](https://zenodo.org/records/25042269/preview/manuscript.pdf?include_deleted=0#page=31)

Let $k$ have characteristic zero and set
$A=k[x_1,\ldots,x_n]/(x_1^{d_1},\ldots,x_n^{d_n})$ for integers $d_i\ge2$.
Write $N=\sum_i(d_i-1)$ and fix a finite list $0\le b_j\le B$, allowing
repetition or the empty list. The late degrees are $N-b_j$. Each result
gives two coefficient opens. The first is for jointly general late forms
in the fixed monomial algebra. The second is for defining and late forms
chosen jointly generally in the polynomial ring. On either open the
quotient has Hilbert series

$$
\left[\prod_i(1+t+\cdots+t^{d_i-1})
\left(1-\sum_j t^{N-b_j}\right)\right]_+ .
$$

The bracket keeps terms before the first nonpositive coefficient.

## Compare the two sufficient conditions

**Theorem 6.3** assumes $B\le4$ and $N>2B$. It puts no upper bound on
individual defining degrees. **Corollary 6.7** assumes $B\ge3$ and
$n>(B^2+3B-1)/2$. Its bound on $n$ implies $N>2B$, since every capacity
$d_i-1$ is at least one.

In the following examples every defining degree is 4, so $N=3n$. One may
take a list consisting of two offsets $(B,B-1)$.

| Variables $n$ | Offset bound $B$ | $N$ | Theorem 6.3 | Corollary 6.7 |
| ---: | ---: | ---: | --- | --- |
| 3 | 4 | 9 | Applies: $9>8$ | The bound requires $n>13.5$ |
| 14 | 4 | 42 | Applies | Applies: $14>13.5$ |
| 19 | 5 | 57 | The bound requires $B\le4$ | The bound requires $n>19.5$ |
| 20 | 5 | 60 | The bound requires $B\le4$ | Applies: $20>19.5$ |

The row with $n=19$ falls outside both sufficient criteria. These two
results provide no conclusion for that parameter choice.

## Replay the worked cases

From the repository root, run `python -B examples/worked_ranks.py` with
Python 3.11 or later. The script uses the standard library.

**Theorem 6.3.** In $\mathbb Q[x,y,z]/(x^4,y^4,z^4)$ take
$f=(x+y+z)^5$ and $g=x^3y^3$. Their degrees are 5 and 6, so
$N=9$ and the offsets are 4 and 3. In each target degree the script
forms columns from the monomial multiples of $f$ and $g$, and rows
from the surviving monomials. Each matrix has integer entries.

| Degree | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Base dimension | 1 | 3 | 6 | 10 | 12 | 12 | 10 | 6 | 3 | 1 |
| Matrix rank over $\mathbb F_{101}$ | 0 | 0 | 0 | 0 | 0 | 1 | 4 | 6 | 3 | 1 |
| Quotient dimension over $\mathbb Q$ | 1 | 3 | 6 | 10 | 12 | 11 | 6 | 0 | 0 | 0 |

Every reported rank is the smaller matrix dimension. A corresponding
minor is nonzero modulo 101, hence its integer determinant is nonzero.
The same matrices have maximal rank over $\mathbb Q$, so the last
row follows by subtracting ranks from the base dimensions. This
replay verifies an explicit specialization in the width-four range.

**Corollary 6.7.** With 20 quartic defining degrees and offsets 5 and 4,
the script expands $(1+t+t^2+t^3)^{20}(1-t^{55}-t^{56})$ with exact
integer coefficients. Degrees 55 through 58 give
$42103,8814,1310,-1540$, so the positive truncation ends in degree 57.
Corollary 6.7 gives this Hilbert series for the stated generality
hypotheses. The numerical replay checks the strict threshold and
coefficients of the expression.

## Why the width-four result works

Put $B_0=\max_j b_j$ for a nonempty list and examine degree $N-u$.
The source of the $j$th multiplication block is $A_{b_j-u}$.
For $u>B_0$ all sources vanish. At $u=B_0$ the active sources are copies
of $k$. For $2u\le B_0$ the offset-$B_0$ block can be specialized to a
power of $L=\sum_i x_i$. The transpose under the perfect socle pairing
is injective by Lemma 6.1, so that one block supplies surjectivity.
After these cases, $B_0=3$ leaves $u=2$ and $B_0=4$ leaves $u=3$.
Both have only linear and direct blocks.

To bound the bad locus, take a nonzero dual vector $w\in A_u$ and let
$U=\operatorname{Ann}(w)_1$ have dimension $d$. For $m$ linear blocks
and $p$ direct blocks, orthogonality to $w$ imposes $m(n-d)+p$ linear
conditions on the coefficients. To bound the dimensions of the strata
where $d>0$, put a basis for $U$ in row echelon form. Each pivot variable
must be saturated in the leading monomial of an element annihilated by
$U$. Saturation uses its full capacity $d_i-1$, so total degree $u$ sharply
restricts the possible pivots. The proof counts those monomials in degrees
two and three and uses the resulting strict incidence inequalities. The
surjectivity estimates also handle smaller lists. Add direct columns to
make the matrix square, specialize it to a surjective matrix, and remove
the additional columns. The remaining columns are independent. Maximal-rank
minors over all layers then give the common coefficient open.

## Why the variable bound works

In the remaining layers after the zero, direct and Lefschetz cases, put
$a=B_0-u$. Then $1\le a<u$ and $a+u=B_0<N/2$. Proposition 6.6
requires

$$
\frac{au}{n-u+1}+\frac{au}{n-a+1}+\frac{a+1}{n-a}<1 .
$$

All three denominators are at least $n-B_0+1$. The sum is bounded by
$(2au+a+1)/(n-B_0+1)$. Now $2au\le B_0^2/2$ and
$a\le(B_0-1)/2$ imply
$B_0+2au+a\le(B_0^2+3B_0-1)/2\le(B^2+3B-1)/2<n$.
Thus the upper bound is strictly below one. This handles all remaining
layers and Lemma 3.1 turns their ranks into the stated series.

## Why the same formula holds for jointly general defining forms

The regular-sequence locus of the defining forms is nonempty because it
contains the pure powers. The base Hilbert function is constant there.
In each degree the combined matrix in the ambient polynomial ring contains
the defining-form blocks and the late-form blocks. Its image dimension
is the base ideal dimension plus the rank of the late map in the quotient.
At the pure-power point, suitable late forms attain maximal rank in every
layer. The ambient minors that are nonzero there remain nonzero on an
open, which can be intersected with the regular-sequence locus. This yields
the second conclusion with both families in one coefficient space.

## Find the hypotheses in Lean

The [Theorem 6.3 Lean application](../examples/consumer/ImportWidthFour.lean)
passes the caps $(3,3,3)$, offsets $(4,3)$, and the bound $8<9$ over the
rationals. It obtains the formula for the fixed base and the regularity
and equivalent product formula on the jointly general coefficient open.
Run it with `lake -d examples/consumer build ImportWidthFour`.

The [Corollary 6.7 Lean application](../examples/consumer/ImportVariableBound.lean)
supplies the twenty-variable inequality over the rationals and obtains
both the fixed-base and jointly general conclusions. It also checks the
arithmetic failure at nineteen variables. Run it from the repository root
with the pinned dependencies in place:

```sh
lake -d examples/consumer build ImportVariableBound
```

| Meaning | Theorem 6.3 | Corollary 6.7 |
| --- | --- | --- |
| Exact declaration | [`h1053SmallGeneralFactors_manuscript`](lean-sources/PublicationFormalization/H1053/SmallGeneralFactorsManuscript.lean#L13) | [`h1053MonomialVariableB_T1`](lean-sources/PublicationFormalization/H1053/MonomialVariableB.lean#L21) |
| Capacity list | `cs` records $d_i-1$, `hcs` gives positive capacities, and `cs.sum` is $N$ | Same representation with positivity in `hc` |
| Width and offsets | `hB : B ≤ 4`, `hN : 2 * B < cs.sum`, and `hb` | `hB : 3 ≤ B`, `hb`, and `hn : B^2 + 3*B < 2*cs.length + 1` |
| Two conclusions | `F06MixedHilbertSumFormula` and an expanded jointly general coefficient predicate | The same fixed-base sum formula and `F06JointRegularHilbertFormula`, which uses the equal positive truncation of the product form |

In the last column, multiplying the paper's variable bound by two and
adding one gives exactly Lean's `hn`. The proof deduces the socle
inequality using `length_le_socle`. Both declarations are archived results.
The source links show their exact statements. To import either declaration
use the [restored proof project](REPRODUCE.md).
