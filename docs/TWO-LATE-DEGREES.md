# Two late degrees on a fixed Gorenstein base

[Theorem 9.11, v0.1.1 p. 68](https://zenodo.org/records/25277287/preview/H1053-v0.1.1.pdf?include_deleted=0#page=68)
· [v0.1.0 p. 66](https://zenodo.org/records/25042269/preview/manuscript.pdf?include_deleted=0#page=66)
· [Corollary 9.12, v0.1.1 p. 72](https://zenodo.org/records/25277287/preview/H1053-v0.1.1.pdf?include_deleted=0#page=72)
· [v0.1.0 p. 71](https://zenodo.org/records/25042269/preview/manuscript.pdf?include_deleted=0#page=71)

## What is assumed and what is determined

The paper fixes a standard graded Artinian Gorenstein quotient
$A=k[x_1,\ldots,x_{21}]/I$ over an infinite field of characteristic zero.
Its socle degree satisfies $N>18$. There are no relations in degrees below
5 and the dimensions of $I_5,I_6,I_7,I_8$ are $3,63,693,5313$.
Set $h_j=\dim A_j$ and use zero for graded pieces outside the range.

Fix positive integers $a,b$ and **one layer** $N-u$ with
$0\le u\le N$. Let $T$ be the multiplication map into that layer from the
$b$ forms of degree $N-9$. Their multipliers have degree $9-u$. The
hypothesis is that the generic rank of $T$ in this layer is
$r=\min(h_u,bh_{9-u})$. The theorem supplies a single nonempty open
in the product of the first group's and second group's coefficient spaces.
Throughout it, $T$ has rank $r$ and the map obtained by adding $a$ forms
of degree $N-8$ has rank $\min(h_u,bh_{9-u}+ah_{8-u})$.

Taking the codimension gives the quotient's coefficient
$\max(0,h_u-bh_{9-u}-ah_{8-u})$. The additional group has no separate
rank premise. The whole calculation and the rank assumption concern the
chosen layer.

## Why the first image is the right quotient

On the first group's rank open set put $C=A_{N-u}/\operatorname{im}T$.
The new contribution is exactly the image of
$A_{8-u}^{\oplus a}\to C$. Its maximal possible rank is
$\min(ah_{8-u},h_u-r)$. The proof constructs a point achieving that
rank while keeping the first group on its rank open.

For $0\le u\le4$, the source dimension of one first-group block is at
least the target dimension, so the premise gives $C=0$. At $u=8$ the new
blocks are freely chosen direct columns and can extend a basis of the
old image. At $u=9$ only the first group acts. For $u>9$ the source
degrees for both groups are negative.

### The three intermediate layers

For $u=5,6,7$, put $H=h_u$, $P=h_{8-u}$ and $Q=h_{9-u}$. If $bQ\ge H$,
the first group already surjects. When $bQ<H$, let $F$ and $G$ denote the
dual maps of the first and second groups. Perfect socle pairing identifies
$W=\ker F\subset A_u$ with $C^\vee$. The rank added by the second group
is the rank of $G|_W$. Append $t=\max(0,H-bQ-aP)$ general linear
functionals on $W$. An injective augmented map gives maximal rank for
$G|_W$: for $t=0$ it is already injective, and for $t>0$ the augmented
map is square and surjective onto the original $aP$ coordinates.

For a nonzero $w\in A_u$, write $v_j(w)$ for the rank of multiplication by
$w$ on $A_j$. At points in $\mathbf P(W)$ where $v_{8-u}=P$, the second
tuple and the auxiliary functionals impose $aP+t\ge\dim W$ independent
vanishing conditions. Their incidence with points of $\mathbf P(W)$
therefore has positive codimension. At exceptional points $v_{8-u}<P$,
the proof varies both coefficient tuples. A constant-rank stratum
$\Sigma\subset\mathbf P(A_u)$ is avoided when

$$
\dim\Sigma<bv_{9-u}(w)+av_{8-u}(w)+t.
$$

A kernel line for multiplication corresponds, after lifting, to a
factorization of a nonzero element of the early ideal. The finitely many
projective divisors of each prescribed degree give a stratum dimension
bound. The graded quotient $A/\operatorname{Ann}(w)$ has a perfect pairing
with top degree $N-u$. Its symmetric Hilbert function and Macaulay
growth give lower bounds on the ranks used in the inequality. The paper
checks the three sets of inequalities for $u=5,6,7$. A point off the bad
incidences gives one mixed minor of the required size. Its nonvanishing
open intersects the first-group open at that point, yielding the common
open for both ranks.

## Conditional numerical example

At $u=5$, $h_3=1771$ and $h_4=10626$ because $I_3=I_4=0$.
Moreover $h_5=\binom{25}{5}-3=53127$. With $b=4$, assume the first
group attains rank $4\cdot10626=42504$ in degree $N-5$. There are then
$53127-42504=10623$ dimensions left in $C$.

| Additional forms $a$ | New source dimension $1771a$ | Combined rank | Quotient dimension |
| ---: | ---: | ---: | ---: |
| 4 | 7084 | 49588 | 3539 |
| 5 | 8855 | 51359 | 1768 |
| 6 | 10626 | 53127 | 0 |

This evaluates the conditional conclusion for the prescribed Hilbert
function. The calculation takes the first-group rank as a hypothesis.
Run `python -B examples/worked_ranks.py` from the repository root to
reproduce the three rows using integer arithmetic. For Corollary 9.12
the same calculation applies to each of the two bases if both
first-group rank premises and equality of Hilbert functions hold.

## Where the propositions appear in Lean

| Role | Exact location |
| --- | --- |
| Base profile and socle premises | [`H1053TwoLateProfile`](lean-sources/PublicationFormalization/H1053/ConditionalTwoPairedManuscript.lean#L22) specifies homogeneity, the socle and dimensions of the ideal pieces. |
| Mixed rank and coefficient | [`h1053TwoLateManuscript_rank_coefficient_open`](lean-sources/PublicationFormalization/H1053/ConditionalTwoPairedManuscript.lean#L51) takes the first-group premise as `hsecond` and concludes mixed rank and quotient coefficient. |
| Both ranks on one open | [`h1053TwoLateManuscript_both_ranks_coefficient_open`](lean-sources/PublicationFormalization/H1053/ConditionalTwoSharedOpenR5.lean#L120) takes the same premise as `hfirst`. It matches the coefficient coordinates and intersects the appropriate two nonvanishing loci. |
| Two fixed bases | [`h1053TwoLatePairedManuscript`](lean-sources/PublicationFormalization/H1053/ConditionalTwoPairedManuscript.lean#L70) takes equality of the full Hilbert functions as `hHilbert` and takes a first-group rank premise on each base. |

The Lean sources let `s` denote $N$ and the notation `q(J,u)` denote
the degree-$u$ quotient dimension. In the paper's Gorenstein setting it
equals the dimension in degree $N-u$. The expression
`h1053LateGroupWidth J 9 u` uses degree $9-u$ when $u\le9$ and zero
otherwise. The label `hsecond` in the mixed-rank declaration refers to
the group indexed second in the formal family, namely the paper's
first-stage group of degree $N-9$. The archived signatures above use
the premises displayed in their source files. This guide applies them
under the assumptions of the published paper.

## Corollary 9.12: compare two bases

Choose two fixed bases with the required profiles and the same full
Hilbert function. Assume the first group has maximal rank in the chosen
layer on each base. Apply Theorem 9.11 separately. Equality of Hilbert
functions identifies $h_u$, $h_{9-u}$ and $h_{8-u}$ for the two bases,
so both mixed ranks and quotient dimensions are equal. Each base has
its own coefficient space and open locus.

Use the [paper-to-Lean map](RESULTS.md) for all coordinates and the
[archive restore route](REPRODUCE.md) for the corresponding dependencies.

## Apply the conditional result in Lean

The [Lean application](../examples/consumer/ImportTwoLateDegrees.lean)
supplies a profile with socle degree 19 and passes the degree-10 group's
rank premise explicitly. The conclusion records both ranks and the
quotient dimension in degree 14 on the same open.

From the repository root, restore the pinned archive and build the two
named Theorem 9.11 declarations and their dependencies:

```sh
python -B scripts/restore.py .restore/h1053 --lean
python -B scripts/verify.py --full-project .restore/h1053/lean --bootstrap --result "Theorem 9.11"
cd .restore/h1053/lean
lake env lean ../../../examples/consumer/ImportTwoLateDegrees.lean
```

The [local application receipt](verification/reader-applications-v1.json)
records the check of the application with retained Lean objects.
