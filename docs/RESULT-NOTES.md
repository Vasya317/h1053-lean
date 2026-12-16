# Mathematical notes on the numbered results

The [paper-to-Lean map](RESULTS.md) gives the published statement on the
exact page of each edition and identifies the corresponding declarations.
These notes explain how the results fit together. Write $h_j=\dim A_j$ for
the Hilbert function of the base and $N$ for its top degree. A form of degree
$N-b$ acts from $A_{b-u}$ into the target layer $A_{N-u}$. Negative graded
pieces are zero throughout.

## Main formulas and example

### Theorem 1.1

Over a characteristic-zero field, fix a finite list $0\le b_j\le B$ with
$n>2B$. The quadratic formula uses the positive truncation of
$(1+t)^n(1-\sum_j t^{n-b_j})$. It holds for general late forms in the
squarefree quadratic base, and for jointly general defining quadrics and late
forms in the polynomial ring. The fixed-base argument uses subset-layer
estimates to control obstructions to maximal rank. A pure-power
specialization supplies the required rank minors for the jointly general
case. The [Lean guide](THEOREM-1.1.md) explains the two conclusion predicates
and the product-versus-sum identity after truncation.

### Theorem 1.2

For a fixed monomial base with defining degrees in $\{2,3\}$ in
characteristic zero, a fixed list with $0\le b_j\le B\le9$ and $N>2B$ gives
the positive truncation of $H_A(t)(1-\sum_j t^{N-b_j})$. Lefschetz maps and
direct or linear blocks cover the outer ranges. Other layers use dimension
estimates, shortening and explicit finite witnesses. The
[walkthrough](THEOREM-1.2.md) follows the common coefficient open and shows
how one replayed matrix leads to two surjective specializations.

### Example 1.3

Two general cubics in $k[x,y,z]/(x^2,y^2,z^3)$ span a two-dimensional
subspace in degree 3. The pairing with degree 1 gives a linear multiple
spanning degree 4. Thus the quotient has Hilbert series $1+3t+4t^2+t^3$.
The [explicit computation](TWO-CUBICS.md) exhibits the two ranks and
the different degree-3 dimension when the cubics coincide.

## Rank reduction and Lefschetz maps

### Lemma 3.1

For a standard graded Artinian base with one-dimensional top component and
$N>2B$, maximal rank of the combined multiplication map at each layer
gives the truncated Hilbert series. The graded ideal is exactly the image
of each layer map. Subtract rank from the target dimension and use generation
in degree one after the first vanishing. Over an infinite field, an
individual witness in each layer gives a common nonempty open by multiplying
the corresponding nonzero minors.

### Lemma 3.2

In a monomial complete intersection the product pairing between $A_s$ and
$A_{N-s}$, evaluated by extracting the top monomial coefficient, is perfect.
Each standard monomial has a unique complementary exponent vector. In those
dual bases the pairing matrix is a permutation matrix. This exchanges the
target dimension $h_{N-s}$ for $h_s$ and turns a surjectivity test into
injectivity of the transpose.

### Proposition 4.1

In a fixed layer let $H=h_u$, $M_j=h_{b_j-u}$ and $D=\sum_j M_j$. Suppose
each nonempty projective rank-$r$ locus for multiplication by $w\in A_u$
on the active source $A_{b_j-u}$ has dimension at most $Hr/M_j-1$ over the
algebraic closure. Then the generic rank is $\min(H,D)$. A fixed $w$ imposes
exactly the individual ranks as independent linear conditions on the form
coefficients by the socle pairing. Stratifying the resulting incidence and
counting its fibers turns the rank-locus estimates into the generic rank claim.

### Lemma 5.1

For $1\le a<s\le n$ and $a+s\le n$, averaging a mean-zero function on
$a$-subsets across the $a$-subsets of an $s$-subset contracts its squared
uniform norm by at most $a(n-s)/(s(n-a))$. The up and down operators on
subset indicators have commutator $(n-2i)\operatorname{Id}$ in degree $i$.
Decomposing into strings from vectors killed by the down operator gives
the averaging bound and injectivity of powers of $\sum x_i$ from $u$ to
$t$ for $u\le t\le n-u$ in characteristic zero.

### Lemma 6.1

In characteristic zero the same injectivity holds for arbitrary integral
defining degrees $d_i\ge2$: multiplication by
$(\sum x_i)^{t-u}:A_u\to A_t$ is injective for $u\le t\le N-u$.
The one-variable monomial bases form strings and their tensor product gives
the raising operator $\sum x_i$. Perfect pairing also gives the dual
surjectivity used to replace a block in Appendix A.1.

### Proposition 6.2

For quadratic and cubic monomial factors with $u\ge2$ and $N\ge2u+3$,
$m$ linear blocks and $p$ direct blocks have generic rank $\min(mn+p,h_u)$.
Row reduction on a proposed degree-one annihilator produces distinct leading
variables. Each forces a fixed maximal exponent in the leading term of any
element annihilated by that subspace. Counting those monomials controls
annihilator strata and supplies the estimate for the rank argument.

## Arbitrary defining degrees and coordinate shortening

### Theorem 6.3

With arbitrary $d_i\ge2$ in characteristic zero, $B\le4$ and $N>2B$,
the same series formula holds for every fixed offset list. It holds for
general late forms on the pure-power base and for jointly general defining
and late forms in the polynomial ring. Outside the active layers the map is
zero, at the first active layer the sources are direct, and near the socle a
Lefschetz block supplies surjectivity. The small-offset range leaves only
linear and direct blocks in the remaining layers. In the ambient polynomial
ring the pure-power specialization witnesses the rank conditions for the
joint conclusion.

### Lemma 6.4

Write $A=D[x]/(x^{c+1})$, $G=A/I$ for a homogeneous ideal $I$, and assume
$\dim A_a>0$. The kernel of $x:G_a\to G_{a+1}$ has dimension at least
$(\dim D_{a-c}/\dim A_a)\dim G_a$. Passing to leading monomials with $x$
last relates colon by $x$ to the initial ideal. Counting the portions of
surviving coordinate strings gives the bound.

### Lemma 6.5

For $C=A/(x^c)$, shortening one coordinate can only decrease the rank
of multiplication by a homogeneous element after normalization by source
dimension, when both sources have positive dimension. Multiplication by $x$
identifies $C$ with $xA$ up to degree shift. Apply Lemma 6.4 to the quotient by
the annihilator of the element to compare the lost rank with the lost source
dimension.

### Proposition 6.6

For $d_i\ge2$, $1\le a<u\le n$ and $u+a<N/2$, the inequality
$au/(n-u+1)+au/(n-a+1)+(a+1)/(n-a)<1$ guarantees generic maximal
rank in target layer $A_{N-u}$ for any fixed list with active source degrees
at most $a$. Multiplying a leading monomial by standard monomials outside
its support yields many independent products. The inequalities in both
source directions give the rank margins used in the incidence argument.

### Corollary 6.7

For $B\ge3$ and $n>(B^2+3B-1)/2$ in characteristic zero, arbitrary
$d_i\ge2$ and any fixed offsets up to $B$ give the series formula on the
monomial base and in the jointly general polynomial-ring setting. The
variable bound implies $N>2B$ and makes the coordinate-tail inequality
uniform in every remaining layer. The proof uses the direct and Lefschetz
layers first and then deforms the pure-power specialization.

## Shadows and rank strata

### Proposition 7.1

For an all-cubic monomial base with $p$ factors and $N=2p>2B$, take
$B/2<u<B$, $0\le a\le B-u$, and subspaces $U\subseteq A_a$,
$S\subseteq A_{N-u}$ with $UA_{N-u-a}\subseteq S$. For the normalized
dimensions $v=\dim U/h_a$ and $t=\dim S/h_u<1$, the bound is
$v\le Lt/(1-t+Lt)$ with $L=au/((p-a)(p-u))<1$. Choose exponent types
with their layer weights, then sample disjoint supports. The complement
transport bounds the shadow fraction of the leading monomials of $U$.

### Proposition 7.2

For $u+a\le N$ in a characteristic-zero monomial complete intersection,
let $H=h_u>M=h_a>0$. Assume a distribution on triples of standard monomials
of degrees $(u,a,N-u-a)$ with product the socle monomial. It has uniform
first two marginals, third atoms bounded by $\nu$, and centered conditional
averaging norm squared at most $L<1$. Set
$\eta_p=2\nu H/(1-L)$ and $\eta_d=2\nu M/(1-L)$.
If $\eta_d+\eta_p/(1-M/H)\le1$, every nonempty exact-rank $r$ projective
stratum for $w:A_a\to A_{u+a}$ has dimension at most $Hr/M-1$. The proof
combines partial codimension estimates from the transport in the two
directions to cover all possible ranks.

## Fixed cokernel

Fix a maximal-rank tuple in one layer on a standard graded Artinian
Gorenstein algebra over an infinite field. Write $K$ for its kernel,
$W\subseteq A_u$ for the orthogonal complement of its image, $r$ for its rank
and $H=h_u$. Put $t=\dim K$,
$V_W=\bigoplus_i\operatorname{Ann}(W)_{a_i}$ and $v=\dim V_W$,
where $a_i$ are the active source degrees. Here $\tau$ is the rank of restricting coefficient
variations that preserve the image to $K$.

### Lemma 8.1

The kernel lies in $\bigoplus_i\operatorname{Ann}(W)_{a_i}$ and
$\tau\le t(v-t)$. Linearizing the minors of order $r+1$ shows that all
coefficient variations take $K$ into the old image. Independent variation
of each block gives the annihilator claim. Along an image-preserving
variation the kernel still lies in the same annihilator space, while the
image of that space has dimension $v-t$ on the open of unchanged rank.
Linearizing this restricted pencil puts the variation of $K$ in
$T_f(V_W)$, a space of dimension $v-t$. For a
monomial complete intersection the shadow estimates also give
$v\le\sum_i\lfloor h_{a_i}r/H\rfloor$.

### Proposition 8.2

For a fixed $q\in K$ and homogeneous $h_j\in\operatorname{Ann}(W)$, the
map sending $z\in A_u$ to the tuple $(zq_i h_j)_{i,j}$ has rank at most
$\tau$. Multiplication by the $h_j$ kills the product subspaces used in
the definition of the variation rank. Using a basis of the whole
annihilator and all of $K\otimes A_u$ realizes equality by perfect pairing.
If $K=kq$, this gives $\tau=H-\dim\operatorname{Ann}(I(q))_u$ for
$I(q)=\sum_i q_i\operatorname{Ann}(W)$.

### Corollary 8.3

On the monomial base, let $K_i$ be the image of $K$ in $A_{a_i}$. If the
minimum rank $L_{a_i+a_j}$ of multiplication from $A_u$ by a nonzero
form of that degree exceeds $t(v-t)$, then $K_iK_j=0$, provided
$u+a_i+a_j\le N$. Applying Proposition 8.2 to a coordinate of a second
kernel vector bounds the rank of multiplication by the product. For
quadratic and cubic factors, put $R_d=N-d$ and
$P_d=\min(p,\lfloor R_d/2\rfloor)$, where $p$ counts cubic factors.
The minimum is the coefficient of $z^u$ in
$(1+z+z^2)^{P_d}(1+z)^{R_d-2P_d}$. A monomial leaving as many
capacity-two coordinates as possible attains it.

### Corollary 8.4

For a fixed kernel vector $q$ on a monomial base and $0\le d\le N-u$,
$\dim I(q)_d\le\lfloor t(v-t)h_d/H\rfloor$. The products of the
coordinates of $q$ with a homogeneous annihilator basis span $I(q)_d$.
Their joint multiplication has rank at most $\tau$. Perfect pairing
turns this rank into the dimension of a product space, and the monomial
shadow bound gives the stated dimension estimate. In particular the
component vanishes if the unfloored bound is below one.

## Fixed Gorenstein quotients

For the fixed-base criteria below, $A=R/I$ is a standard graded Artinian
Gorenstein quotient with socle degree $N$, with $R$ a polynomial ring.
The conclusion called the **fixed-base formula** is
$[H_A(t)\prod_j(1-t^{N-b_j})]_+$ for the prescribed late forms. When
$N>2B$ and $b_j\le B$, products of two late factors occur above degree $N$,
so the product and sum versions give the same positive truncation.

### Lemma 9.1

Over an infinite field with $N>2B$, suppose every product of two nonzero
homogeneous classes of total degree at most $B$ survives after scalar
extension to an algebraic closure. Then every fixed offset list up to $B$
has the fixed-base formula. Such products make the individual
multiplications injective within that window. Counting the independent
equations in the coefficients, using source or dual target lines, yields
maximal rank in each layer.

### Theorem 9.2

Over an infinite field with $N>2B$, suppose an ideal $J\subseteq I$ agrees
with $I$ through degree $B$ and $R/J$ becomes a domain over an algebraic
closure. Then every fixed offset list up to $B$ has the fixed-base formula.
Nonzero low-degree classes lift to nonzero classes in that domain. Their
product remains in the agreement window, so Lemma 9.1 applies.

### Corollary 9.3

In characteristic zero with $n\ge3$ and $d_i\ge2$, take a fixed list
$b_j<\min_i d_i$ and jointly general defining forms of degrees $d_i$
and late forms of degrees $N-b_j$. The series is the positive truncation
of the defining-degree complete-intersection series times the late product
factors. At the pure-power specialization there are no relations in the
early window. Theorem 9.2 gives simultaneous rank witnesses whose ambient
minors persist on a joint coefficient open.

### Theorem 9.4

For a fixed homogeneous regular sequence of length $n\ge3$ and minimum
degree $\delta\ge2$ over an infinite field, assume $N>2\delta$.
If $I_\delta$ over the algebraic closure contains no nonzero product of
two positive-degree forms, the fixed-base formula holds for offsets up to
$\delta$. There are no earlier relations. In degree $\delta$ the
product-avoidance condition keeps products of nonzero classes alive, giving
the hypothesis of Lemma 9.1.

### Theorem 9.5

Over an infinite field of any characteristic, let $n\ge3$,
$\delta\ge3$, $1\le r\le\delta-2$, $B=\delta+r$ and $N>2B$.
If the early ideal components are $I_j=f R_{j-\delta}$ for one nonzero
$f\in R_\delta$ through degree $B$, then every fixed offset list up to $B$
has the fixed-base formula. Divisors of $f$ bound the possible kernels in
the early multiplication maps. The resulting incidence counts yield
maximal rank up to the central surjective layer. The argument allows
reducible or non-squarefree $f$.

### Theorem 9.6

In characteristic zero, fix a nonempty list attaining $B$ with $N>2B$.
Write $\rho=\dim I_B$, $p_j=\dim R_j$,
$u_0=\lfloor B/2\rfloor$, and $D_u=\sum_{b_j\ge u}h_{b_j-u}$.
Assume $D_u\le h_u-\rho$ for $B/2<u\le B$ and
$p_{B-u_0}-\rho\ge h_{u_0}$. Then the fixed-base formula holds.
Lower ideal components embed in $I_B$ by multiplication by a monomial.
This bounds the rank loss on passing from polynomial multiplication to
the quotient. Incidence gives injectivity before the central layer and
the central dimension bound gives surjectivity there.

### Theorem 9.7

Over an infinite field of any characteristic, let $n\ge16$, $\delta\ge4$,
$B=\delta+2$, and $N>2B$. Assume $I_i=0$ below $\delta$ and
$\dim I_{\delta+j}=3\dim R_j$ for $0\le j\le2$. Every fixed offset list
up to $B$ has the fixed-base formula. Estimates on linear and quadratic
multiples of subspaces with independent leading monomials constrain the
bad strata without a regularity or generation hypothesis on the window.

### Theorem 9.8

Over an infinite field of any characteristic, let $n\ge21$, $\delta\ge5$,
$B=\delta+3$, and $N>2B$. Assume $I_i=0$ below $\delta$ and
$\dim I_{\delta+j}=3\dim R_j$ for $0\le j\le3$. Then the fixed-base
formula holds for every fixed offset list up to $B$. Lists ending at or
before $\delta+2$ use Theorem 9.7. For a list attaining $B$, the active
sources through the central layer still have polynomial-ring dimensions.
The proof uses the extra dimension data to bound the rank-loss strata
and obtain the first surjective layer. The early window need only have
the prescribed dimensions.

### Theorem 9.9

Over an infinite field of any characteristic, suppose the ideal agrees
through $B=\delta+r$ with the ideal of a regular sequence of $m\ge2$
forms of common degree $\delta$. Assume $r\ge1$, $\delta\ge r+2$,
$n\ge(2m-1)r+2m$, and $N>2B$. Every fixed offset list up to $B$ has the
fixed-base formula. Koszul exactness gives the early ideal dimensions
and controls the ambiguities in representing products by the generators.
This bounds the kernels needed for the rank argument.

### Theorem 9.10

Over an infinite field of any characteristic let $P\subset\mathbb P^{15}$
be a finite set of distinct rational points with fixed nonzero
representatives. Take the inverse system that is a sum of their
degree-$N$ divided powers with nonzero weights. Assume $N>14$, evaluation
in degree $N-7$ is onto, and the apolar quotient has
$(h_1,\ldots,h_6)=(16,136,816,3873,15456,53856)$. Then every fixed
offset list up to 7 has the fixed-base formula. A linear form nonzero at
all points propagates evaluation surjectivity. The multiplication blocks
become diagonal scalings of evaluation matrices, and matroid union and
intersection give the independent rows used in the rank bound.

### Theorem 9.11

In characteristic zero, fix a 21-variable Gorenstein base with
$N>18$, $I_j=0$ below degree 5 and
$(\dim I_5,\ldots,\dim I_8)=(3,63,693,5313)$. Fix one layer $N-u$ and
positive multiplicities $a,b$. Suppose the $b$ forms of degree $N-9$
alone have generic rank $r=\min(h_u,bh_{9-u})$ there. The joint rank
after adding $a$ forms of degree $N-8$ is
$\min(h_u,ah_{8-u}+bh_{9-u})$ on a nonempty open where the first rank is
also attained. The proof examines the new blocks modulo the first image.
Trivial and direct-block layers are immediate. For $u=5,6,7$, it counts
exceptional strata inside the dual kernel using the early ideal dimensions
and polynomial growth bounds. The stated conclusion concerns the chosen
layer.

### Corollary 9.12

For two bases satisfying the base hypotheses of Theorem 9.11, with the
same full Hilbert function and maximal first-group rank on both in the
same layer, apply Theorem 9.11 separately. The two combined rank formulas
have the same three Hilbert dimensions as inputs. Subtracting these equal
ranks from the common target dimension gives equal quotient dimensions
in that layer.
