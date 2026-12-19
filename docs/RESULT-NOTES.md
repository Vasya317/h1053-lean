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

[Both manuscript editions and Lean](RESULTS.md#result-theorem-11) · [Verification evidence](VERIFICATION.md#evidence-theorem-11)

### Theorem 1.2

For a fixed monomial base with defining degrees in $\{2,3\}$ in
characteristic zero, a fixed list with $0\le b_j\le B\le9$ and $N>2B$ gives
the positive truncation of $H_A(t)(1-\sum_j t^{N-b_j})$. Lefschetz maps and
direct or linear blocks cover the outer ranges. Other layers use dimension
estimates, shortening and explicit finite witnesses. The
[walkthrough](THEOREM-1.2.md) follows the common coefficient open and shows
how one replayed matrix leads to two surjective specializations.

[Both manuscript editions and Lean](RESULTS.md#result-theorem-12) · [Verification evidence](VERIFICATION.md#evidence-theorem-12)

### Example 1.3

Two general cubics in $k[x,y,z]/(x^2,y^2,z^3)$ span a two-dimensional
subspace in degree 3. The pairing with degree 1 gives a linear multiple
spanning degree 4. Thus the quotient has Hilbert series $1+3t+4t^2+t^3$.
The [explicit computation](TWO-CUBICS.md) exhibits the two ranks and
the different degree-3 dimension when the cubics coincide.
The [Lean example](../PublicationFormalization/H1053/SmallMixedExampleManuscriptR3.lean#L64)
gives the series on a coefficient open. The
[perfect-pairing declaration](../PublicationFormalization/H1053/MonomialPerfectPairingManuscript.lean#L10)
also appears under Lemma 3.2 and is counted once in the declaration total.

[Both manuscript editions and Lean](RESULTS.md#result-example-13) · [Verification evidence](VERIFICATION.md#evidence-example-13)

## Rank reduction and Lefschetz maps

### Lemma 3.1

For a standard graded Artinian base with one-dimensional top component and
$N>2B$, maximal rank of the combined multiplication map at each layer
gives the truncated Hilbert series. The graded ideal is exactly the image
of each layer map. Set $D_s=\sum_j h_{s-e_j}$. Rank equals
$\min(h_s,D_s)$, so the quotient dimension is $\max(h_s-D_s,0)$.
The formal series has coefficient $h_s-D_s$. An empty list leaves $A$
itself. For a nonempty list the coefficient in top degree is nonpositive
because $h_N=1$ and every $h_{b_j}\ge1$. At the first nonpositive coefficient
the quotient component vanishes. Its generation in degree one forces every
later component to vanish even if a later formal coefficient is positive.
In [the two-cubics example](TWO-CUBICS.md) this happens in degree four.

Over an infinite field, choose a nonzero maximal minor for each layer with
positive predicted rank. Regard them all as polynomials in the same
coefficients of the late forms. The product is nonzero and has a nonzero
evaluation, yielding one coefficient open for every layer.

The four Lean declarations identify distinct steps of this argument.

| Declaration | Role in Lemma 3.1 |
|---|---|
| [`h1053LateGradedLayerMap_range`](../PublicationFormalization/H1053/GradedRankToHilbert.lean#L36) | Identifies the range of the layer map with the degree-$s$ subspace of the ideal of late generators. The map uses only the indices with $e_i\le s$. |
| [`h1053HilbertSeries_from_gradedRanks`](../PublicationFormalization/H1053/GradedRankToHilbert.lean#L136) | Takes the ranks of one tuple through $N$, the degree-one generation condition, vanishing above $N$, and the base coefficients. It returns the positive-truncation formula for every actual quotient dimension. |
| [`h1053LateGraded_commonOpen`](lean-sources/PublicationFormalization/H1053/GradedRankOpen.lean#L110) | Takes one rank witness for each layer over an infinite field and produces a single nonempty principal open of coefficient tuples satisfying all those ranks. |
| [`h1053HilbertSeries_on_commonRankOpen`](lean-sources/PublicationFormalization/H1053/GradedRankOpen.lean#L151) | Combines the common open with the rank-to-series conclusion. Each coefficient tuple on that open has the prescribed quotient dimensions. |

In the two-cubics example, let `a, c` be the coefficients of `xz², yz²`
in the first cubic and `b, d` the coefficients of the same monomials in the
second. The selected degree-three minor is `ad-bc`. In degree four,
multiplying the first cubic by `y` gives coefficient `a` at `xyz²`.
The common rank-open polynomial `a(ad-bc)` evaluates to 1 at the two
displayed cubics. The ranks are 2 and 1 in those degrees. The quotient has
dimensions `(1,3,4,1,0)` through degree four. These minors and dimensions
are recorded in the [arithmetic replay](verification/other-reader-results-v2.json).

[Both manuscript editions and Lean](RESULTS.md#result-lemma-31) · [Verification evidence](VERIFICATION.md#evidence-lemma-31)

### Lemma 3.2

In a monomial complete intersection the product pairing between $A_s$ and
$A_{N-s}$, evaluated by extracting the top monomial coefficient, is perfect.
Each standard monomial has a unique complementary exponent vector. In those
dual bases the pairing matrix is a permutation matrix. This exchanges the
target dimension $h_{N-s}$ for $h_s$ and turns a surjectivity test into
injectivity of the transpose. For example, with $x^2=y^2=z^3=0$, the
basis $(xyz,xz^2,yz^2)$ in degree three pairs with $(z,y,x)$ in degree
one, in that order. Associativity gives
$\tau((fq)w)=\tau(q(fw))$, so the transpose of multiplication by $f$
is multiplication by the same element on the complementary layers.

The [Lean reader application](verification/squarefree-pairing-application-v1.json)
uses the declaration shared with Example 1.3. In the three-variable
squarefree quotient, a linear form whose products with all quadratics have
zero top coefficient is zero.

[Both manuscript editions and Lean](RESULTS.md#result-lemma-32) · [Verification evidence](VERIFICATION.md#evidence-lemma-32)

### Proposition 4.1

In a fixed layer let $H=h_u$, $M_j=h_{b_j-u}$ and $D=\sum_j M_j$. Suppose
each nonempty projective rank-$r$ locus for multiplication by $w\in A_u$
on the active source $A_{b_j-u}$ has dimension at most $Hr/M_j-1$ over the
algebraic closure. Then the generic rank is $\min(H,D)$. A fixed $w$ imposes
exactly the individual ranks as independent linear conditions on the form
coefficients by the socle pairing. A linear functional on
$wA_{b_j-u}$ extends to $A_{b_j}$, so the restriction really has
codimension $r_j$. On a common rank stratum put
$c=\min_j Hr_j/M_j$. Its dimension is at most $c-1$ and the coefficient
fibers have codimension $\sum_j r_j\ge cD/H$. If $D\ge H$, the union
over the finitely many rank vectors has dimension below that of the
coefficient space. Outside its closure no projective dual line kills
the image, giving surjectivity.

If $D<H$, add $H-D$ direct columns with source $A_0$. Multiplication by
a nonzero $w$ has rank one on $A_0$, so these added blocks satisfy the
same hypothesis. The resulting square matrix is invertible somewhere.
At that specialization its original $D$ columns are independent, which
gives the injectivity minor for the original list. These minors supply
the hypotheses of [Lemma 3.1](#lemma-31).

[Both manuscript editions and Lean](RESULTS.md#result-proposition-41) · [Verification evidence](VERIFICATION.md#evidence-proposition-41)

### Lemma 5.1

For $1\le a<s\le n$ and $a+s\le n$, averaging a mean-zero function on
$a$-subsets across the $a$-subsets of an $s$-subset contracts its squared
uniform norm by at most $a(n-s)/(s(n-a))$. The up and down operators on
subset indicators have commutator $(n-2i)\operatorname{Id}$ in degree $i$.
Decomposing into strings from vectors killed by the down operator gives
the averaging bound and injectivity of powers of $\sum x_i$ from $u$ to
$t$ for $u\le t\le n-u$ in characteristic zero. In a chain generated
by $v\in\ker D$ in degree $j$, the commutator gives
$DU^r v=r(n-2j-r+1)U^{r-1}v$. The chain starts at $j$, ends at
$n-j$, and has no zero map between consecutive degrees in that range.
This proves injectivity from $u$ to $t$ over the reals. The up operator
has integer entries, so a nonzero maximal minor stays nonzero in
characteristic zero.

On that chain, averaging from degree $i$ to $i+1$ divides the up matrix
by $i+1$. Converting the counting norm to the probability norm gives
the squared multiplier
$\frac{(i+1-j)(n-i-j)}{(i+1)(n-i)}$. Mean zero removes the constant
chain $j=0$. Among the remaining chains the largest factor occurs at
$j=1$. The product of its factors from $a$ to $s$ telescopes to the
stated bound. This controls centered indicators in the
[quadratic argument](THEOREM-1.1.md).

[Both manuscript editions and Lean](RESULTS.md#result-lemma-51) · [Verification evidence](VERIFICATION.md#evidence-lemma-51)

### Lemma 6.1

In characteristic zero the same injectivity holds for arbitrary integral
defining degrees $d_i\ge2$: multiplication by
$(\sum x_i)^{t-u}:A_u\to A_t$ is injective for $u\le t\le N-u$.
The one-variable monomial bases form strings and their tensor product gives
the raising operator $\sum x_i$. In the factor of capacity $c_i=d_i-1$,
give the basis an inner product in which squared norms satisfy
$\|x_i^{j+1}\|^2=(j+1)(c_i-j)\|x_i^j\|^2$. The adjoint lowers $x_i^j$
with coefficient $j(c_i-j+1)$. Their commutator in degree $j$ is
$c_i-2j$. Distinct factors commute, so in the tensor product the
commutator is $N-2j$ in total degree $j$. The argument of
[Lemma 5.1](#lemma-51) then gives strings from $j$ to $N-j$. The integer
matrix of multiplication gives the same injectivity in any characteristic
zero field. Perfect pairing also gives the dual surjectivity used to
[replace a block in Appendix A.1](THEOREM-1.2.md#how-one-witness-covers-two-lists).

The [Lean reader application](verification/squarefree-lefschetz-application-v1.json)
uses degrees one and four at the boundary $u+t=N=5$. In the five-variable
squarefree quotient over $\mathbb Q$, it proves that multiplying a nonzero
linear form by the cube of the sum of the variables gives a nonzero quartic.

[Both manuscript editions and Lean](RESULTS.md#result-lemma-61) · [Verification evidence](VERIFICATION.md#evidence-lemma-61)

### Proposition 6.2

For quadratic and cubic monomial factors with $u\ge2$ and $N\ge2u+3$,
$m$ linear blocks and $p$ direct blocks have generic rank $\min(mn+p,h_u)$.
Row reduction on a proposed degree-one annihilator produces distinct leading
variables. Each forces a fixed maximal exponent in the leading term of any
element annihilated by that subspace. Counting those monomials controls
annihilator strata and supplies the estimate for the rank argument.

For an annihilator of dimension $d$, the possible leading monomials
have maximal exponent in $d$ chosen coordinates. If $T_d$ is the
maximum number of such monomials, the annihilator-plane incidence
bounds the rank stratum by $d(n-d)+T_d-1$. Coefficient comparison in
the remaining factors gives
$T_d\le H\binom{n-d}{u-d}/\binom{n}{u}$, where $H=h_u$.
For $n\ge10$ the socle inequality supplies a uniform strict
dimension margin. For $4\le n\le9$ the paper evaluates the
integer margin on each admissible profile. The smallest margins are
$2,6,16,35,72,126$ in order of increasing $n$.
The [arithmetic replay](../examples/worked_ranks.py) reproduces all 358 cases.

When $mn+p\ge H$, the linear and direct blocks impose
$m(n-d)+p\ge H(n-d)/n$ conditions, which exceeds the incidence
dimension for $d>0$. At $d=0$ the condition count is already at
least $H$. This supplies surjectivity. When $mn+p<H$, use the square
completion of [Proposition 4.1](#proposition-41) to obtain the
injectivity minor.

[Both manuscript editions and Lean](RESULTS.md#result-proposition-62) · [Verification evidence](VERIFICATION.md#evidence-proposition-62)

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

[Both manuscript editions and Lean](RESULTS.md#result-theorem-63) · [Verification evidence](VERIFICATION.md#evidence-theorem-63)

### Lemma 6.4

Let $D$ be a tensor product over the field of truncated polynomial algebras
in the remaining variables, and let $c\ge1$. Write $A=D[x]/(x^{c+1})$ and
$G=A/I$ for a homogeneous ideal $I$. Assume $\dim A_a>0$. The kernel of $x:G_a\to G_{a+1}$ has dimension at least
$(\dim D_{a-c}/\dim A_a)\dim G_a$. Passing to leading monomials with $x$
last relates colon by $x$ to the initial ideal. Counting the portions of
surviving coordinate strings gives the bound. Indeed, if $xm$ is an
initial monomial, a homogeneous polynomial with that leading monomial
has every term divisible by $x$. A smaller exponent of the last variable
would put a term ahead of $xm$. Dividing proves
$\operatorname{in}(J:x)=\operatorname{in}(J):x$ for the homogeneous lift
$J$ of $I$ and preserves the kernel dimension.

Put $H_i=\dim D_{a-i}$ and let $\alpha_i$ be the surviving fraction
with exponent $i$. Normalized matching on the remaining factors makes
$H_i(\alpha_i-\alpha_{i+1})_+$ a lower bound for the kernel contribution
in slice $i<c$. Every surviving monomial of exponent $c$ is killed.
For a threshold set of the fractions, each maximal interval $[l,r]$
contributes $H_r$. Log-concavity bounds
$H_c\sum_{i=l}^{r} H_i$ by $H_r\sum_{i=0}^{c}H_i$. Integrating the
threshold sets gives the inequality for all fractions. The bound is
automatic when the last slice has size zero.

[Both manuscript editions and Lean](RESULTS.md#result-lemma-64) · [Verification evidence](VERIFICATION.md#evidence-lemma-64)

### Lemma 6.5

For $C=A/(x^c)$, shortening one coordinate can only decrease the rank
of multiplication by a homogeneous element after normalization by source
dimension, when both sources have positive dimension. Multiplication by $x$
identifies $C$ with $xA$ up to degree shift. Apply Lemma 6.4 to the quotient by
the annihilator of the element to compare the lost rank with the lost source
dimension. More explicitly, set $H=\dim A_a$, $H_c=\dim D_{a-c}$ and
$r=\dim(A/\operatorname{Ann}(w))_a$. From the degree shift the new
source has dimension $H-H_c$, and the new rank is $r-t$ for $t$ the
kernel dimension of $x$ on that quotient layer. Lemma 6.4 gives
$Ht\ge H_cr$, hence $H(r-t)\le(H-H_c)r$. Division uses exactly the two
source-positivity hypotheses.

[Both manuscript editions and Lean](RESULTS.md#result-lemma-65) · [Verification evidence](VERIFICATION.md#evidence-lemma-65)

### Proposition 6.6

For $d_i\ge2$, $1\le a<u\le n$ and $u+a<N/2$, the inequality
$au/(n-u+1)+au/(n-a+1)+(a+1)/(n-a)<1$ guarantees generic maximal
rank in target layer $A_{N-u}$ for any fixed list with active source degrees
at most $a$. Multiplying a leading monomial by standard monomials outside
its support yields many independent products. The inequalities in both
source directions give the rank margins used in the incidence argument.

To count the products, join a degree-$(j-1)$ monomial to each variable
outside its support. The resulting degree-$j$ monomial survives, since
all capacities are positive. Each image has at most $j$ preimages.
Thus $jh_j\ge(n-j+1)h_{j-1}$. Division by a specified variable bounds the
fraction of degree-$j$ monomials containing it by $j/(n-j+1)$.
The union bound now gives normalized rank at least
$\alpha=1-ua/(n-a+1)$ for multiplication by $w\in A_u$ from every
active source. In the reverse direction multiplication by a nonzero
source element has rank at least $L=H(1-au/(n-u+1))$, where $H=h_u$.

A projective kernel line for a source of degree $j$ has at most $h_j-1$
parameters. For each such line, the reverse rank bound gives a fiber of
dimension at most $H-L-1$. The hypothesis gives $h_j\le h_a$ and
$h_a/H\le(a+1)/(n-a)$. In consequence the exceptional locus has
dimension at most $h_a-1+H-L-1$. When $D\ge H$, the displayed
inequality implies $\alpha D>H-L+h_a$. Off the exceptional locus all
$D$ conditions are independent. The resulting incidence gives a
surjectivity minor, and square completion handles $D<H$. This is
the bound made uniform in [Corollary 6.7](#corollary-67).

[Both manuscript editions and Lean](RESULTS.md#result-proposition-66) · [Verification evidence](VERIFICATION.md#evidence-proposition-66)

### Corollary 6.7

For $B\ge3$ and $n>(B^2+3B-1)/2$ in characteristic zero, arbitrary
$d_i\ge2$ and any fixed offsets up to $B$ give the series formula on the
monomial base and in the jointly general polynomial-ring setting. The
variable bound implies $N>2B$ and makes the coordinate-tail inequality
uniform in every remaining layer. The proof uses the direct and Lefschetz
layers first and then deforms the pure-power specialization.

For `B = 5` and `n = 19`, the published bound compares 40 with 39 and
rejects the case. Replacing `2n+1` by `2n+3` compares 40 with 41 and
admits it. The [arithmetic replay](verification/other-reader-results-v2.json)
checks both inequalities. The [Lean boundary test](../scripts/check-variable-bound-type-v2.lean)
checks the same separation against the archived theorem type.

[Both manuscript editions and Lean](RESULTS.md#result-corollary-67) · [Verification evidence](VERIFICATION.md#evidence-corollary-67)

## Shadows and rank strata

### Proposition 7.1

For an all-cubic monomial base with $p$ factors and $N=2p>2B$, take
$B/2<u<B$, $0\le a\le B-u$, and subspaces $U\subseteq A_a$,
$S\subseteq A_{N-u}$ with $UA_{N-u-a}\subseteq S$. For the normalized
dimensions $v=\dim U/h_a$ and $t=\dim S/h_u<1$, the bound is
$v\le Lt/(1-t+Lt)$ with $L=au/((p-a)(p-u))<1$. Choose exponent types
with their layer weights, then sample disjoint supports. The complement
transport bounds the shadow fraction of the leading monomials of $U$.

The two support sizes are at most $a$ and $u$. Conditional on their
types, averaging over compatible supports satisfies the squared
contraction bound of [Lemma 5.1](#lemma-51) with $p$ variables.
If the smaller averaging direction is the reverse one, take its adjoint.
Both directions have squared norm at most $L$. Independence of the types
kills the covariance of their type means. This extends the estimate
to the whole coupling. The complement of the sampled degree-$u$
monomial contains the sampled degree-$a$ monomial, so membership in
the initial space of $U$ implies membership of the complement in the
initial space of $S$. The covariance of these indicators is $v(1-t)$.
The contraction bounds its square by $Lv(1-v)t(1-t)$, which yields
$v(1-t+Lt)\le Lt$ for $v>0$ and $t<1$. If $a=0$, a nonzero $U$ would
span the whole target by multiplication, so $t<1$ forces $U=0$.

[Both manuscript editions and Lean](RESULTS.md#result-proposition-71) · [Verification evidence](VERIFICATION.md#evidence-proposition-71)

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

The direct estimate applies to a stratum of source vectors $q$ of rank
$s$ when $(H-s)/H\ge\eta_p$. The reverse estimate applies directly to
the target stratum when $(M-r)/M\ge\eta_d$. For a remaining target
stratum put $\theta=(M-r)/M$. The incidence $qw=0$ over it has
projective kernel fibers of dimension $M\theta-1$. The direct estimate
shows that the loci with $s<H\theta$ have smaller dimension than that
fiber. Their complement still has the full fiber dimension. On that
complement a direct-range source stratum bounds the pair dimension by
$(Ms/H-1)+(H-s-1)\le H-(H-M)\theta-2$. Outside the direct range the
ambient dimension bound gives $M+H\eta_p-2$, which is no larger by
the numerical hypothesis. Subtract the kernel fiber dimension to
obtain $Hr/M-1$. The full-rank stratum uses the ambient dimension
bound. The proof requires the stated coupling for the chosen layers.

[Both manuscript editions and Lean](RESULTS.md#result-proposition-72) · [Verification evidence](VERIFICATION.md#evidence-proposition-72)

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

The linearization can be read in bases adapted to $T_f$. With an identity
block of size $r$, the coefficient of $\lambda$ in each bordered minor
of $T_f+\lambda T_g$ is a kernel-to-cokernel entry of $T_g$. Since the
rank stays at most $r$, this coefficient vanishes. Pairing with $W$ and
varying just block $i$ gives $q_iw=0$ for every $q\in K$ and $w\in W$.
For directions preserving the image, the original rank is attained on
an open subset of the parameter line. The same calculation on $V_W$
uses rank $v-t$ there. It forces the image of the variation to have
dimension at most $\dim \operatorname{Hom}(K,T_f(V_W))=t(v-t)$, also
when $v=t$ and all restricted maps vanish.

For the monomial bound, leading monomials of $W$ occupy a fraction
$(H-r)/H$ of degree $u$. Normalized matching gives at least that
fraction of degree $N-a_i$ in their upper shadow. Products from $W$
with these distinct leading terms are independent. Their orthogonal
complement is the degree-$a_i$ annihilator of $W$. Perfect pairing
therefore gives the displayed upper bound one source block at a time.

[Both manuscript editions and Lean](RESULTS.md#result-lemma-81) · [Verification evidence](VERIFICATION.md#evidence-lemma-81)

### Proposition 8.2

For a fixed $q\in K$ and homogeneous $h_j\in\operatorname{Ann}(W)$, the
map sending $z\in A_u$ to the tuple $(zq_i h_j)_{i,j}$ has rank at most
$\tau$. Multiplication by the $h_j$ kills the product subspaces used in
the definition of the variation rank. Using a basis of the whole
annihilator and all of $K\otimes A_u$ realizes equality by perfect pairing.
If $K=kq$, this gives $\tau=H-\dim\operatorname{Ann}(I(q))_u$ for
$I(q)=\sum_i q_i\operatorname{Ann}(W)$.

The equality case uses the double annihilator identity. An element
orthogonal to a homogeneous ideal for the socle pairing kills that ideal.
Indeed, if a product with an ideal element were nonzero, a further
homogeneous factor would pair it nontrivially with the socle, while
keeping the other factor in the ideal. Taking the orthogonal complement
twice gives $\operatorname{Ann}(\operatorname{Ann}((W)))=(W)$.
Consequently the full basis of the annihilator detects every surviving
class in the quotient by the product spaces. When there is one kernel
vector, the kernel of this detection map is exactly the annihilator of
the products $q_i h_j$. This yields the rank formula and the bound used
in [Corollary 8.3](#corollary-83).

[Both manuscript editions and Lean](RESULTS.md#result-proposition-82) · [Verification evidence](VERIFICATION.md#evidence-proposition-82)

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

The annihilator used for a product $q_iq'_j$ may come from an independent
kernel vector $q'$. This gives vanishing of the product of the two
subspaces. To see the coefficient minimum, fix the residual total
$R_d$. Replacing two capacity-one factors by one capacity-two factor
changes $(1+z)^2$ to $1+z+z^2$. The lost coefficient is accounted for
by their difference $z$, with all other factors nonnegative. Repeating
the replacement up to the feasible maximum $P_d$ can only decrease
the coefficient. The selected residual capacities are realized by
subtracting them from the original monomial bounds.

[Both manuscript editions and Lean](RESULTS.md#result-corollary-83) · [Verification evidence](VERIFICATION.md#evidence-corollary-83)

### Corollary 8.4

For a fixed kernel vector $q$ on a monomial base and $0\le d\le N-u$,
$\dim I(q)_d\le\lfloor t(v-t)h_d/H\rfloor$. The products of the
coordinates of $q$ with a homogeneous annihilator basis span $I(q)_d$.
Their joint multiplication has rank at most $\tau$. Perfect pairing
turns this rank into the dimension of a product space, and the monomial
shadow bound gives the stated dimension estimate. In particular the
component vanishes if the unfloored bound is below one.

[Both manuscript editions and Lean](RESULTS.md#result-corollary-84) · [Verification evidence](VERIFICATION.md#evidence-corollary-84)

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

[Both manuscript editions and Lean](RESULTS.md#result-lemma-91) · [Verification evidence](VERIFICATION.md#evidence-lemma-91)

### Theorem 9.2

Over an infinite field with $N>2B$, suppose an ideal $J\subseteq I$ agrees
with $I$ through degree $B$ and $R/J$ becomes a domain over an algebraic
closure. Then every fixed offset list up to $B$ has the fixed-base formula.
Nonzero low-degree classes lift to nonzero classes in that domain. Their
product remains in the agreement window, so Lemma 9.1 applies.

[Both manuscript editions and Lean](RESULTS.md#result-theorem-92) · [Verification evidence](VERIFICATION.md#evidence-theorem-92)

### Corollary 9.3

In characteristic zero with $n\ge3$ and $d_i\ge2$, take a fixed list
$b_j<\min_i d_i$ and jointly general defining forms of degrees $d_i$
and late forms of degrees $N-b_j$. The series is the positive truncation
of the defining-degree complete-intersection series times the late product
factors. At the pure-power specialization there are no relations in the
early window. Theorem 9.2 gives simultaneous rank witnesses whose ambient
minors persist on a joint coefficient open.

[Both manuscript editions and Lean](RESULTS.md#result-corollary-93) · [Verification evidence](VERIFICATION.md#evidence-corollary-93)

### Theorem 9.4

For a fixed homogeneous regular sequence of length $n\ge3$ and minimum
degree $\delta\ge2$ over an infinite field, assume $N>2\delta$.
If $I_\delta$ over the algebraic closure contains no nonzero product of
two positive-degree forms, the fixed-base formula holds for offsets up to
$\delta$. There are no earlier relations. In degree $\delta$ the
product-avoidance condition keeps products of nonzero classes alive, giving
the hypothesis of Lemma 9.1.

The [Lean reader application](verification/fixed-avoidance-degree-four-application-v1.json)
uses defining degrees $(2,3,3)$, $\delta=2$, and a single late cubic. It
proves that the fourth layer can vanish when the first and fourth base
dimensions are both three and the regularity and avoidance hypotheses hold.

[Both manuscript editions and Lean](RESULTS.md#result-theorem-94) · [Verification evidence](VERIFICATION.md#evidence-theorem-94)

### Theorem 9.5

Over an infinite field of any characteristic, let $n\ge3$,
$\delta\ge3$, $1\le r\le\delta-2$, $B=\delta+r$ and $N>2B$.
If the early ideal components are $I_j=f R_{j-\delta}$ for one nonzero
$f\in R_\delta$ through degree $B$, then every fixed offset list up to $B$
has the fixed-base formula. Divisors of $f$ bound the possible kernels in
the early multiplication maps. The resulting incidence counts yield
maximal rank up to the central surjective layer. The argument allows
reducible or non-squarefree $f$.

The [Lean reader application](verification/theorem-9-5-degree8-application-v1.json)
uses offsets $4,3$ at socle degree $10$. It proves zero quotient dimension
in degree $8$ under the stated cubic-window, socle, and Hilbert dimension hypotheses.

[Both manuscript editions and Lean](RESULTS.md#result-theorem-95) · [Verification evidence](VERIFICATION.md#evidence-theorem-95)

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

The [Lean reader application](verification/theorem-9-6-degree20-application-v1.json)
uses offsets $5,3$ at socle degree $22$. It checks the upper and central
dimension inequalities from the stated Hilbert dimensions and proves zero
quotient dimension in degree $20$.

[Both manuscript editions and Lean](RESULTS.md#result-theorem-96) · [Verification evidence](VERIFICATION.md#evidence-theorem-96)

### Theorem 9.7

Over an infinite field of any characteristic, let $n\ge16$, $\delta\ge4$,
$B=\delta+2$, and $N>2B$. Assume $I_i=0$ below $\delta$ and
$\dim I_{\delta+j}=3\dim R_j$ for $0\le j\le2$. Every fixed offset list
up to $B$ has the fixed-base formula. Estimates on linear and quadratic
multiples of subspaces with independent leading monomials constrain the
bad strata without a regularity or generation hypothesis on the window.

The [Lean reader application](verification/two-step-degree83-application-v1.json)
uses offsets $6,5$ at socle degree $87$. It gives degree-$83$ quotient
dimension $3873-136-16=3721$ from the stated two-step profile, dimensions,
and positive prefix.

[Both manuscript editions and Lean](RESULTS.md#result-theorem-97) · [Verification evidence](VERIFICATION.md#evidence-theorem-97) · [Fixed-base calculation](verification/profile-formula-applications-v1.json)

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

The [Lean reader application](verification/three-step-degree151-application-v1.json)
uses offsets $8,7$ at socle degree $156$. It gives degree-$151$ quotient
dimension $53127-1771-231=51125$ from the stated three-step profile,
dimensions, and positive prefix.

[Both manuscript editions and Lean](RESULTS.md#result-theorem-98) · [Verification evidence](VERIFICATION.md#evidence-theorem-98) · [Fixed-base calculation](verification/profile-formula-applications-v1.json)

### Theorem 9.9

Over an infinite field of any characteristic, suppose the ideal agrees
through $B=\delta+r$ with the ideal of a regular sequence of $m\ge2$
forms of common degree $\delta$. Assume $r\ge1$, $\delta\ge r+2$,
$n\ge(2m-1)r+2m$, and $N>2B$. Every fixed offset list up to $B$ has the
fixed-base formula. Koszul exactness gives the early ideal dimensions
and controls the ambiguities in representing products by the generators.
This bounds the kernels needed for the rank argument.

The [Lean reader application](verification/regular-window-degree50-application-v1.json)
uses offsets $6,5$ at socle degree $54$. It gives degree-$50$ quotient
dimension $713-55-10=648$ under the stated two-quartic regular-window,
dimension, and positivity hypotheses.

[Both manuscript editions and Lean](RESULTS.md#result-theorem-99) · [Verification evidence](VERIFICATION.md#evidence-theorem-99) · [Fixed-base calculation](verification/profile-formula-applications-v1.json)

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

[Both manuscript editions and Lean](RESULTS.md#result-theorem-910) · [Verification evidence](VERIFICATION.md#evidence-theorem-910)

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

[Both manuscript editions and Lean](RESULTS.md#result-theorem-911) · [Verification evidence](VERIFICATION.md#evidence-theorem-911)

### Corollary 9.12

For two bases satisfying the base hypotheses of Theorem 9.11, with the
same full Hilbert function and maximal first-group rank on both in the
same layer, apply Theorem 9.11 separately. The two combined rank formulas
have the same three Hilbert dimensions as inputs. Subtracting these equal
ranks from the common target dimension gives equal quotient dimensions
in that layer.

[Both manuscript editions and Lean](RESULTS.md#result-corollary-912) · [Verification evidence](VERIFICATION.md#evidence-corollary-912)
