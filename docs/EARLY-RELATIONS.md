# Late forms with early relations

[Theorem 9.5, v0.1.2 p. 54](https://zenodo.org/records/25433184/preview/H1053-v0.1.2.pdf?include_deleted=0#page=54)
· [v0.1.0 p. 52](https://zenodo.org/records/25042269/preview/manuscript.pdf?include_deleted=0#page=52)
· [Theorem 9.6, v0.1.2 p. 56](https://zenodo.org/records/25433184/preview/H1053-v0.1.2.pdf?include_deleted=0#page=56)
· [v0.1.0 p. 55](https://zenodo.org/records/25042269/preview/manuscript.pdf?include_deleted=0#page=55)

Both results concern a fixed standard graded Artinian Gorenstein quotient
$A=R/I$ with socle degree $N>2B$. Write $h_j=\dim A_j$. For the given
finite offset list $0\le b_i\le B$, the formula for the jointly general
late quotient is the positive truncation of
$H_A(t)\prod_i(1-t^{N-b_i})$. Before degree $N+1$ only individual late
factors contribute, since $2(N-B)>N$.

## Theorem 9.5: one equation in the early window

Let $k$ be infinite of arbitrary characteristic and let the number of
variables satisfy $n\ge3$. Assume $\delta\ge3$,
$1\le r\le\delta-2$, $B=\delta+r$, and
$I_j=fR_{j-\delta}$ for $0\le j\le B$, for a nonzero homogeneous
$f$ of degree $\delta$. A nonreduced first equation is allowed.

Work over an algebraic closure for dimension counts. Fix a nonzero
dual test class $w\in A_u$. For a representative in $R_u$, let
$g=\gcd(w,f)$ have degree $t$ and put $h=u-t$. For an active source
degree $a_j=b_j-u$, the class $wq$ vanishes precisely when $f$ divides
$wq$, since $u+a_j=b_j$ is in the window. Writing $f=gf_0$ and
$w=gw_0$, the coprimality of $w_0$ and $f_0$ makes this equivalent
to $f_0\mid q$. Thus the kernel dimension is $\dim R_{a_j-\delta+t}$.
For each fixed divisor $g$ of $f$, the possible classes of $w$ lie in
$gR_{u-t}/fR_{u-\delta}$, so their projective dimension is at most
$\dim R_h-\dim R_{u-\delta}-1$. There are finitely many projective
divisor classes even when factors repeat.

The proof applies this comparison up to the central layer
$N-\lfloor B_0/2\rfloor$, where $B_0$ is the attained maximum offset.
For a fixed loss index, the fraction of a block lost to divisibility
increases with its source degree. The largest source therefore gives
a uniform loss bound. The binomial coefficient inequalities in the
paper show that, in a loaded layer, the equations for a dual
obstruction have codimension greater than the dimension of its stratum.
For a smaller source, complete the matrix with direct columns, exhibit
surjectivity of the square matrix, and remove those columns to obtain
injectivity. In the central layer the largest block alone suffices.
For an attained maximum below $\delta$, the early polynomial window
applies. At $B_0=\delta$, the exceptional projective obstruction classes
are divisors of $f$ and form a finite set. Every nonempty layer-rank open
contains a point in the intersection of the finitely many opens.
Surjectivity at the center forces the quotient to remain zero thereafter.

### Replay a nonreduced example

In $\mathbb Q[x,y,z]/(x^3,y^5,z^5)$, the early equation is $x^3$ and
the first additional relations occur beyond $B=4$. Here
$(\delta,r,B,N)=(3,1,4,10)$, and offsets 4 and 3 give late degrees 6
and 7. Use $(x+y+z)^6$ and $x^2y^4z$ as the two forms.
`python -B examples/worked_ranks.py` computes all matrix ranks modulo
101. Each rank reaches the smaller matrix dimension, so nonzero integer
minors give the same ranks over $\mathbb Q$. In degrees 0 through 10
the quotient dimensions are
$(1,3,6,9,12,13,11,5,0,0,0)$. The replay checks this particular
specialization. The divisor argument handles the general statement.
The [integer minor replay](../examples/witnesses/README.md#replay-the-dense-integer-minors)
records an exact nonzero determinant for each of the five active layers
and checks the first nonpositive coefficient at degree 8.

[Exact Lean declaration](lean-sources/PublicationFormalization/H1053/OneRelationMain.lean#L266).
The parameter `hwindow` is the equivalence between homogeneous
membership in the ideal and divisibility by `f` through degree
`δ+r`. The bound on `r` is expressed as `1≤r ∧ r+2≤δ`.

## Theorem 9.6: a bound on the dimension of early relations

In characteristic zero, take a nonempty list with attained maximum
$B$. Let $p_v=\dim R_v$, $\rho=\dim I_B$,
$u_0=\lfloor B/2\rfloor$, and let $D_u$ denote the total active
source dimension. The two sufficient inequalities are

$$
D_u\le h_u-\rho\quad(B/2<u\le B),\qquad
p_{B-u_0}-\rho\ge h_{u_0}.
$$

Multiplication by a monomial embeds any $I_v$ with $v\le B$ into
$I_B$. Multiplication by a nonzero polynomial lift of a class
$x\in A_a$ also embeds $R_v$ into $R_{a+v}$. Passing to the quotient
therefore loses at most $\rho$ dimensions when $a+v\le B$.

For $u>B/2$, fix a nonzero projective source tuple and choose one
nonzero coordinate $q_j$. Under the pairing, multiplication by
$q_j$ in that coefficient block has rank at least $p_u-\rho$.
By the first inequality this supplies at least $D_u$ conditions on
the coefficients, more than the dimension $D_u-1$ of the source lines.
This yields generic injectivity. At the center use a block whose
offset actually equals $B$. Each nonzero dual target line imposes at
least $p_{B-u_0}-\rho\ge h_{u_0}$ independent conditions on that
block's coefficients. Thus the central layer surjects on a nonempty
open. Once the quotient vanishes, all later components vanish by
standard grading.

### Replay the two inequalities

Take the five-variable monomial complete intersection with defining
degrees $(3,6,6,6,6)$, so $N=22$. Choose offsets $(5,3)$, so $B=5$
and $u_0=2$. The only relations through degree 5 are generated by the
first cubic, giving $\rho=\dim R_2=15$.

| $u$ | $D_u$ | $h_u-\rho$ |
| ---: | ---: | ---: |
| 3 | 16 | 19 |
| 4 | 5 | 50 |
| 5 | 1 | 96 |

At the center, $p_3-\rho=35-15=20\ge15=h_2$.
`python -B examples/worked_ranks.py` reproduces both checks by
counting standard monomials. They establish the hypotheses of
Theorem 9.6 for this list.

For the same base, take $(x_1+x_2+x_3+x_4+x_5)^{17}$ and
$x_2^4x_3^5x_4^5x_5^5$ in degrees 17 and 19. The
[integer minor replay](../examples/witnesses/README.md#replay-the-dense-integer-minors)
checks exact ranks $(1,5,16,15,5,1)$ across degrees 17 through 22.
The quotient dimensions in those degrees are $(110,60,18,0,0,0)$.
The first nonpositive coefficient in the Hilbert formula is in degree 20.

[Exact Lean declaration](lean-sources/PublicationFormalization/H1053/EarlyRelationSeries.lean#L231).
It takes `imax` and `hmax` for attainment and uses `hupper` and
`hcentre` for the two inequalities with $\rho$ moved to the left.
It states the equivalent positively truncated sum formula.

Both source files are archived. Use the
[targeted restore instructions](REPRODUCE.md) for a source check and
the [result map](RESULTS.md) to switch manuscript editions.
