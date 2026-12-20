# Two cubics on a small mixed base

[Example 1.3, p. 3 of v0.1.2](https://zenodo.org/records/25433184/preview/H1053-v0.1.2.pdf?include_deleted=0#page=3)
illustrates [Theorem 1.2](THEOREM-1.2.md) over the rationals. Work in
$A=\mathbb{Q}[x,y,z]/(x^2,y^2,z^3)$ with the grading by total degree. The
surviving monomials have exponents between zero and $(1,1,2)$, so the top
degree is $N=4$ and

$$H_A(t)=(1+t)^2(1+t+t^2)=1+3t+4t^2+3t^3+t^4.$$

Take cubics $f=xz^2$ and $g=yz^2$. Both offsets are $b_j=1$, and $N>2B$
holds with $B=1$.

## Compute the quotient

In degree 3 the basis is $(xyz,xz^2,yz^2)$. The two generators occupy the
second and third basis positions. The degree-3 quotient has basis $xyz$.
In degree 4 the sole basis monomial is $xyz^2=yf=xg$, so that component
vanishes as soon as $f$ is imposed. There are no generators of degree below 3
and no surviving base monomials of degree above 4.

| Graded space | 0 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| $A$ | 1 | 3 | 4 | 3 | 1 |
| $A/(f)$ | 1 | 3 | 4 | 2 | 0 |
| $A/(f,g)$ | 1 | 3 | 4 | 1 | 0 |
| $A/(f,f)$ | 1 | 3 | 4 | 2 | 0 |

The last row uses the same cubic twice. The degree-3 generator span then has
rank one, and $yf$ still spans $A_4$.

## Why the first pair gives the general value

For two independently parameterized cubics the degree-3 condition is that a
$2\times2$ minor of the two coefficient columns is nonzero. The degree-4
condition is that at least one entry of the map $A_1^{\oplus2}\to A_4$ is
nonzero. Both are open conditions in the coefficients, and the same displayed
pair satisfies both. The ranks are maximal because the first map has two
columns and the second map has a one-dimensional target.

Equivalently, multiplying $H_A(t)$ by $(1-2t^3)$ gives coefficients
$1,3,4,1,-5$ through degree 4. Positive truncation keeps the terms before the
first nonpositive coefficient. The quotient series is therefore
$1+3t+4t^2+t^3$.

[The Lean locator and manuscript versions](RESULTS.md) identify the archived
formalization of Example 1.3. The computation above also checks the explicit
degenerate pair directly.

The [Lean consumer](../examples/consumer/ImportTwoCubics.lean) applies that
formalization over the rationals. It obtains a pair on the nonempty
coefficient open and derives quotient dimensions one and zero in degrees
three and four. The explicit monomial specializations above illustrate
these dimensions by direct calculation. Run the separate Lake target from
the repository root after setting up the pinned dependencies:

```sh
lake -d examples/consumer build ImportTwoCubics
```
