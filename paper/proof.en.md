# The spatial cost of coexisting optimal Brownian resetting rates

[中文](proof.zh-CN.md) · [Project and verification](../README.md)

## Model and theorem

A one-dimensional Brownian particle with diffusivity 1 is absorbed at the origin. Its starting position and its positions after independent Poisson resets are drawn from the same distribution on distinct sites $`a_1,\ldots,a_m>0`$ with probabilities $`p_i>0`$ summing to 1. For reset rate $`r=q^2>0`$, write

```math
F(q)=\sum_{i=1}^m p_i e^{-a_iq},\qquad T(q)=\frac{1-F(q)}{q^2F(q)}.
```

The first-passage Laplace transform at site $`a_i`$ is $`e^{-a_iq}`$. One attempt succeeds before its exponential reset clock with probability $`F(q)`$, and its expected duration up to absorption or reset is $`(1-F(q))/r`$. Renewal gives the displayed mean. The Lean proof starts from this formula for $`T`$. The Brownian hitting-time law and renewal model are described in [Section II of the distributed-resetting paper](https://arxiv.org/html/2507.14483v1#S2). Its examples include two coexisting optimal rates. [Two-site resetting](https://arxiv.org/abs/2311.11897) is also studied in the literature.

Let $`D_m`$ be the infimum of $`\max_i a_i/\min_i a_i`$ over distributions on exactly $`m`$ sites with $`m`$ distinct global minimizers of $`T`$ on $`q>0`$. Rescaling all sites by $`c>0`$ sends $`T(q)`$ to $`c^2T(cq)`$ and preserves the span ratio and minimizer count.

**Theorem.** For every integer $`m\ge2`$,

```math
\frac{m(m+1)-m\sqrt{m+1}}{3\log 10}\le D_m\le 200000(m-1)^2 .
```

In particular, $`D_m=\Theta(m^2)`$. Every $`m`$ in the theorem is feasible, and there are at most $`m`$ distinct positive optimal rates for any distribution on $`m`$ sites.

## 1. Counting contacts

For a target mean $`C`$, let $`H(q)=1-(1+Cq^2)F(q)`$, and put $`g(t)=\sum_i p_i\min(t,a_i)`$. The function $`H(q)/q^2=F(q)(T(q)-C)`$ is the Laplace transform of the signed measure $`g(t)\,dt-C\sum_i p_i\delta_{a_i}`$. Applying $`(\partial_q+a_i)^2`$ for each site cancels every atom and leaves the strictly positive Laplace integral with density $`g(t)\prod_i(t-a_i)^2`$.

Each first-order operator is a derivative after multiplication by $`e^{a_iq}`$, followed by division by that positive factor. By Rolle's theorem it loses at most one zero counted with multiplicity. The strict final positivity therefore bounds the number of positive zeros of $`H`$ by $`2m`$. If there are $`m`$ distinct double contacts, all have multiplicity exactly two and the sign cannot change anywhere on the positive axis. Also $`H(q)\to1`$ as $`q\to\infty`$, so $`T(q)\ge C`$ everywhere and the contacts give precisely the global minima. The formal proof of this last implication uses a weighted sign-alternation argument in [Saturation.lean](../ResetSpan/Saturation.lean).

## 2. Every feasible layout has quadratic span

Write $`a=\min_i a_i`$, $`B=\max_i a_i`$, and let $`q_1<\cdots<q_m`$ be the minimizers at value $`C>0`$. The function $`H`$ is entire, $`H(0)=0`$, and every $`q_i`$ is a double zero. For $`n\ge2`$ and $`u>0`$,

```math
\frac{d^n}{dq^n}\big[(1+Cq^2)e^{-u q}\big]=
\frac{(-u)^n}{u^2}e^{-u q}\big[u^2+C((uq-n)^2-n)\big].
```

Rolle's theorem puts a zero of $`H^{(2k)}`$ in $`(0,q_k]`$. If $`Bq_k<2k-\sqrt{2k}`$, the bracket for every site is positive throughout that interval, so the derivative cannot vanish. Summing $`Bq_k\ge2k-\sqrt{2k}`$ and using Cauchy–Schwarz gives

```math
B\sum_{k=1}^m q_k\ge m(m+1)-m\sqrt{m+1}.
```

The stationary equation is $`q(-F'/F)=2(1-F)`$, whence $`q_i<2/a`$. Put $`S=6/a`$ and $`U(w)=(1+w)^2H(S(1+w))`$. For $`|w|\le1`$, let $`v=\Re(1+w)`$ and $`s=|1+w|^2`$. Then $`s\le2v`$, $`s\le4`$, and positivity of the probabilities gives $`|F(S(1+w))|\le F(Sv)\le (1+CS^2v^2)^{-1}`$. For $`v>0`$ this bounds $`|U(w)|`$ by $`s+s(1+CS^2s)/(1+CS^2v^2)\le8`$, since the second term is a weighted average of $`s`$ and $`s^2/v^2`$. At $`v=0`$ the function is zero. At the disk center, $`F(S)\le e^{-3}F(S/2)`$ gives $`U(0)\ge1-4e^{-3}>4/5`$. For the last inequality, $`e>2.7182818283>2.718`$ gives $`e^3>(2718/1000)^3=20.079290232>20`$. The first strict estimate is `Real.exp_one_gt_d9` in mathlib, and the comparisons of rational numbers are exact.

Divide by the square of the disk Blaschke factor at each zero $`q_i/S-1`$. The quotient is analytic, and the factors have unit modulus on the circle. The maximum modulus principle gives

```math
\frac45\le 8\prod_{i=1}^m(1-q_i/S)^2\le 8\exp\left(-2\sum_{i=1}^m q_i/S\right).
```

Thus $`a\sum_i q_i\le3\log10`$. Combining the two estimates gives the stated lower bound after taking the infimum. The earlier estimate $`|U(0)|\ge1/2`$ gave the denominator $`3\log16`$. See [CenterBound.lean](../ResetSpan/CenterBound.lean), [SharpPrefix.lean](../ResetSpan/SharpPrefix.lean), [DoubleBlaschke.lean](../ResetSpan/DoubleBlaschke.lean) and [DoubleContact.lean](../ResetSpan/DoubleContact.lean).

## 3. Realizing all minima in quadratic span

Set $`k=m-1`$, $`L=200k`$ and $`\varepsilon=1/(10^5k)`$. Reserve one site at 1 with tentative mass $`p_0\in[0.995,1]`$, and work with $`C\in[1.4,1.6]`$. The fast rates will have $`q`$ near $`1/\varepsilon`$ and the slow one in $`(1,3)`$. Write $`s=\varepsilon q`$. At first, match the first $`2k`$ Taylor coefficients at $`s=1`$ of the desired transform $`1/(1+Cq^2)`$ after subtracting the site at 1 and dividing by $`\varepsilon^2`$. With the alternating derivative signs, the corresponding linear functional on polynomials is

```math
\mathcal L(P)=\int_0^\infty P(y)e^{-y}\frac{\sin(\varepsilon y/\sqrt C)}{\varepsilon\sqrt C}\,dy
-p_0\varepsilon^{-2}e^{-1/\varepsilon}P(1/\varepsilon).
```

This follows by taking derivatives of the Laplace transform of the sine. The fast group will represent these moments by positive quadrature.

### Positive moments and controlled sites

Let $`w(y)=ye^{-y}`$ and $`N(P)=\int_1^{k+1}|P|w`$. For $`\deg P\le2k`$, use Lagrange interpolation at $`2k+1`$ points in alternating subintervals of an equal subdivision of $`[1,k+1]`$ into $`2(2k+1)`$ pieces. The subinterval length $`h=k/(2(2k+1))`$ is at least $`1/6`$. Each point can be chosen with $`|P|\le e^{k+1}N(P)/h`$, and the separation between the $`i`$th and $`j`$th points is at least $`h|i-j|`$. For $`y\ge200k`$, the resulting bound is

```math
|P(y)|\le6e^{k+1}(18y/k)^{2k}N(P)\le e^{y/4}N(P).
```

For the last step compare logarithms at $`y=200k`$, then differentiate. The tail integral and the distant atom in $`\mathcal L`$ together cost less than $`0.01N(P)`$. On $`[0,L]`$ the sine density is between $`0.60w`$ and $`0.72w`$. It follows that $`\mathcal L`$ is strictly positive on nonzero polynomials of degree at most $`2k`$ nonnegative on $`[0,L]`$. More precisely, for such polynomials it lies between $`0.59`$ and $`0.73`$ times the integral against $`w`$ over that interval. For signed $`P`$ the upper bound is $`0.73\int_0^L\max(P,0)w`$. On polynomials nonnegative on $`[0,\infty)`$ the same estimates give

```math
\frac12\int_0^\infty Pw\le \mathcal L(P)\le \int_0^\infty Pw .
```

The monic degree-$`k`$ polynomial orthogonal to all lower degrees exists by Gram matrix positivity. It has $`k`$ simple roots in $`(0,L)`$. Otherwise multiplying by the product of its odd-multiplicity roots in that interval gives a lower-degree orthogonality test whose product has fixed nonzero sign. Let these nodes be $`y_j`$. Polynomial division by the orthogonal polynomial and interpolation with the cardinal polynomials $`Q_j`$ give exact quadrature through degree $`2k-1`$. Each weight $`w_j=\mathcal L(Q_j^2)`$ is positive. These are the usual Gaussian quadrature steps, with positivity here established for the specific functional. [NIST DLMF on Gaussian quadrature](https://dlmf.nist.gov/3.5#v).

For the lower node bound, orthonormal polynomials $`R_j`$ for $`yw(y)`$ satisfy $`\int wR_j^2=1/2`$ by integrating $`(y^2e^{-y}R_j^2)'`$ and using orthogonality to $`R_j'`$. Expanding any polynomial $`P`$ of degree at most $`k-1`$ in this basis and applying Cauchy–Schwarz gives $`\int wP^2\le(k/2)\int ywP^2`$. Applied to $`Q_j`$, the two integral bounds on $`\mathcal L`$ yield

```math
y_j=\frac{\mathcal L(yQ_j^2)}{\mathcal L(Q_j^2)}\ge1/k.
```

The degree-$`2k-1`$ Hermite interpolant to $`e^y`$ matching values and first derivatives at every node lies below $`e^y`$ on the positive axis. Its error has the sign of $`\prod_j(y-y_j)^2`$. Apply the signed-polynomial upper estimate to this interpolant to bound the total fast mass by $`0.73\varepsilon^2 L^2/2<2\cdot10^{-6}`$. The corresponding locations and probabilities at this stage are $`\varepsilon y_j`$ and $`\varepsilon^2w_j e^{y_j}`$.

### Splitting the contacts and choosing the slow rate

Write $`b=1/\varepsilon`$. To split the common contact, prescribe repeated nodes $`s_j=1+j\delta`$ for $`0\le j<k`$. Let $`B_\delta`$ represent multiplication by $`X`$ in the algebra modulo $`\prod_{j=0}^{k-1}(X-j\delta)^2`$, in the Newton basis for these repeated nodes. It has diagonal $`0,0,\delta,\delta,\ldots`$ and subdiagonal 1. If $`e_0`$ represents the constant 1, the matching equation is

```math
[b^{-2}I+C(I+B_\delta)^2]\left[\sum_i w_i e^{-y_iB_\delta}e_0+p_0b^2e^{-b}e^{-bB_\delta}e_0\right]=e_0.
```

At $`\delta=0`$, the matrix is nilpotent and the equation recovers the moment solution; at $`\delta>0`$, evaluation and differentiation give the exact contacts at the prescribed nodes. The matrix exponential makes the equation smooth across $`\delta=0`$. The derivative in weights and nodes has an invertible triangular factor and a confluent Vandermonde factor. The latter is invertible because a linear combination of values and first derivatives vanishing on all polynomials of degree $`<2k`$ has every coefficient zero, as one sees by testing $`(X-y_i)Q_i^2`$ and then $`Q_i^2`$.

The implicit function theorem and compactness of the $`(p_0,C)`$ rectangle give a uniform small $`\delta>0`$, with ordered distinct $`1/(2k)<y_i<2L`$ and fast mass in $`(0,0.001)`$. Local branches agree on overlaps because the difference of two fast transforms, a sum of at most $`2k`$ distinct exponentials, has $`k`$ double zeros and therefore vanishes identically. Here the standard exponential zero count follows by weighted differentiation and Rolle's theorem on the real line.

For each $`C`$, the total mass is below 1 at $`p_0=0.995`$ and above 1 at $`p_0=1`$. The normalization is unique because a difference between two normalized transforms has at most $`2k+1`$ exponential terms, the same $`k`$ double zeros and an additional zero at $`q=0`$. Compactness and uniqueness give continuous normalized weights and sites as $`C`$ varies. On $`q\in[1,3]`$ maximize $`(1+Cq^2)F(q)-1`$. This maximum is negative at $`C=1.4`$ and positive at $`C=1.6`$ by evaluating at $`q=1.5`$. The two endpoints $`q=1,3`$ have negative error throughout. The sign estimates follow by bounding $`F(q)`$ between $`0.995e^{-q}`$ and $`e^{-q}+0.001`$. Continuity gives an interior double contact. Together with the fast contacts this gives exactly $`m`$ global minimizers by Section 1.

The largest site is 1 and the smallest is at least $`\varepsilon/(2k)=1/(2\cdot10^5k^2)`$. This proves the upper bound.

## Formal verification and open questions

The moment estimates and quadrature are in [PositiveMoment.lean](../ResetSpan/PositiveMoment.lean) and [GaussPack.lean](../ResetSpan/GaussPack.lean). The smooth matching and the parameter selection are in [Newton.lean](../ResetSpan/Newton.lean) and [GlobalSelection.lean](../ResetSpan/GlobalSelection.lean). [CenterBound.lean](../ResetSpan/CenterBound.lean) contains `ResetSpan.minimalSpan_center_lower` and `ResetSpan.center_span_bounds`. [Main.lean](../ResetSpan/Main.lean) retains the previous $`3\log16`$ result and the construction and growth theorems. Run `./verify.sh` at the project root to rebuild, audit the named declarations, and replay the core modules. The audited main results depend on `propext`, `Classical.choice` and `Quot.sound`.

The effective threshold $`m\ge2,\ m\ge2/\varepsilon^2`$ gives $`D_m/m^2\ge(1-\varepsilon)/(3\log10)`$ for any $`\varepsilon>0`$. In particular, the limit inferior is at least $`1/(3\log10)`$. [Asymptotic.lean](../Asymptotic.lean)

Does $`D_m/m^2`$ converge? Its possible limit and near-minimal site layouts and weights remain to be determined. The current proof controls the growth order and explicit bounds.
