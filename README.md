# Brownian resetting span

**AI contribution.** OpenAI’s Codex did most of the proof development, Lean formalization, verification scripting, and drafting in English and Chinese. The project initiator directed the research and requested follow-up investigations.

[Chinese proof (PDF)](paper/proof-v1.1.zh-CN.pdf)

[简体中文](README.zh-CN.md) · [Read the proof](paper/proof.en.md)

A Brownian searcher starts and resets at one of $`m`$ distinct positive sites, drawn each time from the same distribution. Let $`D_m`$ be the infimum of the farthest-to-nearest site ratio among layouts with $`m`$ distinct global optimal reset rates.

## Sharp asymptotic

For this one-dimensional model, Lean proves

```math
D_m=\frac{16}{j_{1,1}^2}m^2+\frac{2^{10/3}\alpha_1}{j_{1,1}^2}m^{4/3}+O(m\log m).
```

Here $`j_{1,1}`$ is the first positive zero of the Bessel function $`J_1`$, and $`\alpha_1`$ is the largest negative zero of the Airy function $`\mathrm{Ai}`$. In particular, $`D_m/m^2\to 1.08977196522\ldots`$.

The leading-limit theorem starts from the model's physical infimum and identifies the Bessel zero using mathlib's `Complex.besselJ 1`. [Leading-limit theorem](ResetSpan/SharpSpanLimit.lean)

For the Airy coefficient and the remainder estimate, Lean characterizes the Airy zero using the unique solution of $`y''=ty`$ with $`y(0)=1`$ and both $`y`$ and $`y'`$ tending to zero at positive infinity. [Physical Airy expansion](ResetSpan/AiryPhysicalSpan.lean) · [Airy solution and zero](ResetSpan/HardEdgeAiry.lean)

## Where the sites and reset probabilities concentrate

For each fixed site count $`m`$, normalize the nearest site to 1 and take any feasible sequence whose span tends to $`D_m`$ and any componentwise limit of its layout parameters. Write $`a_i`$ for the limiting sites, $`p_i`$ for their reset probabilities, and $`y_i=a_i/a_m`$ for position relative to the farthest site. As $`m\to\infty`$, Lean proves the following weak limits.

| Sampling rule | Finite layout law | Limiting density on $`0<y<1`$ |
| --- | --- | --- |
| Choose a site uniformly | $`\frac1m\sum_i\delta_{y_i}`$ | $`\frac{2}{\pi}\sqrt{\frac{1-y}{y}}`$ |
| Choose a site with its reset probability | $`\sum_i p_i\delta_{y_i}`$ | $`\frac{\pi}{2}\sin\!\left(\frac{\pi y}{2}\right)`$ |

Both limits give zero mass to the endpoints. Uniform sampling gives a beta distribution with parameters $`(1/2,3/2)`$, concentrated toward the origin. The physical reset density increases with distance. The joint theorem gives convergence of the corresponding expectations for every continuous test function. [Both laws for minimizing layouts](ResetSpan/MinimizingDistributions.lean) · [English supplement (PDF)](paper/asymptotics/brownian-span-asymptotics.pdf) · [LaTeX source](paper/asymptotics/brownian-span-asymptotics.tex)

For the same minimizing layouts, the mean relative position tends to $`1/4`$ under equal sampling and to $`2/\pi\approx 0.63662`$ under actual resetting. The respective limiting variances are $`1/16`$ and $`4/\pi-12/\pi^2`$. The Lean proof also gives the limiting moments of every nonnegative integer order. [Moments of both layout laws](ResetSpan/LayoutMoments.lean)

At a relative distance $`t\in[0,1]`$, the cumulative reset probability tends to $`1-\cos(\pi t/2)`$. Every choice of median for the finite layouts tends to $`2/3`$. More generally, each quantile at a fixed probability $`0<p<1`$ tends to $`(2/\pi)\arccos(1-p)`$. [Threshold probabilities](ResetSpan/ResetThresholdLaw.lean)

If a finite layout’s reset CDF differs from the limiting CDF by at most $`\varepsilon`$ throughout the interval, each interior quantile differs from its limiting value by at most $`\sqrt{\varepsilon}`$. [Finite-layout quantile bound](ResetSpan/ResetQuantileError.lean)

The cumulative fraction of equally sampled sites tends to $`(2/\pi)(\arcsin\sqrt{t}+\sqrt{t(1-t)})`$. For both sampling rules, the error tends to zero uniformly over all thresholds $`0\le t\le1`$. [Uniform convergence of both distribution functions](ResetSpan/UniformLayoutCDF.lean)

## Lean-verified finite-span bounds

For every $`m\ge2`$, the span satisfies

```math
\frac{m(m+1)-m\sqrt{m+1}}{2\log(110/9)}\le D_m\le\frac{18250}{59}(m-1)^2.
```

The upper coefficient decreases from 200,000 to about 309.32. [Lean statement and lower bound](ResetSpan/SmallDisk.lean) · [Upper-bound construction](ResetSpan/Main.lean)

For two sites, rational interval certificates locate the coexistence threshold between 3.6158092505387966303994 and 3.6158092505387966303995. Above it, every span has a unique coexistence weight. For three sites, the certified bounds are $`4.25<D_3<8.0618187645419395633865`$. Its exact value remains open. Separate certificates give upper bounds for every site count from four to ten. The finite results use analytic proofs and rational interval computations. [Finite-layout proofs (Chinese)](paper/finite-layouts.zh-CN.md) · [Proof sources and checkers (ZIP)](paper/finite-layout-certificates.zip)

## Verify

Install [elan](https://github.com/leanprover/elan), Git and Python 3, then run from the project root:

```sh
./verify.sh
```

The script uses the pinned Lean and mathlib revisions, builds from source, checks the axiom list and replays the core modules. Use `./verify.sh --full-replay` to replay all modules.

To rerun the finite-layout certificates separately, run `python3 verification/check_finite_layouts.py`. Add `--fine-lower` to include the optional two-site threshold scan.

| Declaration | What it proves |
| --- | --- |
| [`ResetSpan.normalized_span_tendsto_mathlib`](ResetSpan/SharpSpanLimit.lean) | The exact limit of the physical span divided by $`m^2`$ |
| [`ResetSpan.minimalSpan_airy_asymptotic`](ResetSpan/AiryPhysicalSpan.lean) | The physical two-term expansion with an $`O(m\log m)`$ remainder |
| [`ResetSpan.deep_span_bounds`](ResetSpan/SmallDisk.lean) | The improved two-sided finite-span estimate |
| [`ResetSpan.center_span_bounds`](ResetSpan/CenterBound.lean) | The explicit finite-span bounds |
| [`ResetSpan.strengthened_span_bounds`](ResetSpan/Main.lean) | The previous two-sided bound |
| [`ResetSpan.quadratic_growth`](ResetSpan/Main.lean) | The asymptotic growth order and eventual feasibility |
| [`ResetSpan.quadratic_construction`](ResetSpan/Main.lean) | A feasible construction for every $`m\ge2`$ |
| [`ResetSpan.no_excess_rates`](ResetSpan/Target.lean) | The upper bound on the number of distinct global minimizers |

The three standard Lean axioms in the audit are `propext`, `Classical.choice` and `Quot.sound`.

For $`\varepsilon>0`$ and $`m\ge\max(2,2/\varepsilon^2)`$, the finite lower bound gives $`D_m/m^2\ge(1-\varepsilon)/(2\log(110/9))`$. [Effective threshold and limit inferior](ResetSpan/SmallDisk.lean)

## Publication and verification history

CI builds the finite-span bounds, the two-term expansion, and both limiting layout laws. It checks every declaration in the axiom audit. [Axiom audit](Audit.lean) Run `./verify.sh --ci` to reproduce the hosted job. [GitHub Actions runs](https://github.com/Aoireumhal/brownian-resetting-span/actions/workflows/lean.yml)

The local build of this revision passed the standard-axiom audit for all 124 declarations. [Recorded axiom dependencies](verification/audit.txt)

GitHub Actions rebuilt the location moments and threshold probabilities at commit `4453c3c` and audited 106 declarations. [Build and audit log](https://github.com/Aoireumhal/brownian-resetting-span/actions/runs/47036706076/job/144014610483)

GitHub Actions rebuilt both limiting distributions at commit `6c8fb7b` and passed the axiom audit for all 96 declarations. [Build and audit log](https://github.com/Aoireumhal/brownian-resetting-span/actions/runs/46991625003/job/143859935220)

On 2 December 2026, GitHub Actions rebuilt the physical two-term expansion at commit `30eabb4` and passed the audit of all 81 declarations. [Successful verification log](https://github.com/Aoireumhal/brownian-resetting-span/actions/runs/46979812253/job/143817545401)

The manuscript is public on GitHub. This repository lists no arXiv identifier or independent peer-review report for this manuscript. The commits below document public revisions. The first public snapshot sets the limit of what Git history can establish about earlier work.

- [First public proof and bilingual manuscript](https://github.com/Aoireumhal/brownian-resetting-span/commit/dcde612e3a07d802c21f548af5a35397951cdc4d)
- [Prove the normalized lower limit and an explicit threshold](https://github.com/Aoireumhal/brownian-resetting-span/commit/62ea791da3ecb8e156a8e91b4b80a5e4855a0438)
- [Strengthen the center estimate and the resulting span bound](https://github.com/Aoireumhal/brownian-resetting-span/commit/2baf162d024ba0701dd1438f2203f19de6deb8e7)
- [Record the axiom audit of 62 declarations](https://github.com/Aoireumhal/brownian-resetting-span/commit/d020ef1d4cd39f940649a2bac3bc3ceaf2262afd)

[Full commit history](https://github.com/Aoireumhal/brownian-resetting-span/commits/main/) · [License terms](LICENSE)

Project-authored software is available under Apache-2.0. Original manuscripts, figures, and documentation are available under CC BY 4.0.
