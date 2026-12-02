# Brownian resetting span

[Chinese proof (PDF)](paper/proof-v1.1.zh-CN.pdf)

[简体中文](README.zh-CN.md) · [Read the proof](paper/proof.en.md)

A Brownian searcher starts and resets at one of $`m`$ distinct positive sites, drawn each time from the same distribution. The least possible ratio $`D_m`$ of the farthest to the nearest site that permits $`m`$ distinct global optimal reset rates satisfies, for every $`m\ge2`$,

```math
\frac{m(m+1)-m\sqrt{m+1}}{3\log10}\le D_m\le200000(m-1)^2.
```

The new denominator $`3\log10`$ strengthens the previous $`3\log16`$ lower bound by about 20.4%. The two bounds establish $`D_m=\Theta(m^2)`$. Every $`m`$ is feasible, and an $`m`$-site distribution has at most $`m`$ distinct global optimal positive rates. The Lean proof starts from the mean first-passage time formula for the specified model. [Distributed resetting model, Section II](https://arxiv.org/html/2507.14483v1#S2)

## Verify

Install [elan](https://github.com/leanprover/elan), Git and Python 3, then run from the project root:

```sh
./verify.sh
```

The script uses the pinned Lean and mathlib revisions, builds from source, checks the axiom list and replays the core modules. Use `./verify.sh --full-replay` to replay all modules.

| Declaration | What it proves |
| --- | --- |
| [`ResetSpan.center_span_bounds`](ResetSpan/CenterBound.lean) | The displayed two-sided bound |
| [`ResetSpan.strengthened_span_bounds`](ResetSpan/Main.lean) | The previous two-sided bound |
| [`ResetSpan.quadratic_growth`](ResetSpan/Main.lean) | The asymptotic growth order and eventual feasibility |
| [`ResetSpan.quadratic_construction`](ResetSpan/Main.lean) | A feasible construction for every $`m\ge2`$ |
| [`ResetSpan.no_excess_rates`](ResetSpan/Target.lean) | The upper bound on the number of distinct global minimizers |

The three standard Lean axioms in the audit are `propext`, `Classical.choice` and `Quot.sound`. The limit of $`D_m/m^2`$, its value if it exists, and the structure of near-minimal layouts remain open.

For any positive tolerance $`\varepsilon`$, the normalized span is at least $`(1-\varepsilon)/(3\log 10)`$ whenever $`m\ge2`$ and $`m\ge2/\varepsilon^2`$. The same result gives $`\liminf_{m\to\infty}D_m/m^2\ge1/(3\log10)`$. The default verifier builds all three asymptotic results and audits their axioms. [Effective threshold and limit inferior](Asymptotic.lean)

The proof development and exposition used AI assistance. The verification records describe machine checks. This repository is a public research manuscript.
