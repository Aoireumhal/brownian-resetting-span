# 布朗重置的最小空间跨度

**AI 参与说明。** 证明推导、Lean 形式化、核验脚本和中英文稿件主要由 OpenAI 的 Codex 完成。项目发起人确定研究方向并提出后续研究要求。

[中文证明 PDF](paper/proof-v1.1.zh-CN.pdf)

[English](README.md) · [阅读证明](paper/proof.zh-CN.md)

布朗粒子的初始位置和每次重置的位置，都从同一份分布的 $`m`$ 个不同正位置中抽取。令 $`D_m`$ 为能产生 $`m`$ 个不同全局最优重置速率的布局中，最远位置与最近位置之比的下确界。

## 尖锐渐近式

对这个一维模型，Lean 已证明

```math
D_m=\frac{16}{j_{1,1}^2}m^2+\frac{2^{10/3}\alpha_1}{j_{1,1}^2}m^{4/3}+O(m\log m).
```

其中 $`j_{1,1}`$ 是贝塞尔函数 $`J_1`$ 的首个正零点，$`\alpha_1`$ 是艾里函数 $`\mathrm{Ai}`$ 最大的负零点。特别地，$`D_m/m^2\to 1.08977196522\ldots`$。

首项极限定理从原物理模型的跨度下确界出发，用 mathlib 的 `Complex.besselJ 1` 表示贝塞尔零点。[首项极限定理](ResetSpan/SharpSpanLimit.lean)

在 Airy 系数和余项界的形式化证明中，Lean 通过方程 $`y''=ty`$ 的唯一解刻画 Airy 零点，该解满足 $`y(0)=1`$，且 $`y`$ 与 $`y'`$ 在正无穷处都趋于零。[物理跨度的 Airy 展开](ResetSpan/AiryPhysicalSpan.lean) · [Airy 解及其零点](ResetSpan/HardEdgeAiry.lean)

## 最小跨度布局中的重置位置和概率

固定点数 $`m`$，把最近位置归一化为 1，取任意一列可行布局，使跨度趋于 $`D_m`$，并取其布局参数的任一收敛子列。记极限位置为 $`a_i`$，重置概率为 $`p_i`$，用最远位置归一化得到 $`y_i=a_i/a_m`$。当 $`m\to\infty`$ 时，Lean 证明了以下两个弱极限。

| 抽样方式 | 有限布局上的分布 | 极限在 $`0<y<1`$ 上的密度 |
| --- | --- | --- |
| 等概率抽取一个位置 | $`\frac1m\sum_i\delta_{y_i}`$ | $`\frac{2}{\pi}\sqrt{\frac{1-y}{y}}`$ |
| 按实际重置概率抽取位置 | $`\sum_i p_i\delta_{y_i}`$ | $`\frac{\pi}{2}\sin\!\left(\frac{\pi y}{2}\right)`$ |

两个极限在端点的质量都为零。等权抽样得到参数为 $`(1/2,3/2)`$ 的 Beta 分布，越靠近原点，其密度越高。实际重置的极限密度随距离递增。Lean 定理对每个连续测试函数给出相应的积分极限。[两条分布的联合定理](ResetSpan/MinimizingDistributions.lean) · [英文附篇 PDF](paper/asymptotics/brownian-span-asymptotics.pdf) · [LaTeX 源文件](paper/asymptotics/brownian-span-asymptotics.tex)

沿同一列极小化极限布局，等概率选一个位置，平均相对距离趋于 $`1/4`$。按实际重置概率抽样，平均相对距离趋于 $`2/\pi\approx 0.63662`$。两种抽样的方差分别趋于 $`1/16`$ 和 $`4/\pi-12/\pi^2`$。Lean 也给出了两个分布的所有非负整数阶极限矩。[两个分布的矩](ResetSpan/LayoutMoments.lean)

对任意相对距离 $`t\in[0,1]`$，落在该距离以内的实际重置概率趋于 $`1-\cos(\pi t/2)`$。取 $`t=2/3`$，极限恰为 $`1/2`$。[各距离的累积概率](ResetSpan/ResetThresholdLaw.lean)

## Lean 已核验的有限点数界

对每个 $`m\ge2`$，跨度满足

```math
\frac{m(m+1)-m\sqrt{m+1}}{3\log10}\le D_m\le200000(m-1)^2.
```

新的分母 $`3\log10`$ 将上一版分母为 $`3\log16`$ 的下界提高约 20.4%。两侧给出 $`D_m=\Theta(m^2)`$。每个 $`m`$ 都有可行布局，且 $`m`$ 个位置至多产生 $`m`$ 个不同的全局最优正速率。Lean 证明从指定模型的平均首达时间公式出发。[分布重置模型第二节](https://arxiv.org/html/2507.14483v1#S2)

## 复验

安装 [elan](https://github.com/leanprover/elan)、Git 和 Python 3 后，在项目根目录运行

```sh
./verify.sh
```

脚本使用锁定的 Lean 和 mathlib 版本，从源码构建、检查公理清单并重放核心模块。加上 `--full-replay` 可以逐个重放全部模块。

| 声明 | 证明内容 |
| --- | --- |
| [`ResetSpan.normalized_span_tendsto_mathlib`](ResetSpan/SharpSpanLimit.lean) | 原模型的最小跨度除以 $`m^2`$ 的精确极限 |
| [`ResetSpan.minimalSpan_airy_asymptotic`](ResetSpan/AiryPhysicalSpan.lean) | 原模型跨度的两项展开及 $`O(m\log m)`$ 余项 |
| [`ResetSpan.center_span_bounds`](ResetSpan/CenterBound.lean) | 有限点数的显式双边界 |
| [`ResetSpan.strengthened_span_bounds`](ResetSpan/Main.lean) | 前一版显式双边界 |
| [`ResetSpan.quadratic_growth`](ResetSpan/Main.lean) | 二次增长阶和充分大时的可行性 |
| [`ResetSpan.quadratic_construction`](ResetSpan/Main.lean) | 对每个 $`m\ge2`$ 的可行构造 |
| [`ResetSpan.no_excess_rates`](ResetSpan/Target.lean) | 不同全局最优速率个数的上界 |

公理审计列出三项 Lean 标准公理 `propext`、`Classical.choice` 和 `Quot.sound`。

给定任意正误差 $`\varepsilon`$，当 $`m\ge2`$ 且 $`m\ge2/\varepsilon^2`$ 时，归一化跨度至少为 $`(1-\varepsilon)/(3\log 10)`$。同一文件还证明 $`\liminf_{m\to\infty}D_m/m^2\ge1/(3\log10)`$。默认复验命令会编译这三条渐近推论并审计其公理。[有效阈值与下极限](Asymptotic.lean)

## 发布与验证记录

CI 构建有限点数的跨度界、两项渐近展开和布局的两个极限分布，并逐项核查公理依赖。[公理审计清单](Audit.lean)本地可运行 `./verify.sh --ci` 复现。 [查看自动验证记录](https://github.com/Aoireumhal/brownian-resetting-span/actions/workflows/lean.yml)

GitHub Actions 在提交 `6c8fb7b` 上重建了两个极限分布，全部 96 项声明通过公理审计。[本次构建与审计日志](https://github.com/Aoireumhal/brownian-resetting-span/actions/runs/46991625003/job/143859935220)

2026 年 12 月 2 日，GitHub Actions 在提交 `30eabb4` 上重新构建了原模型的两项展开，全部 81 项声明通过公理审计。[本次成功的验证日志](https://github.com/Aoireumhal/brownian-resetting-span/actions/runs/46979812253/job/143817545401)

本项目以 GitHub 研究稿发布。仓库未列出本稿的 arXiv 编号或独立同行评审报告。以下提交可用于追溯公开版本。首次公开前的逐步推导仅在有同期记录时才能还原。

- [首次公开证明与双语稿](https://github.com/Aoireumhal/brownian-resetting-span/commit/dcde612e3a07d802c21f548af5a35397951cdc4d)
- [证明归一化下极限并给出明确阈值](https://github.com/Aoireumhal/brownian-resetting-span/commit/62ea791da3ecb8e156a8e91b4b80a5e4855a0438)
- [加强中心估计及其导出的跨度界](https://github.com/Aoireumhal/brownian-resetting-span/commit/2baf162d024ba0701dd1438f2203f19de6deb8e7)
- [记录 62 项声明的公理审计](https://github.com/Aoireumhal/brownian-resetting-span/commit/d020ef1d4cd39f940649a2bac3bc3ceaf2262afd)

[完整提交历史](https://github.com/Aoireumhal/brownian-resetting-span/commits/main/) · [代码与稿件许可](LICENSE)

项目原创代码依 Apache-2.0 许可，原创论文、图和说明依 CC BY 4.0 许可。
