# 布朗重置的最小空间跨度

[中文证明 PDF](paper/proof.zh-CN.pdf)

[English](README.md) · [阅读证明](paper/proof.zh-CN.md)

布朗粒子的初始位置和每次重置的位置，都从同一份分布的 $`m`$ 个不同正位置中抽取。若要求恰好出现 $`m`$ 个不同的全局最优重置速率，最远位置与最近位置之比的下确界 $`D_m`$ 对每个 $`m\ge2`$ 满足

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
| [`ResetSpan.center_span_bounds`](ResetSpan/CenterBound.lean) | 上面的显式双边界 |
| [`ResetSpan.strengthened_span_bounds`](ResetSpan/Main.lean) | 前一版显式双边界 |
| [`ResetSpan.quadratic_growth`](ResetSpan/Main.lean) | 二次增长阶和充分大时的可行性 |
| [`ResetSpan.quadratic_construction`](ResetSpan/Main.lean) | 对每个 $`m\ge2`$ 的可行构造 |
| [`ResetSpan.no_excess_rates`](ResetSpan/Target.lean) | 不同全局最优速率个数的上界 |

公理审计列出三项 Lean 标准公理 `propext`、`Classical.choice` 和 `Quot.sound`。$`D_m/m^2`$ 是否收敛、若收敛其极限值，以及接近最小跨度的布局结构，仍有待确定。

给定任意正误差 $`\varepsilon`$，当 $`m\ge2`$ 且 $`m\ge2/\varepsilon^2`$ 时，归一化跨度至少为 $`(1-\varepsilon)/(3\log 10)`$。同一文件还证明 $`\liminf_{m\to\infty}D_m/m^2\ge1/(3\log10)`$。构建后运行 `lake env lean Asymptotic.lean`。[有效阈值与下极限](Asymptotic.lean)

本项目使用 AI 辅助推导和写作。复验记录列出机器检查的范围，本仓库发布研究稿。
