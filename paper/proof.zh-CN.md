# 多个最优布朗重置速率共存需要多大的空间跨度

[English](proof.en.md) · [项目与复验](../README.zh-CN.md)

## 模型与定理

一维布朗粒子的扩散系数取为 1，在原点被吸收。它从互不相同的正位置 $a_1,\ldots,a_m$ 中随机起步，遇到独立泊松时钟触发重置时，也按同一分布抽取位置。各位置的概率 $p_i$ 严格为正且总和为 1。记重置速率为 $r=q^2>0$，定义

$$
F(q)=\sum_{i=1}^m p_i e^{-a_iq},\qquad T(q)=\frac{1-F(q)}{q^2F(q)}.
$$

从 $a_i$ 出发的首达时间的拉普拉斯变换为 $e^{-a_iq}$。一次尝试在重置之前吸收的概率为 $F(q)$，到吸收或重置为止的期望时长为 $(1-F(q))/r$。更新方程给出平均搜索时间 $T(q)$。Lean 从这个公式开始证明。布朗首达和重置模型见[分布重置论文第二节](https://arxiv.org/html/2507.14483v1#S2)，该文也给出了两个最优速率共存的例子。[两点随机重置](https://arxiv.org/abs/2311.11897)已有专门研究。

令 $D_m$ 为所有恰有 $m$ 个位置且在 $q>0$ 有 $m$ 个不同全局最优值点的布局，其位置跨度 $\max_i a_i/\min_i a_i$ 的下确界。将所有位置乘以 $c>0$ 后，新目标函数为 $c^2T(cq)$，跨度比和全局最优点数量保持不变。

**定理。** 对每个整数 $m\ge2$，

$$
\frac{m(m+1)-m\sqrt{m+1}}{3\log16}\le D_m\le200000(m-1)^2.
$$

因此 $D_m=\Theta(m^2)$。每个这样的 $m$ 都有可行布局。另一方面，任何具有 $m$ 个位置的布局至多有 $m$ 个不同的全局最优正速率。

## 1. 零点计数与全局最优性

给定目标时间 $C$，令 $H(q)=1-(1+Cq^2)F(q)$，并记 $g(t)=\sum_i p_i\min(t,a_i)$。函数 $H(q)/q^2=F(q)(T(q)-C)$ 是带符号测度 $g(t)\,dt-C\sum_i p_i\delta_{a_i}$ 的拉普拉斯变换。依次施加每个 $(\partial_q+a_i)^2$ 后，原子项全部被消去，只剩密度为 $g(t)\prod_i(t-a_i)^2$ 的严格正的积分。

每个一阶算子等于先乘 $e^{a_iq}$、求导再除以同一个正因子。由罗尔定理，按重数计，每步至多损失一个零点。因此 $H$ 在正轴上的零点总重数至多为 $2m$。若找到 $m$ 个不同的二重接触点，每个都恰好是二重零点，正轴上没有其他零点，符号也不发生改变。由 $H(q)\to1$ 可知 $T(q)\ge C$，这些接触点恰是全局最优点。形式化版本使用带权符号交替，见 [Saturation.lean](../ResetSpan/Saturation.lean)。

## 2. 任意可行布局的二次下界

设 $a=\min_i a_i$、$B=\max_i a_i$，最优点为 $q_1<\cdots<q_m$，最优时间为 $C>0$。函数 $H$ 是整函数，且 $H(0)=0$。每个 $q_i$ 都是二重零点。对 $n\ge2$、$u>0$，直接求导得

$$
\frac{d^n}{dq^n}\big[(1+Cq^2)e^{-uq}\big]
=\frac{(-u)^n}{u^2}e^{-uq}\big[u^2+C((uq-n)^2-n)\big].
$$

对原点及前 $k$ 个最优点反复用罗尔定理，$H^{(2k)}$ 必在 $(0,q_k]$ 取零。若 $Bq_k<2k-\sqrt{2k}$，在该区间内上式对每个支点都严格同号，矛盾。因此 $Bq_k\ge2k-\sqrt{2k}$。求和并用柯西–施瓦茨不等式得

$$
B\sum_{k=1}^m q_k\ge m(m+1)-m\sqrt{m+1}.
$$

驻点方程为 $q(-F'/F)=2(1-F)$，因此 $q_i<2/a$。取 $S=6/a$，设 $U(w)=(1+w)^2H(S(1+w))$。在 $|w|\le1$ 上记 $v=\Re(1+w)$、$s=|1+w|^2$，则 $s\le2v$、$s\le4$。由概率非负及 $C$ 的全局最优性，

$$
|F(S(1+w))|\le F(Sv)\le(1+CS^2v^2)^{-1}.
$$

当 $v>0$，$|U(w)|$ 至多为 $s+s(1+CS^2s)/(1+CS^2v^2)\le8$，因为第二项是 $s$ 与 $s^2/v^2$ 的加权平均。$v=0$ 时，$U=0$。在圆心，$F(S)\le e^{-3}F(S/2)$ 给出 $U(0)\ge1-4e^{-3}>1/2$。

依次除去每个零点 $q_i/S-1$ 所对应的两份 Blaschke 因子，所得函数仍解析。边界上每个因子的模为 1，最大模原理给出

$$
\frac12\le8\prod_{i=1}^m(1-q_i/S)^2\le8\exp\left(-2\sum_{i=1}^m q_i/S\right).
$$

于是 $a\sum_i q_i\le3\log16$。与前面的下界相除，再对布局取下确界即得结论。见 [SharpPrefix.lean](../ResetSpan/SharpPrefix.lean)、[DoubleBlaschke.lean](../ResetSpan/DoubleBlaschke.lean) 和 [DoubleContact.lean](../ResetSpan/DoubleContact.lean)。

## 3. 在二次跨度内实现全部最优速率

令 $k=m-1$，$L=200k$，$\varepsilon=1/(10^5k)$。为慢速接触保留支点 1，暂设概率 $p_0\in[0.995,1]$，并限制 $C\in[1.4,1.6]$。高速接触靠近 $q=1/\varepsilon$，慢速接触位于 $q\in(1,3)$。令 $s=\varepsilon q$。先从目标变换 $1/(1+Cq^2)$ 扣除支点 1 的贡献，再除以 $\varepsilon^2$。在 $s=1$ 处匹配前 $2k$ 个泰勒系数。由正弦的拉普拉斯变换和交替求导符号，得到多项式矩泛函

$$
\mathcal L(P)=\int_0^\infty P(y)e^{-y}\frac{\sin(\varepsilon y/\sqrt C)}{\varepsilon\sqrt C}\,dy
-p_0\varepsilon^{-2}e^{-1/\varepsilon}P(1/\varepsilon).
$$

### 正矩与空间控制

记 $w(y)=ye^{-y}$，$N(P)=\int_1^{k+1}|P|w$。将 $[1,k+1]$ 平分为 $2(2k+1)$ 段，每段长 $h\ge1/6$。从交替的 $2k+1$ 段中各选一点，使 $|P|\le e^{k+1}N(P)/h$，两点间距至少为段长乘所选点序号差。对次数不超过 $2k$ 的 $P$ 作 Lagrange 插值，可得 $y\ge200k$ 时

$$
|P(y)|\le6e^{k+1}(18y/k)^{2k}N(P)\le e^{y/4}N(P).
$$

最后一步先在 $y=200k$ 比较对数，再比较导数。截去 $L$ 之后的积分以及扣除远端原子，两者误差之和小于 $0.01N(P)$。在 $[0,L]$ 上，正弦密度介于 $0.60w$ 与 $0.72w$ 之间。因此，对次数不超过 $2k$、在 $[0,L]$ 非负的非零多项式，$\mathcal L(P)$ 严格为正，且介于 $0.59\int_0^L Pw$ 和 $0.73\int_0^L Pw$。对有符号多项式，上界为 $0.73\int_0^L\max(P,0)w$。若 $P$ 在整个正半轴非负，同一估计还给出

$$
\frac12\int_0^\infty Pw\le \mathcal L(P)\le \int_0^\infty Pw.
$$

由 Gram 矩阵的正定性可构造与所有低次多项式正交的首一 $k$ 次多项式。其在 $(0,L)$ 内必有 $k$ 个单根，否则乘上所有区间内奇重根各出现一次的多项式，即可得到恒定非零符号的低次正交测试，造成矛盾。取这些根为节点 $y_j$。将一个次数至多 $2k-1$ 的多项式除以该正交多项式，再对余式插值，可得精确 Gauss 求积。用 $Q_j$ 表示节点的 Lagrange 基多项式，每个权重为 $w_j=\mathcal L(Q_j^2)>0$。[NIST DLMF 求积公式](https://dlmf.nist.gov/3.5#v)

为控制最小节点，对权 $yw(y)$ 取归一正交多项式 $R_j$。对 $(y^2e^{-y}R_j^2)'$ 积分，并利用 $R_j'$ 的低次正交性，得到 $\int wR_j^2=1/2$。将次数至多 $k-1$ 的多项式 $P$ 在此基展开，逐点用柯西–施瓦茨不等式后积分，有 $\int wP^2\le(k/2)\int ywP^2$。代入 $Q_j$ 后，

$$
y_j=\frac{\mathcal L(yQ_j^2)}{\mathcal L(Q_j^2)}\ge1/k.
$$

对 $e^y$ 在全部节点作匹配函数值及一阶导数的 Hermite 插值。余项带有因子 $\prod_j(y-y_j)^2$，所以插值多项式在正半轴不超过 $e^y$。将此多项式代入有符号多项式的上界，得高速组总概率至多为 $0.73\varepsilon^2L^2/2<2\cdot10^{-6}$。此时高速组的位置和概率分别为 $\varepsilon y_j$ 和 $\varepsilon^2w_j e^{y_j}$。

### 分离接触点并调出慢速最优点

令 $b=1/\varepsilon$。把高速接触分到 $s_j=1+j\delta$，其中 $0\le j<k$。在模 $\prod_{j=0}^{k-1}(X-j\delta)^2$ 的多项式代数中，令 $B_\delta$ 表示乘 $X$。在重复节点的 Newton 基下，它的对角项为 $0,0,\delta,\delta,\ldots$，次对角项均为 1。以 $e_0$ 表示常数 1，匹配方程为

$$
[b^{-2}I+C(I+B_\delta)^2]\left[\sum_i w_i e^{-y_iB_\delta}e_0+p_0b^2e^{-b}e^{-bB_\delta}e_0\right]=e_0.
$$

当 $\delta=0$，矩阵幂零，方程等价于原先的矩匹配。当 $\delta>0$，逐点取函数值和导数就得到指定位置的精确二重接触。矩阵指数保证方程跨 $\delta=0$ 仍光滑。对权重及节点的雅可比由一个可逆三角因子与一个合流 Vandermonde 因子构成。后者的可逆性可用 $(X-y_i)Q_i^2$、$Q_i^2$ 依次测试，排除一阶导数和函数值之间的非零线性关系。

隐函数定理和参数矩形的紧性给出统一的小 $\delta>0$，使排序后的高速节点互异、处于 $(1/(2k),2L)$，总概率处于 $(0,0.001)$。两组局部解在交叠区必须一致。两组高速变换之差至多有 $2k$ 个不同的指数项，却有 $k$ 个二重零点。非零的 $n$ 项实指数和至多有 $n-1$ 个实零点（按重数计），可由加权求导和罗尔定理归纳。

固定 $C$ 时，$p_0=0.995$ 与 $p_0=1$ 处的总概率分别小于和大于 1。归一化解唯一。任意两个归一化变换之差至多含 $2k+1$ 个指数项，除高速部分的 $k$ 个二重零点外，还在 $q=0$ 取零。紧性与唯一性给出归一化参数随 $C$ 连续变化。

在 $[1,3]$ 上取 $(1+Cq^2)F(q)-1$ 的最大值。靠 $0.995e^{-q}\le F(q)\le e^{-q}+0.001$ 可验证：$C=1.4$ 时最大值为负，$C=1.6$ 时在 $q=1.5$ 已为正，且两个窗口端点始终为负。由连续性可调到恰好在内部出现二重接触。合并 $k$ 个高速接触，第 1 节的零点计数给出恰好 $m$ 个全局最优速率。

最大支点是 1，最小支点大于 $\varepsilon/(2k)=1/(2\cdot10^5k^2)$。故跨度不超过定理的上界。

## 形式化入口与开放问题

在项目根目录运行 `./verify.sh` 可重新构建、审计公理并重放核心模块。矩估计和求积见 [PositiveMoment.lean](../ResetSpan/PositiveMoment.lean) 与 [GaussPack.lean](../ResetSpan/GaussPack.lean)，光滑匹配和参数选取见 [Newton.lean](../ResetSpan/Newton.lean) 与 [GlobalSelection.lean](../ResetSpan/GlobalSelection.lean)。加强双边界、构造和增长阶分别为 [Main.lean](../ResetSpan/Main.lean) 中的 `ResetSpan.strengthened_span_bounds`、`ResetSpan.quadratic_construction` 和 `ResetSpan.quadratic_growth`。这些主声明的公理依赖为 `propext`、`Classical.choice` 和 `Quot.sound`。

$D_m/m^2$ 是否收敛？可能的极限值是多少？接近最小跨度的布局与权重具有怎样的结构？这些问题仍然开放。
