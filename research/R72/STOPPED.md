# R72 供独立复核的提前停止傅里叶估计

本附记为纸面证明草案。所用完整导子输入来自 R70 本地 [CollatzPosDens](../CollatzSections/CollatzPosDens) 分析目录。新增的截断过程尚未形式化。以下始终保留完整模数的颜色、三角形、权重和距离，只把实际收取奖励的最后一列提前。

## 一、命题

用 R71 的几何随机词记号。给定模深度 n、词长 u≤n、模 3^n 的单位频率 ξ 和任意 |γ|≤1 的总指数函数。令

    J=⌊n/2⌋，H=⌊u/2⌋，R=J−H，
    A=21193/10000，L=max(Dstar(o),8(R+1))。

在 J≥L+3 时，拟证

    |𝔼 e(ξβ_u/3^n) γ(E_u)| ≤ (L/(J−7/2))^A，

其中 e(t)=exp(2πit)。[Dstar 的精确值](../CollatzSections/CollatzPosDens/Transfer/S02DstarEq.lean) 小于 2^150。直接调用自然深度的 FourierDecay 定理不足以给出此命题。

## 二、一个只到 H 为止的过程

条件于前 H 对字母各自的和，以及可能剩余的末字母。γ 已固定。每对内部的拆分独立且等概率，偏移和中该对第二项只依赖已固定的累计和，第一项形成与 [ChFrontPascal](../CollatzSections/CollatzPosDens/CharSum/ChFrontPascal.lean) 同样的因子。故可按 [ChFrontEnd](../CollatzSections/CollatzPosDens/CharSum/ChFrontEnd.lean) 的逐因子比较，以上界替代前 H 个原始因子。这里每个因子的角度按 n 算，只有乘积长度改为 H。

从一列已闭合的块端点 p 出发，取无限独立的后续配对和，定义 F(p) 为以下期望。若 j(p)>H 则为 1。否则先乘该点白因子 w(p)，然后乘后续每个原始字母落在列 ≤H 时的完整奖励因子 exp(−z_* R_c)。从 H 之后再抽样仅为定义完整块和越界事件，因子一律取 1。因子均在 [0,1]。按第一个闭合字母 4 或 5 分组得到

    所求模长 ≤ 𝔼 F(B₁)，

B₁ 为首块位移。首块若越界，已观测部分的乘积至多 1。未越界时，末字母能支付 w，余项至多 1，见 [ChBlockReward](../CollatzSections/CollatzPosDens/CharSum/ChBlockReward.lean)。同理在 j(p)≤H 时 F(p)≤w(p)𝔼F(p+B₁)。

## 三、按完整距离反向归纳

设 m=J−j(p)，K=L^A。要证明 F(p)≤K max(m,1)^(−A)。m≤L 直接用 1。对 m>L 的每个点，停止位置离它至少 m−R≥7m/8。所有块的横向位移为正，以下续点总可用归纳界。归纳以 F 的绝对上界为基准，不要求截断后的加权最大值有任何额外下界。

**白点。** 用上一节的首块不等式及 [MoCase1](../CollatzSections/CollatzPosDens/Monotone/MoCase1.lean) 给出的水平等待时间矩估计。除去 K m^(−A)，所得比值至多 exp(−z_*+χ_*/2)<1。首块越过 H 时仍有 F=1≤K max(m−advance,1)^(−A)。

**黑点的共同处理。** 与 [C3PaidPassage](../CollatzSections/CollatzPosDens/Case3/C3PaidPassage.lean) 相同，先抽至纵坐标首次超过 gap 的完整块，再抽独立新块。观察第 p₀ 个新块的终点 y，横向总推进为 v。对下述异常事件，直接用原始未折扣概率上界。对其余事件均有 v<7m/8，因每步向右，整段都未越界。首次通过部分的全部折扣正好形成 paid passage 权重。再收前 p₀−1 个新块的完整奖励，用最后一块的闭合字母支付 y 处的白因子。其后独立，故剩余因子由 F(y) 给出。具体为

    F(p) ≤ Pr_raw(Bad) + ∫_{Badᶜ} exp(−z_* N_{p₀−1}) F(y) dμ_paid。

这里黑点的 w(p)=1。异常事件必须只依赖通过位移和前 p₀ 个新块；以下两处均满足。若使用有 J 个新块的原积分，可补齐其余独立块。以上是对 [C3Continuation](../CollatzSections/CollatzPosDens/Case3/C3Continuation.lean) 的截断改写。不能在异常事件上收取 H 之后的奖励，也不能在首次通过后立即把未支付的白因子插入。

**小 gap。** 对应 [C3NeartopPaid](../CollatzSections/CollatzPosDens/Case3/C3NeartopPaid.lean)，p₀=1。异常事件为首次通过横移超过 gap/4+m/4096 或首新块横移超过 m/4096。其原始概率乘 m³ 小于 2^(−20)。其余 v≤m/2+m/2048<7m/8。原引理对这部分的 paid 质量与 (m/(m−v))^A 乘积给出上界 999/1000。异常贡献归一化后 ≤m^A Pr_raw(Bad)/K≤2^(−20)。和小于 1。

**大 gap。** 对应 [C3Case3](../CollatzSections/CollatzPosDens/Case3/C3Case3.lean)，p₀=P_*(o)。取原异常事件 v≥317m/400。其余 v<317m/400<7m/8。由 [C3BadMass](../CollatzSections/CollatzPosDens/Case3/C3BadMass.lean)，m^A Pr_raw(Bad)<1/8000，这个原始概率界正是所需，无须由 paid 质量反推。其余部分使用原来的 Low 去掉 Bad 后的积分界，以及 paid 总质量上界。具体地，令 w₀=1/P_W，c=c_cont，则归一化贡献至多

    1/8000 + (c−w₀) ∫_{Low∖Bad} exp(−z_*N_{p₀−1}) dμ_paid
            + w₀ μ_paid(全部)。

原有积分引理只涉及固定完整颜色和路径，与 F 无关。以上由 [原预算](../CollatzSections/CollatzPosDens/Transfer/S02BudgetLem.lean) 控制在 1 以下。异常概率已占用该预算中的 1/8000 一项，只计一次。

最后按 [ChPrimitiveDecay](../CollatzSections/CollatzPosDens/FourierDecay/ChPrimitiveDecay.lean) 的首块水平边缘分布求和，使用同一逆矩上界 (J−7/2)^(−A)，得到命题。

## 四、R72 代入与独立审查重点

置 n=l−r，u=N−r，N<l≤Q。由 [核算](constants.py)，L<2^165、J−7/2>2^331，所以 ε≤2^(−166A)<2^(−351)。此处没有用到 rStation 48 的统一起效常数。

建议复核者集中攻击第二节的截断原始奖励与闭合字母衔接，第三节异常事件与独立尾部的可测性，以及原有 Low 积分界是否暗含对未截断续函数的依赖。纸面推导有待独立审查，Bridge.lean 并未核验本附记。
