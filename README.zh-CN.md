# Collatz 问题的显式前驱计数与逆路径

[English](README.md) · [R130 预发布版](https://github.com/aaddbda/collatz-explicit-density-e146/releases/tag/r130-rc4) · [英文论文 PDF](research/FirstEntries/Paper.pdf) · [验证进度](research/FirstEntries/VERIFY.md)

给定一个目标整数，有多少起点能在规定步数内到达它？如果还要求轨道第一次进入某个区间时就落在指定目标上，能保证多少个起点？本仓库收录这些问题的显式下界、逆路径构造、Lean 4 证明和复现记录。

| 成果 | 已归档 | 尚未确认 |
|---|---|---|
| [R130 RC4](https://github.com/aaddbda/collatz-explicit-density-e146/releases/tag/r130-rc4) | 同机 Windows Lean + 声明/公理审计 + 16 线程 Nanoda，及 Linux Nanoda | 第三方干净源码重建与 Linux `bwrap` Comparator |
| [Direction2 RC2](https://github.com/aaddbda/collatz-explicit-density-e146/releases/tag/d2-410694-rc2) | Lean 与 Nanoda 分机通过 | 干净环境重建 |
| R70 / R99 | 历史研究快照 | 本轮未做冷构建 |

CI 核对算术、来源和归档记录，不运行内核重放。

## Direction2 · Lean 与 Nanoda 分机已通过

[源码与审计记录](research/Direction2-410694/) · [生成分片与预发布版](https://github.com/aaddbda/collatz-explicit-density-e146/releases/tag/d2-410694-rc2)

指数 **410694** 对应到达 1 的双时钟计数下界。81 个分片已有编译记录，同一份 `Solution410694.ndjson` 导出已分别通过 [Linux Nanoda](research/Direction2-410694/evidence/nanoda/D2.log) 与 [Windows Lean `leanchecker`](research/Direction2-410694/evidence/leanchecker/kernel.log)（[回执摘要](research/Direction2-410694/evidence/leanchecker/SUMMARY.txt)，耗时 21 小时 29 分 11 秒、峰值内存 5.959 GiB）。干净第三方环境端到端重建仍待验证。R130 另行研究指定目标的首次进入。

**R130 RC4 双内核与声明审计验收（2026 年 12 月 24 日）。** 同一份 `Solution130.ndjson` 导出已通过同机 Windows 官方 [声明与公理审计](research/FirstEntries/evidence/leanchecker/statement_audit.log)（全部 3 条目标定理类型 DAG 逐字一致，仅依赖 `[propext, Quot.sound, Classical.choice]`）、[Windows Lean `leanchecker`](research/FirstEntries/evidence/leanchecker/kernel.log)（[回执摘要](research/FirstEntries/evidence/leanchecker/SUMMARY.txt)，墙钟 `54,836.353 s` / `15 小时 13 分 56 秒`，峰值内存 `5.922 GiB`）、[16 线程 Windows Nanoda](research/FirstEntries/evidence/nanoda-windows/SUMMARY.txt)（`EXIT=0`，墙钟 `18,230.561 s` / `5 小时 03 分 51 秒`），以及此前 [Linux Nanoda 重放](research/FirstEntries/evidence/nanoda/R130.log)。第三方干净源码重建与 Linux `bwrap` Comparator 端到端退出仍待完成。这些结果没有证明 Collatz 猜想，也不主张改进专门针对目标 1 的最佳界。

## R130 的三条计数下界

设 $`Q=2^{764137}`$，$`H=2^{425280}`$。下表只统计开区间 $`(N/3,N)`$ 内的奇数起点。目标均为不被 3 整除的正整数。普通轨道逐步执行 Collatz 运算，加速轨道从一个奇数跳到下一个奇数。

| 计数要求 | 目标条件 | 起算条件 | 满足要求的起点数至少为 |
| --- | --- | --- | --- |
| 加速轨道首次进入 $`[1,B]`$ 时落在 $`b`$，普通轨道也命中 $`b`$ | $`b`$ 为奇数且 $`b\le B`$ | $`N\ge QB`$ | $`N/(HB)`$ |
| 普通轨道首次进入 $`[1,B]`$ 时落在 $`b`$ | $`b\le B<2b`$，允许偶数 | $`N\ge 22Qb`$ | $`N/(22Hb)`$ |
| 普通轨道命中 $`u`$，加速轨道命中 $`u`$ 的奇部 | $`u`$ 可奇可偶 | $`N\ge Qu`$ | $`N/(Hu)`$ |

三条结论都有步数限制。第一行仅要求加速轨道满足首次进入条件，第三行对两种轨道都没有首次进入要求。例如取 $`u=20`$，第三行保证同一批起点的普通轨道会到达 20，加速轨道会到达 5。

[中文导读](research/FirstEntries/ZH.md) · [含步数上界的 Lean 声明](research/FirstEntries/sources/R130/Audit130.lean) · [论文正文](research/FirstEntries/Paper.md) · [LaTeX 源码](research/FirstEntries/Paper.tex)

## 其他成果及适用范围

| 成果 | 结论与限制 | 复核入口 |
| --- | --- | --- |
| E146、E135 | 对每个不被 3 整除的正目标，将下密度界中三层指数塔的顶层参数从 163 降至 146，后续降至 135。对数时间系数 10.46 和 3.4881 保持不变。 | [E146 论文](paper/collatz_explicit_density_e146.pdf) · [上游 PR #6](https://github.com/AxiomMath/CollatzPositiveDensity/pull/6) · [E135 参数表](research/E135/TABLE.md) |
| R70 | 在每个指定的有限等差数列中，超过 $`2^{-119}`$ 比例的目标享有双层指数界。好目标集合对所有计数截点同时有效，**不保证包含首项** $`i=0`$。下界分母还含目标因子 $`u^{25/11}`$。 | [论文](research/CollatzSections/paper/main.pdf) · [11 条声明与论文对照](research/DECLARATIONS.md) |
| R99 | 有限剩余类模型上的质量估计。由此推到整数轨道的密度下界仍需额外论证。 | [独立审校分支](https://github.com/aaddbda/collatz-explicit-density-e146/tree/review-r99-finite-mass/research/FiniteMass) |
| R114 | 对每个与 3 互素的奇起点，在路径等长、总指数相同、单步指数至多 24 的条件下，给出不同归一化余数的数量下界。Lean 与 Nanoda 已接受同一份导出。 | [中文导读](research/SynchronizedPaths/中文导读.md) · [独立发布版](https://github.com/aaddbda/collatz-support-841/releases/tag/v1.0.0) |

## 如何复核

本仓库保存论文、实验脚本、验证日志和部分 Lean 源码。E146 与 E135 的完整证明在[独立 Lean 仓库](https://github.com/aaddbda/CollatzPositiveDensity)，复核 E135 请使用 [e135-v1](https://github.com/aaddbda/CollatzPositiveDensity/tree/e135-v1)。

在 Linux 上使用 Python 3.11 或更高版本，从本仓库根目录运行以下轻量检查。第一条命令假设相邻目录中已有 Lean 仓库的完整克隆，包含 E135 标签和 E146 分支历史。

```bash
# 检查参数、源码清单、存档摘要和 R130 论文数据
bash research/review.sh ../CollatzPositiveDensity

# 单独检查 R130 构建环境，包括可用内存、线程设置和沙箱权限
(cd research/FirstEntries && bash rebuild.sh --preflight)
```

以上命令均不会重放完整证明。完整复验请分别参阅 [R130 验证说明](research/FirstEntries/VERIFY.md) 和 [早期成果复现指南](research/REPLAY.md)。

[证据索引](research/EVIDENCE.md) · [上游来源与修改清单](research/NOTICE.md) · [实验脚本](scripts/) · [E146 验证记录](verification/) · [Apache 2.0 许可证](LICENSE)

研究草稿、代码和检查工作有 AI 辅助。仓库中的本地验证记录不代表上游已接受相关提交或论文已通过同行评审。
