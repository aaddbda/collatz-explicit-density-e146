# R130 指定首次落点的双时钟估计

**R130 RC4 双内核与声明审计验收（2026 年 12 月 24 日）。** 同一份 `Solution130.ndjson` 已通过同机 Windows [声明与公理审计](evidence/leanchecker/statement_audit.log)（3 条目标定理类型 DAG 逐字一致，仅依赖 `[propext, Quot.sound, Classical.choice]`）、[Windows Lean `leanchecker`](evidence/leanchecker/)（`15 小时 13 分 56 秒`，峰值 `5.922 GiB`）、[16 线程 Windows Nanoda](evidence/nanoda-windows/)（`EXIT=0`，`5 小时 03 分 51 秒`），以及原 [Linux Nanoda 重放](evidence/nanoda/R130.log)。第三方干净源码重建与 Linux `bwrap` Comparator 端到端退出仍待完成。[验证记录](VERIFY.md) · [英文 PDF](Paper.pdf) · [LaTeX 源码](Paper.tex) · [Markdown](Paper.md)

令 $`Q=2^{764137}`$，$`H=2^{425280}`$。目标是正整数且不被 3 整除，起点均为开区间 $`(N/3,N)`$ 内的奇数。三条结论对首次进入的要求不同。

1. 对奇数 $`b\le B`$，当 $`N\ge QB`$，至少 $`N/(HB)`$ 个起点沿加速轨道在规定时限内首次进入 $`[1,B]`$ 并落在 $`b`$。同一批起点沿普通轨道也能限时命中 $`b`$，普通命中无需首次。
2. 对 $`b\le B<2b`$，允许偶目标。当 $`N\ge22Qb`$，至少 $`N/(22Hb)`$ 个起点沿普通轨道限时首次进入并落在 $`b`$。
3. 对指定目标 $`u`$，当 $`N\ge Qu`$，至少 $`N/(Hu)`$ 个起点沿普通轨道命中 $`u`$、沿加速轨道命中其奇部。两者均有时限，均无需首次。

[形式化声明](sources/R130/Audit130.lean) 给出了每条结论的时间系数和对数分母。研究改进的是通用目标的显式常数，不主张刷新目标 1 的专用界，也没有证明 Collatz 猜想。

运行 `bash rebuild.sh --preflight` 可以在长时间构建前检查工具、可用内存、线程设置及沙箱权限。预检不会编译或重放证明。

## 主分支复现更新

[工具下载与哈希核对](EXPORTS.md) · [预检和重建](VERIFY.md)

RC4 标签保持原样。当前主分支对 1–16 个线程要求至少 24 GiB 有效可用内存，17–38 个线程要求至少 64 GiB。预检取主机和各级可见 cgroup v2 剩余额度的最小值。默认虚拟地址空间上限 96 GiB，不会预分配这些内存。门槛是保守策略，无法保证完整重放一定成功。

导出哈希不同会默认停止并保存 export.diff。审阅差异后可在新目录用 ALLOW_EXPORT_DIFF=1 另行重放。此选项保留文件完整性、审计和内核检查。export-match.txt 为 no 的运行不能记作 RC4 逐字节复现。
