# Erdős 7 · 奇数互异覆盖系统

[原稿 PDF](odd-covering-results.pdf) · [原稿证明](proof.md) · [复算指南](REPRODUCE.md) · [原稿证明包 ZIP](https://github.com/IEadCa1/erdos-7/raw/refs/heads/main/archive/odd-covering-certificates.zip)

**研究草稿，欢迎复核。** 本项目研究有限个剩余类能否覆盖所有整数，其中模数均为大于 1 的互异奇数。研究利用了 OpenAI Codex 进行数学推导、程序编写、数值核验和材料整理。研究结论尚待同行评议。下文分别列出已由 Lean 核验的命题与计算辅助结论。

## 新增研究 · 逐点计价与小素数约束

[53 页中文论文](Erdos7-odd45.pdf) · [证明、源码与复算入口](odd45/README.md) · [Lean 核验](odd45/lean/README.md) · [原始研究包](archive/odd45/README.md) · [English methods note](odd45/methods.en.md)

设 $Q$ 为所有模数的最小公倍数，$\omega(Q)$ 为其不同素因子个数。新增研究假设 $v_3(Q)\le 2$ 且 $v_5(Q)\le 1$。在这个分支中，最小模数只能是 $3$。

| 在上述两个指数上限下 | Lean 已核验 | 计算辅助证明，待独立复核 |
|---|---:|---:|
| $\omega(Q)$ 的下界 | 52 | 171 |
| 再假设 $v_7(Q)=2$ | 62 | 351 |
| 必须出现的模数 | $3$ | $3,5,7,9,15,21$ |
| 必须整除 $Q$ 的奇素数 | 所有不超过 19 的奇素数 | 所有不超过 37 的奇素数 |

[形式化部分](odd45/formal.md)另有不加指数限制的 $45\mid Q$ 复证。在这两个指数上限下，[计算辅助部分](odd45/counts.md)还得到 $49\mid Q$、$121\mid Q$ 和 $Q\gt1.684\cdot10^{430}$。这些必要条件仍未排除整个分支。

**为什么要先观察位置？** 在同一张 170 个奇素数的表上，[向前传递检验](odd45/forward.md)用五种基本摆法证明，事先选定权重的这类比较即使自由选择全部 168 个实门槛，也无法排除一个特定形状。[三坐标检验](odd45/counts.md)先观察一个位置向量，再视需要观察另外两列，便能排除全部形状。

## 原稿主要结论

假设这样的覆盖存在。记模数集为 $\mathcal D$，将模数排为 $m_1 \lt m_2 \lt \cdots$，用 $Q$ 表示所有模数的最小公倍数。草稿给出的计算辅助必要条件包括

$$
Q \gt 10^{18}, \qquad m_2\le 33.
$$

若 $m_1\ge 9$，则前四个模数必须为 $9,11,13,15$，第五个模数为 $17$ 或 $19$。模数 $21$ 和 $27$ 也必须出现，且 $a_{27}\not\equiv a_9\pmod 9$。这个分支尚未被完全排除，[Erdős 问题 7](https://www.erdosproblems.com/7) 仍未由本工作解决。

| 最小模数 | 第二小模数 | 不同素因子个数的下界 | 最小公倍数的限制 |
| --- | --- | --- | --- |
| 3 | $\le 33$ | — | $Q \gt 10^{18}$ |
| 5 | $\le 15$ | 25 | $Q \gt 10^{38}$ |
| 7 | $\le 13$ | 65 | $Q \gt 10^{132}$ |
| 9 | $=11$ | 301 | $Q \gt 10^{845}$ |

[有限高度证明](period/README.md)说明怎样排除 $Q\le10^{18}$ 的全部情形。[联合比较证明](grid/README.md)给出强制出现的模数、素数幂整除条件和分支核验数据。[Shin 工作稿的复算记录](shin-replay.md)单独说明 $315\mid Q$ 的外部依据及复核范围。

## 快速复算

新增研究的短证明只需 Python 3.10 或更新版本的标准库。第二行重放已导出的证明，另需 Lean 4.37.1。第三行运行包括 171 与 351 下界在内的主整数检验，需要支持 C++17 和 `__int128` 的 GCC 或 Clang。请在仓库根目录运行。

~~~sh
python3 -B odd45/short.py
python3 -B odd45/lean/replay.py
python3 -B odd45/verify_all.py
~~~

[下载仓库 ZIP](https://github.com/IEadCa1/erdos-7/archive/refs/heads/main.zip) · [获取原始研究包和 Lean 包](archive/odd45/README.md) · [完整整数核验记录](odd45/verification.txt)

### 原稿复算

从仓库根目录运行。短版使用 Python 3.10 或更高版本的标准库，排除 $Q\le10^{16}$ 的情形。

~~~sh
python -B period/check.py --short
~~~

完整检验还需要支持 C++17 和 `__int128` 的 GCC。请保留 Python 断言。运行时间因机器而异。

~~~sh
python -B period/check.py
python -B verify.py
python -B grid/check.py
python -B grid/bounds.py
~~~

参见[本地复算日志](verification.txt)、[交叉检查](crosschecks/README.md)和[文件校验清单](SHA256SUMS.txt)。仓库中 Markdown 的公式分隔符已调整为 GitHub 显示格式。原始证明包保留交付时的文件和内部校验清单。

## English summary

This repository contains an AI-assisted research draft on [Erdős problem 7](https://www.erdosproblems.com/7). It proposes necessary conditions for a covering of the integers by residue classes with distinct odd moduli greater than one. The draft gives a computer-assisted exclusion for $Q\le10^{18}$, a bound of 33 on the second-smallest modulus, and additional restrictions when the minimum modulus is 9.

The [Odd45 study](odd45/methods.en.md) assumes $v_3(Q)\le2$ and $v_5(Q)\le1$. Its Lean development forces modulus 3 and at least 52 distinct prime factors, or 62 when $v_7(Q)=2$. Separate computer-assisted arguments raise these bounds to 171 and 351 respectively. A forward comparison explains the role of observing positions before choosing weights. The stronger computational claims await independent review.

The original manuscript and proof notes are in Chinese. The Python and C++ verifiers run locally. The recorded checks concern the arithmetic certificates. The mathematical reductions remain open to independent review.
