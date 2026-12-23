# Erdős 7 · 奇数互异覆盖系统

[中文研究札记 PDF](odd-covering-results.pdf) · [证明与结果汇总](proof.md) · [复算指南](REPRODUCE.md) · [完整证明包 ZIP](https://github.com/IEadCa1/erdos-7/raw/refs/heads/main/archive/odd-covering-certificates.zip)

**研究草稿，欢迎复核。** 本项目研究有限个剩余类能否覆盖所有整数，其中模数均为大于 1 的互异奇数。研究利用了 OpenAI Codex 进行数学推导、程序编写、数值核验和材料整理。数学论证尚未经过同行评议或证明助理的形式化验证。

## 主要结论

假设这样的覆盖存在。记模数集为 $\mathcal D$，将模数排为 $m_1 \lt m_2 \lt \cdots$，令 $Q=\operatorname{lcm}(\mathcal D)$。草稿给出的计算辅助必要条件包括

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

The manuscript and proof notes are in Chinese. The Python and C++ verifiers run locally. The recorded checks concern the arithmetic certificates. The mathematical reductions remain open to independent review.
