# 奇数互异覆盖系统的必要条件

先读 [12 页中文札记](odd-covering-results.pdf) 或 [结论与一维证明](proof.md)。原命题的假设为有限个剩余类覆盖所有整数，模数大于 $1$、两两不同且均为奇数。

## Odd45 指数分支

[新增研究](odd45/README.md)假设 $v_3(Q)\le2$ 且 $v_5(Q)\le1$。从仓库根目录执行以下命令。每行可独立运行。

| 命令 | 检验的内容 |
|---|---|
| `python3 -B odd45/short.py` | 排除只有 49 个大于 5 的素因子的可能 |
| `python3 -B odd45/universal.py` | 不预设指数时的 45 整除性，以及两个指数上限下模数 3 必须出现 |
| `python3 -B odd45/lean/replay.py` | 用两种检查器重放形式化证明，需 Lean 4.37.1 |
| `python3 -B odd45/verify_deep.py n170` | 排除总素数个数至多为 170 |
| `python3 -B odd45/verify_deep.py c350` | 在 $v_7(Q)=2$ 下排除总素数个数至多为 350 |
| `python3 -B odd45/forward.py` | 全部实门槛的反向检验 |
| `python3 -B odd45/verify_all.py` | 从头重建全部主整数比较 |

前两项只用 Python 标准库。后四项需要 C++17 和 `__int128`。分卷会自动读取。从 Lean 源码构建前，先运行 `python3 -B odd45/restore.py --lean`。参见[原件与校验值](archive/odd45/README.md)、[Lean 核验范围](odd45/formal.md)和[计算记录](odd45/verification.txt)。

## 原稿怎样核验

从本目录打开终端。Python 3.10 及以上即可，核验程序仅使用标准库。不要使用 `-O`。以下命令均在本地执行。带 C++ 的步骤需要支持 C++17 和 `__int128` 的 GCC，默认使用 OpenMP。若编译器缺少 OpenMP，可设置环境变量 `NO_OMP=1`。无需为复算安装排版工具或求解器。

| 命令 | 内容 |
|---|---|
| `python -B period/check.py --short` | 快速核验 $Q>10^{16}$，仅 Python |
| `python -B period/check.py` | 核验 $Q>10^{18}$，含 C++ 网格 |
| `python -B verify.py` | 核验第二小模数界、$m_1\ge9$ 时强制 $15$ 以及若干整除条件 |
| `python -B grid/check.py` | 全部联合网格检验，含 C++，耗时较长 |
| `python -B grid/check.py m913` | 只核验 $m_1\ge9$ 时强制出现 $13$ 的分支 |
| `python -B grid/bounds.py` | 从素因子个数和已证明的除数计算数值下界 |
| `python -B omega.py` | 较短、较弱的素因子个数检验，仅 Python |

完整核验会自动编译所需的 C++ 文件并在临时目录运行。网格的输入文件均为整数候选权重或参数，程序本身检查覆盖范围、预算和严格不等式。运行时间随机器而异。

## 数学与实现

* [有限高度与无条件周期下界](period/README.md)给出可复算的有限搜索，包括三套参数共用同一个类的分支位置的论证。
* [联合网格与任意大周期](grid/README.md)给出对角替换、余因子增量的非负变换、素数和几何尾项以及每个标识对应的反设。
* [交叉检查](crosschecks/README.md)另行枚举高度向量，并用直接有理数计算抽查价格与网格。
* [对 Shin 工作稿的复算记录](shin-replay.md)单独列出 $315\mid Q$ 的外部依据，说明核对范围与局限。这一步需要该作者的外部仓库，其他复算均不需要它。
* [有限素数的简版证明](omega.md)保留了只需 Python 的快速校验路径。

本节所列原稿的证明与代码未经同行评议，未做证明助理形式化。精确复算通过并不自动保证数学归约无误。不对文献首创性作断言。

## 排版源文件

`typesetting/paper.tex` 与 `typesetting/slices.pdf` 为中文札记源文件。在该子目录用 XeLaTeX 编译两遍即可。使用了 Fandol、Microsoft YaHei、Georgia、Arial 和 Consolas 字体。示意图已配套提供，原始绘图脚本 `art.py` 使用 ReportLab 和 Windows 字体路径，仅重绘该图时需要。
