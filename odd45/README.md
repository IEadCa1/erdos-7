# Erdős #7　奇数互异覆盖中的逐点计价与小素数约束

[53 页论文 PDF](../Erdos7-odd45.pdf) · [中文主证明](proof.md) · [English methods note](methods.en.md) · [Lean 定理与离线核验](lean/README.md) · [整数复算记录](verification.txt)

**研究草稿，欢迎独立复核。** 设有限个剩余类覆盖所有整数，模数两两不同，均为大于 $1$ 的奇数。记模数集为 $\mathcal D$，最小公倍数记为 $Q$。本稿主要研究

$$
 v_3(Q)\le2,\qquad v_5(Q)\le1 . \tag{H}
$$

## 结论和可信范围

在 (H) 下，**最小模数只能是 $3$**，无需限制素因子个数。两条路线都覆盖了原问题中 $\omega(Q)=32,\ldots,39$ 的缺口。

| 结论 | 从整数覆盖出发，Lean 内核已核验 | 更强的计算辅助结果，仍待独立复核 |
|---|---|---|
| $\omega(Q)$ | 至少 $52$，另有 $40$ 的独立短证明 | 至少 $171$ |
| 再假定 $v_7(Q)=2$ | 至少 $62$ | 至少 $351$ |
| 必须实际出现的模数 | $3$ | $3,5,7,9,15,21$ |
| 整除 $Q$ 的素数和素数幂 | 所有不超过 $19$ 的奇素数，另有 $9$ | 所有不超过 $37$ 的奇素数，另有 $9,49,121$ |

[独立复证](fortyfive.md)在没有 (H) 时就推出 $45\mid Q$。这是 Dai、Li、Li、Yi 已有的整除性。故 (H) 中两指数自动取等号。在计算辅助结果中，前四个模数只能是 $3,5,7,9$，且 $Q>1.684\cdot10^{430}$。若 $v_7(Q)=2$，则 $Q>1.544\cdot10^{1008}$。这里的 $121\mid Q$ 并不表示模数 $11$ 或 $121$ 必须出现。

[形式化说明](formal.md)列出七条算术定理以及可单独使用的比较引理，包括[向前传递的有限代数步骤](lean/Odd45/Core/Adjoint.lean)。[Lean 源码与离线证明对象](lean/README.md)经 Lean 4.37.1 默认内核和 Lean4Lean 检查。计算辅助部分给出解析证明、整数证书和验证程序，**没有整体形式化**。本稿由 AI 辅助推导、编程和核算，尚未经过同行评议。没有排除 (H) 的所有可能，也没有解决 Erdős #7。

## 最值得复用的三步

1. **用五个截断和代替整张图。** 对每个幸存点同时保留同一余因子的六个可能模数。将五个截断和的最大值取二阶差，得到一个最小的递增凸序上界分布。[主证明第 1 至 4 节](proof.md)用六行小整数表和一个文件就推出 $52$。
2. **先合并同一位置的费用，再取最大。** 同一列在好几个深度参与比较。让它在每个点分别最先或最后加入，保留它跨层共用的位置。[主证明第 5 至 8 节](proof.md)得到 $106$。[反向证书](obstruction.md)给出可证的分界。在固定的一个分支和价格表上，任何统一比例，即使重选全部点权和扣减，也只能得到至少 $1.000240001$ 的比值，逐点选择可以降到 $0.999561372$ 以下。
3. **有代价地观察新位置。** [双坐标证明](pairs.md)计入所有交叉模数，同时扣除无论是否被命中都已存在的基准价格。[多坐标引理](blocks.md)说明交叉事件不涉及的坐标怎样继续贡献扣减。[三坐标检验](counts.md)只在早先的比较不够强时读取 $Z_{11}$、$Z_{13}$，再选择下一轮的权重。

**同样是 $170$ 个素数，先观察位置有什么用？** [向前传递引理](forward.md)给出同一张素数表上的对照。在看到任何余因子位置之前，哪怕每个点都能为 $168$ 个素数任意指定实门槛，五种基本摆法的同一份分布仍使每一点的归一化期望至少为 $1.001$。因此事先选权的这类比较不能排除命题中的形状。先观察位置的三坐标方法却能在同一张素数表上排除全部形状。第 6 节给出从零找出五种摆法的程序。

[另一份联合反向证书](synchronized.md)讨论已经知道两列时的局限。固定后续门槛表和一对已知位置，构造一份仅有 $39$ 个联合取值的分布。它同时阻断文中两类预先加权比较，允许五个小素数的门槛取连续实数。证书的量词、归一化方式和不适用范围见该文第 1 节。这一障碍只针对指定的比较模型，不给出实际覆盖。

## 怎样复算

**从 GitHub 获取。** [下载仓库 ZIP](https://github.com/IEadCa1/erdos-7/archive/refs/heads/main.zip) 并解压，或克隆仓库。以下命令在 `odd45` 目录中运行。Python 验证器可直接读取[原始分卷](../archive/odd45/README.md)。如需还原两个独立的原始 ZIP，请运行 `python3 -B restore.py --archives`。如需将五个大文件写回工作目录，请运行 `python3 -B restore.py`。两项操作均核对 SHA-256。

使用 Python 3.10 或更新版本，保留断言，不加 `-O`。以下命令只用标准库，可各自独立运行。

~~~sh
python3 -B short.py
python3 -B universal.py
python3 -B obstruction.py
python3 -B limits.py
~~~

- `short.py` 在 (H) 下排除只有 $49$ 个大于 $5$ 的素因子的情况，输出与原仓库一维递推的两次数值对照。
- `universal.py` 从零生成稀疏表，复算 $45\mid Q$，并在 (H) 下排除模数 $3$ 缺失。它和 `short.py` 都不读取 `cert/`。
- `obstruction.py` 核对统一次序的七个实区间。`limits.py` 验证 $58905$ 组端点覆盖的连续参数结论。加 `--direct` 逐组计算，不合并下界。`--short` 只算 $k_{23}=6$。

**形式化证明。** 本机已装 Lean 4.37.1 时，运行以下命令重放已导出的证明。无需另装 mathlib。若要从头构建源码或核对定理类型，请见 [Lean 说明](lean/README.md)。

~~~sh
python3 -B lean/replay.py
~~~

**全部主整数检验。** 需要支持 C++17 和 `__int128` 的 GCC 或 Clang。程序临时编译工作程序，从头重建几何、对角表和价格，核对所有分支。无须联网或安装线性规划求解器。大表需要一些时间，完整运行通常要数十分钟。可用 `CXX` 指定编译器，`OMP_NUM_THREADS` 指定线程数，或设 `NO_OMP=1` 串行运行。

~~~sh
OMP_NUM_THREADS=4 python3 -B -u verify_all.py
~~~

若只复核一项，可独立运行下表命令。[本地记录](verification.txt)包含最紧分支的整数分子、分母及交叉检查。主程序不会自动启动 Lean 和附加交叉检查。

| 在 `python3 -B` 之后使用的参数 | 对应证明或用途 |
|---|---|
| `verify_deep.py n170` | [三坐标有限检验](counts.md)，排除 $\omega(Q)\le170$ |
| `verify_deep.py c350` | $v_7(Q)=2$ 时排除 $\omega(Q)\le350$ |
| `check.py n105 --detail` | 保留一个素数的位置，排除 $\omega(Q)\le105$ |
| `check.py n128 c220 --detail` | [两个坐标](pairs.md)，中间下界 $129,221$ |
| `check.py no7 no9 no15 cap7 gap31 gap37 --detail` | [不限制素因子个数](tail.md)，排除模数缺失、$7$ 指数不足和素数缺位 |
| `verify21.py` | [模数 21 必须出现](no21.md)及剩余类的相对位置 |
| `verify11.py` | [第二个 11 因子](square11.md)，即排除 $v_{11}(Q)\le1$ |
| `forward.py` | [全体实参数的反向递推](forward.md)，加 `--short` 只检验分别取最大值的命题 |

## 交叉检查与寻找新证书

~~~sh
python3 -B audit.py --long
python3 -B audit_pairs.py --long
python3 -B audit21.py
python3 -B audit11.py
python3 -B audit_deep.py
python3 -B audit_intervals.py
python3 -B audit_limits.py
python3 -B audit_forward.py --all
~~~

以上程序使用实际模 $45$ 剩余类、直接置换或 Python 大整数复算关键步骤。`audit_pairs.py` 可加 `--exact` 用完整公分母核对较长的有限支集对角表，另加 `--gmp` 使用可选的 `gmpy2` 加速。`audit_deep.py` 复算 $171,351$ 两项检验最紧的六个分子。`audit_intervals.py` 对每次转移单独清分母，核对 $1503960$ 个对角节点和 $1404$ 个纯幂增量的上下界。`audit_limits.py` 用另一套有理数公式核对三组门槛下的单坐标和双坐标检验。`audit_forward.py --all` 从实际剩余类复算期望，并按 (A5) 直接验证全部 $188$ 条终止路径。交叉检查与主验证器共享部分数学输入，无法替代对解析比较的审读。

要用新参数寻找权重，另装 NumPy、SciPy。下面四个例子演示怎样寻找证书。第一个演示 [统一比例失效的分支](obstruction.md)。中间两个读取门槛和经检验的非负价格分解，按组添加线性约束，寻找三坐标权重。最后一个从几何定义出发搜索阻断全部实参数的联合分布。四种搜索结果都要通过完整整数验证。

~~~sh
python3 -B search_example.py
python3 -B find_weights.py n170
python3 -B find_weights.py c350
python3 -B find_law.py
~~~

用 `--row` 可指定形状编号和 $Z_7,Z_{11},Z_{13}$ 三个位置向量。例如

~~~sh
python3 -B find_weights.py n170 --row 3 2234334113113113 1211121242252353 6332422211211211
~~~

**程序和数据。** `domain.py` 枚举可行向量和轨道。`tables.py` 和 `infinite.py` 生成区间与非负传递矩阵。`spectrum.py`、`pair_rates.py`、`block_rates.py` 生成按加入顺序定价的整数表。`rayproof.py` 检验非负整数分解。`support.cpp`、`pair_support.cpp`、`triple_support.cpp`、`block_support.cpp` 求位置的最大值。程序从数学定义重建需要检验的分支，不能靠删去一行证书跳过分支。

`cert/` 中第一轮每行给出形状编号、$Z_7$ 数字串、两组点权和可选的逐点扣减。第二、三轮分别给出两条、三条完整向量和四组、八组点权。形状及行列均从零编号。较长的表用 xz 压缩，Python 标准库可以读取。`dual.txt` 和 `shared.txt` 用于统一比例检验与已知两列的联合检验。`forward.py` 直接列出另外两组小分布，`adjoint.cpp` 实现向前传递。文件清单见 [SHA256SUMS.txt](SHA256SUMS.txt)。

## 与外部工作的关系

从 [IEadCa1 的有限素数递推](https://github.com/IEadCa1/erdos-7/blob/0996c6a7e11df1dcd8ec62000f095aa6c13086bf/omega.md) 出发，借鉴 [Dai、Li、Li、Yi 的方向凸比较](https://arxiv.org/abs/2611.15110) 及 [Lasu Shin 的分层定价](https://github.com/La5u/odd-covering-systems/blob/82c8898ae68ba99b4c50a6eceec1874f28ec9575/main.tex)。[Nazarov 的公开登记表](https://github.com/Ruslan-Nazarov/papanda-research/blob/f188b639b1029868a47a9ca570798eb95a625dba/registry/erdos-7/README.md)将 B30-T1 的 $40$ 和 B33-T1 附加条件下的 $47$ 标为内部认证。本稿独立推出并加强相关数值命题，未审计对方未公开的原始证书，不作优先权判断。详见[主证明末节](proof.md)。

## English abstract

The [English methods note](methods.en.md) gives the short bound and the two directions of comparison on the same 170-prime model.

Let $Q$ be the least common multiple of the moduli of a finite cover of the integers by distinct odd moduli greater than one. Assume $v_3(Q)\le2$ and $v_5(Q)\le1$. A Lean development forces modulus $3$, divisibility by every odd prime through $19$, and at least $52$ distinct prime factors, or $62$ when $v_7(Q)=2$. It also independently rederives the known unconditional divisibility by $45$. Both the standard kernel and Lean4Lean checked the proof objects.

A separate computer-assisted argument gives $\omega(Q)\ge171$, strengthened to $351$ when $v_7(Q)=2$. It forces the moduli $3,5,7,9,15,21$ and the divisors $49,121$ and all odd primes through $37$. Its key steps are a common six-point stop-loss bound, site-dependent orders for pricing shared positions, and a correction for cross-divisor events on a product space. A forward test proves a separation at the same 170-prime support. Before observing any cofactor positions, a single random placement defeats all preweighted tests of the specified form for all 168 real distortion parameters. A separate obstruction applies after two observations for a fixed suffix schedule. These stronger arguments are open to independent review. The full profile remains unresolved.
