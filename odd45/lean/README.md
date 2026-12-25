# Odd45 · Kernel-checked results for the odd covering problem

**Lean 4.37.1.** The source project pins mathlib at [58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The arithmetic results start from a finite set of distinct odd moduli greater than one, an integer residue per modulus and coverage of every integer.

| Theorem | Extra hypotheses on the least common multiple $Q$ | Conclusion |
|---|---|---|
| [`Odd45.omega_ge_40`](Odd45/Arithmetic/OddCover.lean) | $v_3(Q)=2,\ v_5(Q)=1$ | $\omega(Q)\ge40$ |
| [`Odd45.omega_ge_52`](Odd45/Joint/Final.lean) | $v_3(Q)=2,\ v_5(Q)=1$ | $\omega(Q)\ge52$ |
| [`Odd45.omega_ge_62`](Odd45/Joint/Final.lean) | $v_3(Q)=2,\ v_5(Q)=1,\ v_7(Q)=2$ | $\omega(Q)\ge62$ |
| [`Odd45.three_mem`](Odd45/Unlimited/Forced.lean) | $v_3(Q)\le2,\ v_5(Q)\le1$ | $3\in D$, with arbitrary support |
| [`Odd45.fortyfive_dvd`](Odd45/Wide/Divisibility.lean) | None | $45\mid Q$ |
| [`Odd45.capped_profile`](Odd45/Wide/Capped.lean) | $v_3(Q)\le 2,\ v_5(Q)\le 1$ | Both equalities, $3\in D$, the bounds 52 and 62 under their respective hypotheses |
| [`Odd45.primes_through_19`](Odd45/Wide/FirstPrimes.lean) | $v_3(Q)\le 2,\ v_5(Q)\le 1$ | $9\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\mid Q$ |

The theorem `Odd45.Joint.many_large_primes` also gives at least 50 distinct primes outside $\{3,5\}$ under the upper caps. `Odd45.Unlimited.period_needs_three` rules out covering with one residue for every allowed divisor except 1 and 3. The core library includes separate lemmas on conditional averaging, convex prices, directional convexity and product regions. The bounds 171 and 351 and the larger finite enumerations are treated in the accompanying computational paper. They have not been formalized here.

The [forward tests](Odd45/Core/Adjoint.lean) provide an algebraic interface over any linearly ordered commutative ring. `Forward.clipped_increment` proves the clipped slope bound, `Forward.adjoint_step` handles the homogeneous minimum, and `Forward.forward_stage` combines them into a finite transfer rule. The continuum reduction, geometry and integer tests in the application to 170 primes require separate verification.

## Files in the Git checkout

The Python replay reads the [Lean ZIP volumes](../../archive/odd45/README.md) directly. Run `python3 -B ../restore.py --lean` here before building from source. This restores the large `Odd45/Wide/Inner.lean` table and the proof object with their original hashes. In the original ZIP both files are already present.

## Offline replay

If Lean 4.37.1 and Python 3.10+ are installed, run in this directory

~~~sh
python3 -B replay.py
~~~

The script decompresses the `verified/Odd45.jsonl.xz` proof export into a temporary directory and checks its SHA-256, Lean version, theorem names and declared axioms. It then invokes `leanchecker --from-export` and the independent checker `lean4lean --import`. Both are part of the tested Lean toolchain. No mathlib installation or network access is required for replay with a local toolchain. To bypass elan resolution entirely, supply `--prefix /path/to/lean-4.37.1`. To run one checker, use `--kernel standard` or `--kernel lean4lean`.

The combined export contains 16,643 checked declarations. The only axiom declarations are `propext`, `Classical.choice` and `Quot.sound`. The SHA-256 of the 106,071,394-byte uncompressed export is

~~~text
fbdc2043dd7ddb697f75ff226faf44de4152e4e616f8d005899aea187e523d45
~~~

A proof object establishes its own formal statements. To check that they are the intended statements, inspect the source definitions above or the `#check` output in [the build log](verified/source-check.txt). The log also records a fresh replay of the source modules. The separate [offline log](verified/offline-check.txt) records both checks on the compressed distribution.

## Build from source

Use the pinned toolchain and the committed Lake manifest, then run

~~~sh
python3 -B ../restore.py --lean
lake build Odd45
lake env leanchecker --fresh -v Odd45
~~~

A first source build may need network access to retrieve mathlib and its dependencies. This build was tested with a local copy of the pinned dependencies and matching mathlib cache. Limiting `LEAN_NUM_THREADS` to 2 is helpful on memory-constrained machines. The generated integer tables are included in the source. The kernel evaluates their correctness tests via `decide +kernel`. The proof does not require external solvers, native evaluation of an untrusted result, or a Python computation during the build.

For a fresh export, run the following from this directory. The temporary output can be deleted after checking.

~~~sh
lake env leanexport Odd45 -- \
  Odd45.omega_ge_40 Odd45.omega_ge_52 Odd45.omega_ge_62 \
  Odd45.Joint.many_large_primes Odd45.price_bound Odd45.compare \
  Odd45.Stage.stage_dcx Odd45.rebate Odd45.transfer_bound \
  Odd45.three_mem Odd45.Unlimited.period_needs_three \
  Odd45.fortyfive_dvd Odd45.capped_profile Odd45.primes_through_19 \
  Odd45.Forward.clipped_increment Odd45.Forward.adjoint_step \
  Odd45.Forward.forward_stage > local.jsonl
lake env leanchecker --from-export local.jsonl
lake env lean4lean --import local.jsonl
~~~

A locally regenerated proof may differ in declaration order or internal names. Check its statements and kernel results. The recorded checksum identifies the distributed proof.

## Reconstruct table candidates

~~~sh
python3 -B Odd45/Joint/make_rows.py
python3 -B Odd45/Unlimited/make_tables.py
python3 -B Odd45/Wide/make_universal.py
~~~

These commands compare regenerated text with the included data. Each has an explicit `--write` mode for experiments. In the finite computation, the 51- and 61-prime cases use all integer nodes from 0 to 192. The unbounded-support proof uses only 56 nodes of the form $2^a3^b\le4096$, a cubic estimate for the omitted multipliers and a wheel of length 2310 for the arbitrarily large primes. The final ratio for omitting modulus 3 is strictly below 0.988216919.

The unconditional proof of divisibility by 45 expands to a 74-node grid with two interpolated multipliers. Its arithmetic rechecks a known result of [Dai, Li, Li and Yi](https://arxiv.org/abs/2611.15110) without importing that theorem. See the [independent derivation](../fortyfive.md). The source includes 3,729 primality intervals below 35,000 and proper divisor data for skipped odd numbers below 1,732,500. The last theorem reuses this table down to 23, then tests one missing prime at a time on the six configurations modulo 45. See [the regeneration log](verified/tables.txt).

## 中文说明

从 GitHub 克隆后，在本目录运行 `python3 -B ../restore.py --lean` 即可还原源码构建所需的大表。直接重放导出证明可以跳过此步。先看 [形式化说明](../formal.md)。若只想核对已经导出的证明，安装相应版本的 Lean 后运行 `python3 -B replay.py` 即可，无须另装 mathlib。若要检查命题的含义，请同时查看表中链接的七条定理、[入口文件](Odd45.lean)和[构建日志](verified/source-check.txt)。本目录包含证明所需的整数数据和重建脚本。正文更强的计算结论有独立的验证器。
