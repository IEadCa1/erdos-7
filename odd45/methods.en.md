# Before and after observing a cofactor in the odd covering problem

**A guide to the method and its verification.** This AI-assisted research draft concerns a necessary condition for a finite cover of the integers by residue classes with distinct odd moduli greater than one. Write $\mathcal D$ for the moduli, $Q$ for their least common multiple and $\omega(Q)$ for the number of distinct prime factors. Assume

$$
 v_3(Q)\le 2,\qquad v_5(Q)\le 1. \tag{H}
$$

The main comparison in this note uses **the same 170 odd primes on both sides**. They are the primes from 3 through 1019.

* A test that chooses all its weights and distortion parameters before seeing any cofactor positions fails on one shape modulo 45. A distribution on five patterns and their symmetries makes the normalized expected cost at least $1.001$ at every site, simultaneously for every choice of the 168 real parameters.
* A test that first reads one position vector and, when needed, a second and a third, excludes all the shapes on this prime list. This yields the computer-assisted bound $\omega(Q)\ge171$. Limiting the height at 7 to two gives $\omega(Q)\ge351$ by a separate calculation.

The second result uses [integer certificates and a mathematical reduction](counts.md), still open to independent review. A smaller [Lean proof](lean/README.md) starts from the integer covering assumption. Under (H) it forces $3\in\mathcal D$, every odd prime through 19 as a divisor of $Q$, and $\omega(Q)\ge52$, or $62$ with $v_7(Q)=2$. It also rederives the known unconditional divisibility $45\mid Q$. The full profile remains open.

## 1. The common six-point bound

Each prime-power coordinate can be viewed as a finite string of base-$p$ digits starting at the least significant digit. A residue condition fixes an initial string. Replacing a prime $q$ by an unused $p\le q$ preserves coverage under the pullback that reads each base-$p$ digit as the same base-$q$ digit. The pullback of a string constraint is empty or a string constraint of the original length. Discard empty preimages. Applying this simultaneously with an injection of coordinates preserves distinctness of exponent vectors. This is the support compression in [IEadCa1's finite-prime recurrence](https://github.com/IEadCa1/erdos-7/blob/0996c6a7e11df1dcd8ec62000f095aa6c13086bf/omega.md).

Pad the first two coordinates to $9$ and $5$. Delete the classes for $3,9,5$, adding missing classes if necessary. When a class is redundant, one may further restrict attention to the smaller surviving set obtained by deleting an active block instead. Two branches modulo 3 remain, one with two rows modulo 9 and the other with three. There are four columns modulo 5. The modulus 15 deletes one branch in one column, taken as column 0. Modulus 45 deletes a single site. The symmetries leave six cases.

Write $X$ for the surviving sites. For a cofactor $n>1$ free of 3 and 5, the allowed moduli are $n,3n,9n,5n,15n,45n$. Their multiplicity on each fibre can be bounded by a vector in

$$
 \mathcal A_X=\{\mathbf1+\mathbf1_{\rm branch}+\mathbf1_{\rm row}
       +\mathbf1_{\rm column}+\mathbf1_{\rm branch,column}
       +\mathbf1_{\rm site}\}.
$$

Each of the five choices is independent, and each is made once for the entire vector. Write $Z_n$ for the vector associated to $n$.

Suppose an increasing directionally convex functional $\Phi$ is at least 1 whenever the projected classes cover. Here directional convexity means that every increment in a nonnegative direction is nondecreasing in the starting point. Set $D(x)=\Phi(x\mathbf1)$. Given nonnegative site weights $w_s$ of total $M>0$, put

$$
 H_j=\max_{\xi\in\mathcal A_X}\sum_s w_s(\xi_s-j)_+,\qquad
 q_j=H_{j-1}-2H_j+H_{j+1}\quad(1\le j\le6).
$$

Use $H_0=M+H_1$ and $H_6=H_7=0$. The sequence $H$ is convex and decreasing, so $q$ is nonnegative and has mass $M$. It satisfies $\sum_t q_t(t-j)_+=H_j$. For any other measure of mass $M$ dominating these five hinge integrals, every increasing convex function has at least as large an integral as under $q$. This follows by expanding its first differences in increasing steps.

The useful inequality is

$$
 \sum_s w_s\Phi\big((Z_n(s))_n\big)\le \sum_{j=1}^6 q_jD(j). \tag{E1}
$$

Indeed, start at $\mathbf1$ and fill every component by one unit in a fixed order, repeating the same order on every level. On the way to a given integer vector, skip additions above the target. Each retained increment is bounded by its value on the full path. The resulting one-component prices $K_n$ vanish at 1, are increasing and convex, and sum to $D(x)-D(1)$ on the diagonal. Expand each $K_n$ into nonnegative multiples of the hinges $(x-j)_+$. Maximizing each hinge separately gives (E1). This use of joint prices builds on [Lasu Shin's working draft](https://github.com/La5u/odd-covering-systems/blob/82c8898ae68ba99b4c50a6eceec1874f28ec9575/main.tex).

## 2. The recurrence and a small reproducible proof

For one prime $p$, let $z_e$ count the pure powers $p^e$ and let $A_e$ count classes for the moduli $p^en$ with $n>1$ supported on later primes. For the next functional $\Phi$ write

$$
 a=\sum_{e\ge1}p^{-e}z_e,\quad S_v=\sum_{e=0}^v A_e,\quad
 B=\sum_{v\ge1}p^{-v}\big(\Phi(S_v)-\Phi(S_{v-1})\big).
$$

A pure-power union of actual density $\alpha\le a$ leaves fibres of total mass $1-\alpha$ on which the projected classes must cover. Add the remaining classes in order of depth. Each increment is bounded by the one where all preceding classes have already been added. The class at depth $e$ occurs on a set of mass at most $p^{-e}$. Integrating gives $(1-\alpha)(1-\Phi(A_0))\le B$.

Take $1\le c\le p$, $\eta=1/\max(1-a,1/c)$, $g=(1-c+ca)_+$ and $R=(1-\Phi(\mathbf1))_+$. Padding to at least one class per remaining cofactor gives $1-\Phi(A_0)\le R$. Another necessary functional is

$$
 Rg+\Phi(A_0)+cB-(c-\eta)\min(B,R/c). \tag{E2}
$$

For $a\le1-1/c$ the preceding integral gives $\Phi(A_0)+\eta B\ge1$ unless the baseline already suffices. For $a\ge1-1/c$ use $1\le g+c(1-\alpha)$. The [proof of directional convexity](proof.md) uses the two affine branches at fixed $a$ and monotonicity of their difference. It follows the comparison framework of [Dai, Li, Li and Yi](https://arxiv.org/abs/2611.15110). Setting $R=1$ also works and allows zero counts.

On the diagonal, with unbounded heights, set $t=p-1$, $a=x/t$, and let $J=2+V$ with $\Pr(V\ge j)=p^{-j}$. Take $B=(\mathbb E D(Jx)-D(x))/p$ in (E2). For a finite prime list one starts with zero at the far end. One may work with finite exponents first and then pass to the limit using the geometric moments and a uniform linear bound.

To reproduce a short proof, run `python3 -B short.py` with Python 3.10 or newer. For the 49 primes from 7 to 239, this gives a strict upper bound on $10^6D(1),\ldots,10^6D(6)$ of

$$
 (24998,323781,1241121,2602567,4307088,6101842).
$$

In the tight case the first five sites have weight 4 and the other twelve have weight 3. The hinge maxima are $78,34,16,8,4$. The six masses are $12,26,10,4,0,4$. Thus

$$
 12(24998)+26(323781)+10(1241121)+4(2602567)+4(6101842)
    =56\cdot10^6-52872 .
$$

All six integer margins are positive. At least 50 prime divisors exceed 5. With $45\mid Q$ this gives $\omega(Q)\ge52$. The [formal development](formal.md) also gives a separate proof of 40. This establishes the numerical implication listed as B30-T1 in [Nazarov's register](https://github.com/Ruslan-Nazarov/papanda-research/blob/f188b639b1029868a47a9ca570798eb95a625dba/registry/erdos-7/README.md) without relying on that project's private certificate.

## 3. What changes after one observation

Read $z=Z_7$ before choosing the prices. In a fibre, write $X_{e,n}=Z_{7^e n}$ and normalize the prices for the suffix starting at 11 by $1-D_{11}(1)$. Set

$$
 F_v=\sum_n K_n\left(\sum_{e=0}^v X_{e,n}\right),\qquad
 \tau=\sum_{e\ge2}7^{1-e} Z_{7^e}.
$$

A second application of the integral argument, in units where the 7-coordinate has mass 7, yields for $d\in[0,6]$ with $L=7-z-d/6\ge1$

$$
 L\le(\tau-d/6)_++(L-1)F_0+\sum_{v\ge1}\frac6{7^v}F_v . \tag{E3}
$$

For each $K_n$, bound $K_n(x_0+\cdots+x_v)$ by filling the $v+1$ columns one level at a time. Fill column zero first or last, averaging the other columns over permutations. The charge in the distinguished column for the step $j\to j+1$ is the first or last of the $v+1$ consecutive increments starting at $(v+1)j$. A group of $b$ columns inserted after $a$ columns receives per column

$$
 \frac{K_n((v+1)j+a+b)-K_n((v+1)j+a)}{b}.
$$

The two orders can be mixed with a different coefficient at each site. Add all charges referring to **the same position** before maximizing. Column zero contributes at every depth, including the baseline. On [one fixed 105-prime test](obstruction.md), every common mixing ratio costs at least $1.000240001$, even after reoptimizing the site weights and reserves. Site-dependent mixing gives a ratio below $0.999561372$.

For several observed primes, the cross-divisor events have to be charged as well. A general device is as follows. On a product space let $F\ge0$ and $F\ge1$ off the union of events $E_A$ depending only on coordinates $A$. Let $0\le F_{-A}\le F$ depend only on the other coordinates. If $\Pr(E_A)\le u_A$, $0\le q_A\le u_A$ and $\sum_A q_A\le1$, then

$$
 1\le \sum_A u_A+\mathbb EF-\sum_A q_A\,\mathbb E F_{-A}.
$$

Indeed, $(1-F)_+$ is bounded by the sum of $\mathbf1_{E_A}(1-F_{-A})_+$. Use independence and $u(1-y)_+\le u-qy+q(y-1)_+$. The total surplus charge is at most $\mathbb E(F-1)_+$. The [product comparison](blocks.md) specifies when a whole zero-depth region can be removed before bounding the remaining terms by directional convexity.

The 170-prime certificate checks 4,912 single vectors, 168,150 pairs and 37,419 triples. Additional vectors are read only on unresolved branches. Each new test can use new weights. All as-yet unobserved positions are maximized after the weights are fixed.

## 4. A forward test for failure of the unobserved comparison

Here is a way to bound all real parameter schedules at once. It applies to the normalized diagonal in (E2). Assume the denominators are positive. When the baseline reaches one the upper test already fails. Put $F(1)=0$ for the next normalized convex diagonal, and write

$$
\begin{aligned}
 B_i&=(\mathbb EF(Ji)-F(i))/p,\quad
 \eta_i=1/\max(1-i/t,1/c),\\
 H_i&=F(i)+(1-c+ci/t)_++cB_i-(c-\eta_i)\min(B_i,1/c),\\
 G(i)&=(H_i-H_1)/(1-H_1).
\end{aligned}
$$

For finite nonnegative slope weights $w_i$, set $W_j=\sum_{i\ge j}w_i$. With $F=\sum_{j\ge1}b_jh_j$, $h_j(x)=(x-j)_+$, the test is $\mathcal L_W(F)=\sum_iw_i\Delta F(i)=\sum_jW_j b_j$. Seek a necessary consequence of $\mathcal L_W(G)<1$.

The increment of $H$ is bounded below by

$$
 \Delta F(i)+\Delta g_i+\eta_{i+1}\Delta B_i+
       (\eta_{i+1}-\eta_i)\min(B_i,1/c),\quad g_i=(1-c+ci/t)_+.
$$

Change $\eta$ first, then increase $B$. At fixed $\eta_{i+1}$ the slope in $B$ is at least $\eta_{i+1}$. The lower bound reduces to $c_k=t/(t-k)$ for $1\le k<t$. On $[c_k,c_{k+1}]$ lower the clipping level to $\tau_k=\max(1/p,(t-k-1)/t)$ and interpolate the remaining affine coefficients. At the right endpoint the clipping level may be lowered further to $\tau_{k+1}$. For $c<c_1$ the normalized slopes are $(\Delta F(i)/c+1/t+\Delta B_i)/(1-1/t-B_1)$ and are minimized at $c_1$. For $t\le c\le p$ the last endpoint gives a lower bound with clipping level $1/p$.

For a given endpoint set $a_k=1-W_k/(t-k)$ and $B_{ij}=B_i(h_j)$. With $\eta$ evaluated at $c_k$, compute

$$
\begin{aligned}
 R_{kj}&=W_j+\frac t{t-1}B_{1j}+\sum_i w_i\eta_{i+1}(B_{i+1,j}-B_{ij}),\\
 C_{kj}(y)&=\sum_{i<k}w_i(\eta_{i+1}-\eta_i)\min(B_{ij},\tau_k y).
\end{aligned}
$$

**Forward implication.** If $Y$ is a nonnegative nonincreasing finitely supported sequence satisfying

$$
 a_kY_j\le R_{kj}+C_{kj}(Y_j)
$$

for all $j$ and all endpoints with $a_k>0$, then $\mathcal L_W(G)<1$ implies $\mathcal L_Y(F)<1$. If no endpoint remains, the premise is impossible.

To prove this, clear the normalizing denominator. The increment inequality and $H_1\ge tB_1/(t-1)$ imply, for some endpoint,

$$
 a_k > \sum_j b_jR_{kj} + \sum_{i<k}w_i(\eta_{i+1}-\eta_i)\min(B_i,\tau_k).
$$

If $L=\sum b_jY_j\ge1$, then $\sum_j b_j\min(B_{ij},\tau_k Y_j)\le\min(B_i,\tau_k L)\le L\min(B_i,\tau_k)$. Multiply the strict inequality by $L$ and apply the certificate inequality to each $j$. This gives $La_k>La_k$, a contradiction. Only terms with $Y_j>0$ are needed. The [ordered-ring lemma in Lean](lean/Odd45/Core/Adjoint.lean) checks the finite algebraic implication.

Start each $Y_j$ at the minimum of $R_{kj}/a_k$. Twice replace it by the minimum of $(R_{kj}+C_{kj}(Y_j))/a_k$. Each update is nondecreasing and feasible. Rounding down preserves feasibility by concavity and $C_{kj}(0)=0$. Take prefix minima to make the output nonincreasing. One can split the endpoints into several groups and prove failure on every resulting branch.

## 5. The five patterns

Take the 16-site shape with the three-row branch deleted in column zero and the single point in row zero, column zero removed. Index rows and columns from zero. Read a vector in row-major order over surviving sites. Choose one pattern by the integer masses below, then uniformly permute rows 2–4 and columns 1–3 independently. The mass denominator is 500.

| Mass | Pattern |
|---:|---|
| 255 | `1121112224224336` |
| 16 | `2226333111111111` |
| 130 | `2244335112112112` |
| 4 | `2253335112112112` |
| 95 | `3362224112112112` |

Use the **same** sampled vector $\xi$ for every cofactor. At each site $s$, all input components equal $\xi_s$. This forces the comparison to evaluate its diagonal. Apply the forward test starting with $W_j=1000\,\mathbb E h_j(\xi_s)/1001$. Symmetry leaves four site orbits. The [integer test](forward.md) closes all 188 terminal paths by prime 1019, so $\mathbb E G_7(\xi_s)\ge1.001$ for each site. This holds with separate schedules at different sites. Nonnegative weights chosen in advance preserve the inequality after summation. The common maximum over positions is at least this expectation.

The result is specific to the ascending order, unlimited heights and functional (E2). It gives no integer covering. It also explains the logical role of observation. Once a position has been read, weights can depend on the sample and the unconditional expectation argument no longer applies.

## 6. Reproduction

Use Python 3.10 or later with assertions enabled. The longer tests require a C++17 compiler supporting `__int128`. The proof programs do not require an optimization package.

~~~sh
python3 -B short.py
python3 -B universal.py
python3 -B forward.py
python3 -B audit_forward.py --all
python3 -B verify_deep.py n170
python3 -B verify_deep.py c350
~~~

The independent arithmetic check in `audit_forward.py` uses the generated vectors as candidate data and substitutes them directly into the forward inequalities. It reconstructs the distributions using residues modulo 45. `audit_intervals.py` verifies all finite diagonal enclosures against a second rational formula.

For discovery experiments, `find_law.py` starts from the geometry and uses NumPy and SciPy to find the five-pattern distribution. `find_weights.py` searches for conditional site weights on a chosen three-coordinate branch. Both submit the new candidate to the integer verifier. See [reproduction instructions](README.md), [logs](verification.txt), and [Lean statements and replay](lean/README.md).
