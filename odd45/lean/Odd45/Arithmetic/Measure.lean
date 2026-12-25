module

public import Odd45.Arithmetic.Support

@[expose] public section
set_option autoImplicit false
namespace Odd45.Small
open Finset

noncomputable def uniform (N : ℕ) (h : N ≠ 0) : Mean ℕ where
  E f := (∑ i ∈ range N, f i) / (N:ℚ)
  const := by
    intro u
    have hn : (N:ℚ) ≠ 0 := by exact_mod_cast h
    simp only [Finset.sum_const,card_range,nsmul_eq_mul]
    field_simp
  add := by
    intro f g
    rw [sum_add_distrib,add_div]
  sub := by
    intro f g
    rw [sum_sub_distrib,sub_div]
  scale := by
    intro c f
    rw [← Finset.mul_sum]
    ring
  mono := by
    intro f g hh
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hh i)) (by positivity)

def residue (m a x : ℕ) := decide (x%m = a%m)

/-- A congruence has probability at most 1/m under the uniform law on
    a multiple of m. The proof only needs the injection x ↦ x/m. -/
theorem residue_bound (N : ℕ) (hN : N ≠ 0) (a m : ℕ) (hm : m ∣ N) :
    (uniform N hN).E (bad (residue m a)) ≤ 1 / (m:ℚ) := by
  have h : 0 < m := Nat.pos_of_dvd_of_pos hm (Nat.pos_of_ne_zero hN)
  let S := (range N).filter (fun i => i%m = a%m)
  have hcnt : S.card ≤ (range (N/m)).card := by
    apply Finset.card_le_card_of_injOn (fun i => i / m)
    · intro x hx
      have ht := mem_range.mp (mem_filter.mp hx).1
      have he : N / m * m = N := Nat.div_mul_cancel hm
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul h).mpr (he.symm ▸ ht))
    · intro x hx y hy he
      have hxy : x % m = y % m := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      have hu := Nat.mod_add_div x m
      change x/m=y/m at he
      rw [hxy,he,Nat.mod_add_div] at hu
      exact hu.symm
  rw [card_range] at hcnt
  have hprod : S.card * m ≤ N :=
    (Nat.mul_le_mul_right m hcnt).trans (Nat.div_mul_cancel hm).le
  have hn : 0 < (N:ℚ) := by positivity
  have hp : 0 < (m:ℚ) := by positivity
  change (∑ i ∈ range N, if residue m a i then (1:ℚ) else 0)/N ≤ _
  simp only [residue,decide_eq_true_eq,Finset.sum_boole]
  rw [div_le_div_iff₀ hn hp,one_mul]
  exact_mod_cast hprod

def extra (p : ℕ) : ℕ → List Atom
  | 0 => []
  | n+1 =>
     ⟨n+3, ((p-1:ℕ):ℚ)/(p:ℚ)^(n+1),by positivity⟩::extra p n

theorem extra_sum (p n : ℕ) (hp : 2 ≤ p) :
    total Atom.wt (extra p n) = 1-1/(p:ℚ)^n := by
  have h1 : 1 ≤ p := by omega
  have h0 : (p:ℚ) ≠ 0 := by positivity
  induction n with
  | zero => simp [extra,total]
  | succ n ih =>
    rw [extra,total,ih]
    simp only [Nat.cast_sub h1,Nat.cast_one,pow_succ]
    field_simp
    ring

def schedule (N : ℕ) : Schedule := fun s =>
  if h : 2 ≤ s.p then
    ⟨extra s.p N,by
      rw [extra_sum _ _ h]
      exact sub_le_self _ (by positivity)⟩
  else ⟨[],by simp [total]⟩

theorem extra_mem (p n j : ℕ) (hj : j<n) :
    (⟨j+3, ((p-1:ℕ):ℚ)/(p:ℚ)^(j+1),by positivity⟩ : Atom) ∈ extra p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [extra,List.mem_cons]
    rcases Nat.eq_or_lt_of_le (show j≤n by omega) with he|he
    · left;subst n;rfl
    · exact Or.inr (ih he)

theorem lower_quota (N : ℕ) (s : Step) (hp : 2 ≤ s.p) (j : ℕ) (hj : j < N) :
    ((s.p-1:ℕ):ℚ)/(s.p:ℚ)^(j+1) ≤ quota (schedule N s).atoms (j+3) := by
  unfold schedule
  rw [dite_eq_left hp]
  let f : Atom → Rat := fun z => if z.index = j+3 then z.wt else 0
  have hf : ∀ z ∈ extra s.p N, 0 ≤ f z := by
    intro z _
    unfold f
    split
    · exact z.ok
    · exact le_rfl
  have key := total_one f _ hf _ (extra_mem s.p N j hj)
  simpa [f,quota] using key

theorem formulas (s : Step) (h : s ∈ tail39) :
    2 ≤ s.p ∧ s.a = s.p*(s.p-1) ∧ s.b=s.p-1 ∧ s.c=s.p^2*(s.p-1) := by
  have cert : tail39.all (fun s =>
     decide (2 ≤ s.p ∧ s.a = s.p*(s.p-1) ∧ s.b=s.p-1 ∧ s.c=s.p^2*(s.p-1))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp cert s h)

theorem allowed_residue (N : ℕ) (hN : N ≠ 0) (s : Step) (hs : s ∈ tail39)
    (q a e : ℕ) (large : s.p ≤ q) (hd : q^e ∣ N) (he : e < N) :
    Allowed (uniform N hN) s (schedule N s) e (residue (q^e) a) := by
  obtain ⟨hp,ha,hb,hc⟩ := formulas s hs
  have hx : 0 < s.p := by omega
  have h1 := residue_bound N hN a (q^e) hd
  have hq0 : 0 < q := by omega
  have hq : 1/((q^e:ℕ):ℚ) ≤ 1/(s.p:ℚ)^e := by
    rw [← Nat.cast_pow]
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul]
    exact_mod_cast Nat.pow_le_pow_left large e
  have h2 := mul_le_mul_of_nonneg_left (h1.trans hq) (show 0 ≤ (s.c:ℚ) by positivity)
  have hnz : (s.p:ℚ) ≠ 0 := by positivity
  rcases e with _|_|_|j
  · left;exact ⟨rfl,by intro w;simp [residue,Nat.mod_one]⟩
  · right;left;refine ⟨rfl,h2.trans ?_⟩
    rw [ha,hc,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
    field_simp
    simp [mul_comm]
  · right;right;left;refine ⟨rfl,h2.trans ?_⟩
    rw [hb,hc,Nat.cast_mul,Nat.cast_pow]
    field_simp
    simp [mul_comm]
  · right;right;right
    refine ⟨by omega,h2.trans (le_trans ?_ (lower_quota N s hp j (by omega)))⟩
    rw [hc,Nat.cast_mul,Nat.cast_pow,show j+1+1+1=j+1+2 by omega,pow_add]
    field_simp
    simp

end Odd45.Small
