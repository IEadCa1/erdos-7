module

public import Odd45.Unlimited.Moments

@[expose] public section

set_option autoImplicit false
namespace Odd45.Unlimited
open Odd45.Small Odd45.Joint Finset

/- Sorted actual primes beyond 140 full blocks of size 2310. -/
def wheel : List ℕ := (List.range 2310).filter fun x => decide (x.Coprime 2310)
def stop : ℕ := 323400
def lower (j : ℕ) : ℚ := 321090 + 24*(j:ℚ)/5

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem size_wheel : wheel.length = 480 := by decide +kernel

theorem in_wheel (x : ℕ) (hx : x.Prime) (hb : stop < x) : x % 2310 ∈ wheel := by
  have h : x.Coprime 2310 := hx.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2310) h
    unfold stop at hb
    omega)
  have ht := (Nat.coprime_add_mul_left_left (x%2310) 2310 (x/2310)).mp
    (by rwa [Nat.mod_add_div])
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),decide_eq_true ht⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
theorem ranks_aux (wheel : List ℕ) (wsize : wheel.length = 480)
    (hwheel : ∀ x : ℕ, x.Prime → stop < x → x % 2310 ∈ wheel)
    (s : Finset ℕ) (p : ℕ) (hp : stop < p)
    (h : ∀ x ∈ s, x.Prime ∧ stop < x ∧ x < p) :
    lower s.card ≤ (p:ℚ)-1 := by
  let blocks := (p-1)/2310+1-140
  have hle : s.card ≤ ((range blocks) ×ˢ wheel.toFinset).card := by
    apply card_le_card_of_injOn (fun x : ℕ => (x/2310-140,x%2310))
    · intro x hx
      have hx' := (h x hx).1
      have hb := (h x hx).2.1
      have hu := (h x hx).2.2
      refine mem_product.mpr ⟨mem_range.mpr ?_,List.mem_toFinset.mpr (hwheel x hx' hb)⟩
      change x/2310-140 < blocks
      unfold blocks
      unfold stop at hb
      omega
    · intro x hx y hy he
      have h1 := (h x hx).2.1
      have h2 := (h y hy).2.1
      unfold stop at h1 h2
      simp only [Prod.mk.injEq] at he
      omega
  rw [card_product,card_range] at hle
  have h1 := hle.trans (Nat.mul_le_mul_left blocks (List.toFinset_card_le _))
  rw [wsize] at h1
  unfold blocks at h1
  unfold stop at hp
  have h2 : (321090:ℕ)*5 + 24*s.card + 5 ≤ 5*p := by omega
  have h3 := Rat.natCast_le_natCast.mpr h2
  push_cast at h3
  unfold lower
  linarith

theorem ranks (s : Finset ℕ) (p : ℕ) (hp : stop < p)
    (h : ∀ x ∈ s, x.Prime ∧ stop < x ∧ x < p) :
    lower s.card ≤ (p:ℚ)-1 :=
    ranks_aux wheel size_wheel in_wheel s p hp h

theorem lower_ge (j : ℕ) : 1000 ≤ lower j := by
  unfold lower
  linarith [Nat.cast_nonneg (α:=ℚ) j]

theorem growth_le {p : ℚ} (hp : 1000 ≤ p-1) :
    6/5*growth p ≤ 17/2/(p-1) := by
  have ht : 0<p-1 := by linarith
  have he : 0 ≤ (p-1-1000)*(p-1) :=
    mul_nonneg (by linarith) ht.le
  unfold growth
  field_simp
  linarith

theorem amortize {t p : ℚ} (ht : 1000 ≤ t) (hp : t ≤ p-1) :
    (32/5)/(p-1)^3 + 6/(t+24/5)^2 * (1 + 6/5 * growth p) ≤ 6/t^2 := by
  have h0 : 0<t := by linarith
  have h1 : 0<p-1 := h0.trans_le hp
  have h2 : 6/5*growth p ≤ 17/2/t :=
    (growth_le (ht.trans hp)).trans (div_le_div_of_nonneg_left (by norm_num) h0 hp)
  have h3 := div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤32/5)
    (show 0<t^3 by positivity) (pow_le_pow_left₀ h0.le hp 3)
  apply le_trans (add_le_add h3
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) h2) (by positivity)))
  field_simp
  linarith [sq_nonneg t]

theorem gain_far (N : ℕ) (p : ℕ) {F : Counts → ℚ} (hf : Good F) (j : ℕ)
    (hp : stop < p) (ht : lower j ≤ (p:ℚ)-1)
    (h : Pure (6/(lower (j+1))^2) F) :
    Pure (6/(lower j)^2) (operator p (6/5) (height N p) F) := by
  have h0 := lower_ge j
  have hp' : 1<(p:ℚ) := by linarith
  have h1 : height N p = N+8+1 := by
    unfold stop at hp
    simp [height,show p≠3 by omega,show p≠5 by omega]
  rw [h1]
  apply pure_mono (transform_pure hp' (by norm_num : (0:ℚ)≤6/5)
    (by linarith) (by positivity) hf h (N+8) pure_six_fifths)
  rw [show lower (j+1) = lower j+24/5 by unfold lower;push_cast;ring]
  exact amortize h0 ht

end Odd45.Unlimited
