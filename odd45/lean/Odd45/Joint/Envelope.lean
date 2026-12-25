module

public import Odd45.Joint.Payment

@[expose] public section
set_option autoImplicit false
namespace Odd45.Joint
open Odd45.Small

/- Affine upper bounds remain valid after the rightmost grid point:
   the slope of any discrete convex function below a linear function
   can never exceed the linear slope. -/
theorem diagonal_convex {F : Counts → ℚ} (hf : Good F) : IsConvex (fun j => F (flat j)) := by
  intro a b hab
  exact hf.diff (flat a) (flat b) (flat 1) (fun _ => hab)

theorem diagonal_slope {F : Counts → ℚ} {L : ℚ} (hf : Good F)
    (h : ∀ j : ℕ, F (flat j) ≤ L*j) (i : ℕ) :
    slope (fun j => F (flat j)) i ≤ L := by
  by_contra! hh
  obtain ⟨n,hn⟩ := exists_nat_gt (L*i/(slope (fun j => F (flat j)) i - L))
  rw [div_lt_iff₀ (sub_pos.mpr hh)] at hn
  have h0 := after (diagonal_convex hf) i n
  have h1 := h (i+n)
  push_cast at h1
  have h2 := hf.pos (flat i)
  linarith

theorem diagonal_line {F : Counts → ℚ} {L : ℚ} (hf : Good F)
    (h : ∀ j : ℕ, F (flat j) ≤ L*j) (i j : ℕ) :
    F (flat (i+j)) ≤ F (flat i) + L*j := by
  have h0 := before (diagonal_convex hf) i j
  have h1 := mul_le_mul_of_nonneg_left (diagonal_slope hf h (i+j)) (Nat.cast_nonneg (α:=ℚ) j)
  linarith

def demand (x z d : ℚ) := Stage.val 1 x z d

theorem common_formula (y z d : ℚ) :
    demand y z d =
      max 0 (-y) + max (z+Stage.inv y*d) (z+d-1+Stage.inv y) := by
  have hp : 0 ≤ 1-Stage.inv y := sub_nonneg.mpr (Stage.inv_bounds y).2
  unfold demand Stage.val Stage.curve
  by_cases h : d ≤ 1
  · have h1 := mul_nonneg hp (sub_nonneg.mpr h)
    have h2 : z+d-1+Stage.inv y ≤ z+Stage.inv y*d := by linarith
    rw [max_eq_left h2,min_eq_left h]
    ring
  · have h1 := mul_nonneg hp (sub_nonneg.mpr (show 1 ≤ d by linarith))
    have h2 : z+Stage.inv y*d ≤ z+d-1+Stage.inv y := by linarith
    rw [max_eq_right h2,min_eq_right (show 1 ≤ d by linarith)]
    ring

def effect (p c a z u : ℚ) :=
  demand (c*(1-a)-1) z ((c/p)*(u-z))

theorem effect_mono {p c a b z Z u U : ℚ}
    (hp : 0 < p) (hc : 0 ≤ c) (hcap : c ≤ p)
    (ha : a ≤ b) (hzu : z ≤ u) (hz : z ≤ Z) (hu : u ≤ U) :
    effect p c a z u ≤ effect p c b Z U := by
  have hCp := div_nonneg hc hp.le
  have h1 : c/p ≤ 1 := (div_le_one hp).mpr hcap
  have hd := mul_nonneg hCp (sub_nonneg.mpr hzu)
  have hs := mul_le_mul_of_nonneg_left ha hc
  let y := c*(1-b)-1
  have hxy : y ≤ c*(1-a)-1 := by unfold y;linarith
  have hmove : effect p c a z u ≤ demand y z (c/p*(u-z)) :=
    Stage.increasing (by norm_num) hd hxy le_rfl le_rfl
  apply le_trans hmove
  change _ ≤ demand y Z (c/p*(U-Z))
  rw [common_formula,common_formula]
  apply add_le_add_right
  apply max_le_max
  · have h0 := (Stage.inv_bounds y).1
    have hlo := mul_nonneg h0 hCp
    have hhi : Stage.inv y * (c/p) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Stage.inv_bounds y).2 hCp).trans (by simpa using h1)
    have A := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hhi)
    have B := mul_le_mul_of_nonneg_left hu hlo
    linarith
  · have A := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr h1)
    have B := mul_le_mul_of_nonneg_left hu hCp
    linarith

theorem effect_crude {p c a z u : ℚ}
    (hp : 0 < p) (hc : 0 ≤ c) (hcap : 1 ≤ c)
    (ha : 0 ≤ a) (hzu : z ≤ u) :
    effect p c a z u ≤ c*a + z + c/p*(u-z) := by
  let y := c*(1-a)-1
  have h1 : max 0 (-y) ≤ c*a := by
    have ht := mul_nonneg hc ha
    unfold y
    exact max_le ht (by linarith)
  have hd := mul_nonneg (div_nonneg hc hp.le) (sub_nonneg.mpr hzu)
  change demand y z (c/p*(u-z)) ≤ _
  rw [common_formula]
  have h1' := (Stage.inv_bounds y).2
  have h2 := mul_le_mul_of_nonneg_right h1' hd
  rcases le_total (z+Stage.inv y*(c/p*(u-z))) (z+c/p*(u-z)-1+Stage.inv y) with h|h
  · rw [max_eq_right h];linarith
  · rw [max_eq_left h];linarith

def child (F : Counts → ℚ) (x i : ℕ) := F (flat ((i+2)*x))

theorem operator_flat {p : ℚ} (hp : 1 < p) (c : ℚ) (n : ℕ) (F : Counts → ℚ) (x : ℕ) :
    operator p c (n+1) F (flat x) =
    effect p c (risk p (flat x) (n+1)) (F (flat x)) (mix p n (child F x)) := by
  have hs (i : ℕ) : sampled F (flat x) i = F (flat ((i+1)*x)) := by
    unfold sampled flat;rw [sec_uniform]
  have hn : p ≠ 0 := by linarith
  have hb : bonus F p c (n+1) (flat x) =
      (c/p)*(mix p n (child F x)-F (flat x)) := by
    rw [bonus,mix,hs]
    have he : (fun i => sampled F (flat x) (i+1)) = child F x := by
      funext i;rw [hs];rfl
    rw [he,Nat.zero_add,one_mul]
    field_simp
    ring
  unfold operator
  rw [hb,hs,Nat.zero_add,one_mul]
  rfl

theorem child_min {F : Counts → ℚ} (hf : Good F) {p : ℚ} (hp : 1 < p) (n x : ℕ) :
    F (flat x) ≤ mix p n (child F x) := by
  apply mix_ge hp
  intro i _
  apply hf.inc
  intro u
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem child_gain {F : Counts → ℚ} {L : ℚ} (hl : 0 ≤ L)
    (lin : ∀ i : ℕ, F (flat i) ≤ L*i) {p : ℚ} (hp : 1 < p) (h x : ℕ) :
    mix p h (child F x) ≤ L*x*(1+p/(p-1)) := by
  have hq : 0<p-1 := by linarith
  have hb := mix_linear hp h (L*x) (2*L*x) (by positivity)
    (f:=child F x) (by
      intro i _
      unfold child
      apply le_trans (lin _)
      push_cast
      exact le_of_eq (by ring))
  exact hb.trans (le_of_eq (by field_simp;ring))

end Odd45.Joint
