module

public import Odd45.Unlimited.VerifyWithFactors

@[expose] public section

set_option autoImplicit false
namespace Odd45.Unlimited
open Odd45.Small Odd45.Joint

def omitFirst : Counts := fun w => if w=[1] then 0 else 1

theorem five {F : Counts → ℚ} (hf : Good F) (x : ℕ) (hx : 1 ≤ x) :
    operator 5 (5/4) 1 F (flat x) ≤
      (3*F (flat x)+F (flat (2*x))+x-1)/4 := by
  have h1 := child_min hf (by norm_num : (1:ℚ)<5) 0 x
  rw [operator_flat (by norm_num : (1:ℚ)<5) _ 0]
  apply le_trans (effect_g (by norm_num) (by norm_num) h1)
  have hx' : (1:ℚ) ≤ x := by exact_mod_cast hx
  simp only [mix,child,Nat.zero_add,risk,flat]
  rw [max_eq_right (by norm_num;linarith)]
  norm_num
  linarith

theorem three {F : Counts → ℚ} (hf : Good F) :
    operator 3 (9/8) 2 F omitFirst ≤
      (5*F (flat 1)+2*F (flat 2)+F (flat 3))/8 := by
  have hs (i : ℕ) : sampled F omitFirst i ≤ F (flat (i+1)) := by
    apply hf.inc
    have h0 : ordered omitFirst (flat 1) := by
      intro j
      unfold omitFirst flat
      split <;> omega
    have h1 := sec_mono i h0
    unfold flat at *
    simpa only [ordered,sec_uniform,Nat.mul_one] using h1
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have he : loadArg 3 (9/8) 2 omitFirst=0 := by
    norm_num [loadArg,risk,omitFirst]
  rw [operator,he]
  have hi : Stage.inv 0 = 1 := by norm_num [Stage.inv]
  change demand 0 _ _ ≤ _
  rw [common_formula,hi]
  simp only [bonus,mix]
  norm_num
  norm_num at h0 h1 h2
  linarith

def score (T : Data) :=
  4*unit+15*T.atNode 0+11*T.atNode 1+3*T.atNode 13+2*T.atNode 2+T.atNode 14

theorem top_bound {T : Data} {F : Counts → ℚ} (hf : Good F)
    (h : Controls T F) (he : score T < 32*unit) :
    operator 3 (9/8) 2 (operator 5 (5/4) 1 F) omitFirst < 1 := by
  have h5 := good_operator (by norm_num : (1:ℚ)<5)
    (by norm_num : (0:ℚ)≤5/4) (by norm_num) 1 hf
  have f1 := five hf 1 (by decide)
  have f2 := five hf 2 (by decide)
  have f3 := five hf 3 (by decide)
  norm_num at f1 f2 f3
  apply lt_of_le_of_lt (three h5)
  have h1 := h.localBound 0 1 (by decide +kernel)
  have h2 := h.localBound 1 2 (by decide +kernel)
  have h3 := h.localBound 13 3 (by decide +kernel)
  have h4 := h.localBound 2 4 (by decide +kernel)
  have h6 := h.localBound 14 6 (by decide +kernel)
  have hn := Rat.natCast_lt_natCast.mpr he
  unfold score at hn
  push_cast at hn
  have hw := scale_pos
  have ht :
      4 + 15*(T.atNode 0:ℚ)/scale + 11*T.atNode 1/scale +
      3*T.atNode 13/scale + 2*T.atNode 2/scale + T.atNode 14/scale < 32 := by
    field_simp
    unfold scale
    linarith
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 h6 ht
  linarith

def g3 : Gate := ⟨3,9/8⟩
def g5 : Gate := ⟨5,5/4⟩

theorem tops {T : Data} {N : ℕ} (h : FitsData N 5 T)
    (he : score T < 32*unit) :
    ∃ l, Fits N 2 (g3::l) ∧ charge N (g3::l) omitFirst < 1 := by
  obtain ⟨l,hl,ht⟩ := h
  have h5 : Fits N 4 (g5::l) :=
    insert_gate hl _ (by norm_num [Gate.Valid,g5])
  have h3 : Fits N 3 (g5::l) := skip h5 (by decide) (by
    intro p hp ht
    rw [show p=4 by omega]
    decide)
  refine ⟨g5::l,insert_gate h3 _ (by norm_num [Gate.Valid,g3]),?_⟩
  simpa [g3,g5,charge,height] using top_bound (charge_good N hl.valid) ht he

end Odd45.Unlimited
