module

public import Odd45.Wide.Band
public import Odd45.Wide.Inner

@[expose] public section

set_option autoImplicit false
namespace Odd45.Wide
open Odd45.Small Odd45.Joint Odd45.Unlimited

theorem medium_bound (N : ℕ) : Cubic N 35000 189732642978 := by
  apply segment N
  refine weaken (b:=cutoff) (Wide.beyond N) ?_
  intro F h
  exact pure_mono h (by norm_num [scale,unit])

theorem available (N : ℕ) : FitsData N 5 endGrid := by
  apply allSmall N
  exact seed_ok (by decide +kernel) (medium_bound N)

def fiveTest (T : Data) := T.atNode 0 + 2*T.future 3 0 1
def nineTest (T : Data) := 11*(T.atNode 0+T.atNode 1) +
  4*(T.future 5 0 1 + T.future 5 1 2) + 5*unit

theorem five_score : fiveTest endGrid = 2320686718705627911555 := by decide +kernel
theorem nine_score : nineTest endGrid = 29905202216302481212709 := by decide +kernel

variable {T : Data} {F : Counts → ℚ}

theorem excludeFive (hf : Good F) (h : Controls T F) (he : fiveTest T < 3*unit)
    (N : ℕ) : operator 3 2 (N+9) F (flat 1) < 1 := by
  have hr : risk 3 (flat 1) (N+9) ≤ 1/2 := by
    have h0 := risk_uniform (by norm_num : (1:ℚ)<3) 1 (N+9)
    norm_num at h0
    exact h0
  have h1 := h.localBound 0 1 (by decide +kernel)
  have hu := h.future hf (p:=3) (i:=0) (x:=1) (by decide) (by decide +kernel) N
  have hl := child_min hf (by norm_num : (1:ℚ)<3) (N+8) 1
  rw [operator_flat (by norm_num : (1:ℚ)<3)]
  apply lt_of_le_of_lt (effect_g (by norm_num) (by norm_num) hl)
  have hm : max 0 (-((2:ℚ)*(1-risk 3 (flat 1) (N+9))-1)) = 0 :=
    max_eq_left (by linarith)
  rw [hm]
  have hh := Rat.natCast_lt_natCast.mpr he
  unfold fiveTest at hh
  push_cast at hh
  have hw := scale_pos
  have h2 : (T.atNode 0:ℚ)/scale + 2*(T.future 3 0 1:ℚ)/scale < 3 := by
    field_simp
    unfold scale
    linarith
  norm_num at hu
  simp only [div_eq_mul_inv] at h1 h2 hu
  linarith

theorem five_bound (hf : Good F) (h : Controls T F) (N : ℕ) {i x : ℕ}
    (hx : 1 ≤ x) (hi : (i,x) ∈ nodes) :
    operator 5 (4/3) (N+9) F (flat x) ≤
    ((x:ℚ)-1)/3 + (11*T.atNode i + 4*T.future 5 i x)/(15*scale) := by
  have h1 := h.localBound i x hi
  have hu := h.future hf (p:=5) (by decide) hi N
  have hl := child_min hf (by norm_num : (1:ℚ)<5) (N+8) x
  have hr := risk_uniform (by norm_num : (1:ℚ)<5) x (N+9)
  norm_num at hr hu
  have hx' : (1:ℚ) ≤ x := by exact_mod_cast hx
  have hm : max 0 (-((4/3:ℚ)*(1-risk 5 (flat x) (N+9))-1)) ≤ ((x:ℚ)-1)/3 :=
    max_le (by linarith) (by unfold flat;linarith)
  rw [operator_flat (by norm_num : (1:ℚ)<5)]
  apply le_trans (effect_g (by norm_num) (by norm_num) hl)
  rw [div_mul_eq_div_div]
  simp only [div_eq_mul_inv] at h1 hu ⊢
  linarith

theorem excludeNine (hf : Good F) (h : Controls T F) (he : nineTest T < 30*unit)
    (N : ℕ) :
    operator 3 (3/2) 1 (operator 5 (4/3) (N+9) F) (flat 1) < 1 := by
  let J := operator 5 (4/3) (N+9) F
  have hj : Good J := good_operator (by norm_num) (by norm_num) (by norm_num) _ hf
  have h1 := five_bound hf h N (i:=0) (x:=1) (by decide) (by decide +kernel)
  have h2 := five_bound hf h N (i:=1) (x:=2) (by decide) (by decide +kernel)
  have hs : J (flat 1) + J (flat 2) < 2 := by
    apply lt_of_le_of_lt (add_le_add h1 h2)
    have hw := scale_pos
    have hh := Rat.natCast_lt_natCast.mpr he
    unfold nineTest at hh
    push_cast at hh
    push_cast
    field_simp
    unfold scale
    linarith
  have hl := child_min hj (by norm_num : (1:ℚ)<3) 0 1
  rw [operator_flat (by norm_num : (1:ℚ)<3) _ 0]
  apply lt_of_le_of_lt (effect_g (by norm_num) (by norm_num) hl)
  simp only [risk,flat,mix,child,Nat.zero_add,Nat.mul_one]
  norm_num
  linarith

end Odd45.Wide
