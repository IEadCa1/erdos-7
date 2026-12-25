module

public import Odd45.Wide.SparseGrid

@[expose] public section

set_option autoImplicit false
namespace Odd45.Wide
open Odd45.Small Odd45.Joint Odd45.Unlimited

def rule (p k : ℕ) : Rule := ⟨⟨p,k⟩,false⟩

def succeeds (p k : ℕ) (T U : Data) : Bool :=
  let r := rule p k
  let b := r.b
  let t := p-1
  decide (7 ≤ p ∧ r.Valid ∧
    T.A*b+T.A+unit ≤ U.A*b ∧
    T.C*b*t^2 + T.C*(7*t^2+12*t+6) ≤ U.C*b*t^2) &&
    nodes.all fun u => decide (mainCheck r u.2 unit
      (T.atNode u.1) (T.future p u.1 u.2) (U.atNode u.1))

variable {F : Counts → ℚ} {T U : Data} {p k : ℕ}

theorem succeeded (h : succeeds p k T U = true) :
    7 ≤ p ∧ (rule p k).Valid ∧
    T.A*(rule p k).b+T.A+unit ≤ U.A*(rule p k).b ∧
    T.C*(rule p k).b*(p-1)^2 + T.C*(7*(p-1)^2+12*(p-1)+6) ≤
      U.C*(rule p k).b*(p-1)^2 := by
  unfold succeeds at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

theorem cap_eq (hp : 7 ≤ p) (k : ℕ) :
    (rule p k).cap = ((p:ℚ)-1)/(rule p k).b := by
  have e : (rule p k).d = p-1 := rfl
  rw [Rule.cap,e,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]

theorem polynomial_bound (h : succeeds p k T U = true)
    (hf : Good F) (ht : Controls T F) (n : ℕ) :
    Poly (U.A/scale) (U.C/scale) (operator p (rule p k).cap (n+1) F) := by
  obtain ⟨hp,hr,ha,hc⟩ := succeeded h
  have hp' : (1:ℚ)<p := hr.hp
  have h1 : (0:ℚ)<p-1 := by linarith
  have H := hr.cap1
  have hw := scale_pos
  have hb := hr.b0
  have hla : (T.A:ℚ)/scale + (rule p k).cap*((T.A:ℚ)/scale+1)/(p-1) ≤
      (U.A:ℚ)/scale := by
    have h1' : (T.A:ℚ)*(rule p k).b+T.A+scale ≤ (U.A:ℚ)*(rule p k).b :=
      by unfold scale;exact_mod_cast ha
    rw [cap_eq hp]
    field_simp
    linarith
  have hlc : (T.C:ℚ)/scale*(1 + (rule p k).cap*growth p) ≤ (U.C:ℚ)/scale := by
    have hu := Rat.natCast_le_natCast.mpr hc
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at hu
    push_cast at hu
    rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at hu
    rw [cap_eq hp]
    unfold growth
    field_simp
    linarith
  intro x
  have h0 : (0:ℚ) ≤ x := Nat.cast_nonneg _
  have hy : max 0 (-((rule p k).cap*(1-(x:ℚ)/(p-1))-1)) ≤
      (rule p k).cap*x/(p-1) := by
    have hc0 := hr.cap0
    exact max_le (by positivity) (by rw [mul_div_assoc];linarith)
  apply le_trans (transform_poly hp' hr.cap0 hr.cap_le (by positivity)
    (by positivity) hf ht.global _ x)
  have h2 := mul_le_mul_of_nonneg_right hla h0
  have h3 := mul_le_mul_of_nonneg_right hlc (show 0 ≤ (x:ℚ)^3 by positivity)
  simp only [div_eq_mul_inv] at hy h2 h3 ⊢
  linarith

theorem propagate (h : succeeds p k T U = true)
    (hf : Good F) (ht : Controls T F) (N : ℕ) :
    Controls U (operator p (rule p k).cap (height N p) F) := by
  obtain ⟨hp,hr,_⟩ := succeeded h
  have hp' : (1:ℚ)<p := hr.hp
  rw [show height N p = N+8+1 by simp [height,show p≠3 by omega,show p≠5 by omega]]
  refine ⟨polynomial_bound h hf ht _,?_⟩
  intro i x hi
  unfold succeeds at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  have hs := of_decide_eq_true (List.all_eq_true.mp h.2 (i,x) hi)
  rw [operator_flat hp']
  apply le_trans _ (step_bound hr _ _ _ _ _ scale_pos hs)
  exact effect_mono hr.p0 hr.cap0 hr.cap_le (Rule.risk_limit hr N x)
    (child_min hf hp' _ _) (ht.localBound _ _ hi) (ht.future hf (by omega : 1<p) hi N)

end Odd45.Wide
