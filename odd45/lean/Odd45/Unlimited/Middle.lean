module

public import Odd45.Unlimited.Far

@[expose] public section

set_option autoImplicit false
namespace Odd45.Unlimited
open Odd45.Small Odd45.Joint

/- Fixed-point arithmetic. Round upwards before each integer division. -/
def unit : ℕ := 1000000000000000000000
def scale : ℚ := (unit:ℚ)
theorem scale_pos : 0 < scale := by norm_num [scale,unit]

def nextC (t z : ℕ) := z + up (3*(7*t^2+12*t+6)*z + 4*unit) (2*t^3)

theorem cost_mid (t z : ℕ) (ht : 5 ≤ t) :
    2/(((t+1:ℕ):ℚ)-1)^3+z/scale*(1+(3/2)*growth (t+1:ℕ)) ≤
      (nextC t z:ℚ)/scale := by
  have h0 : 0<t := by omega
  have h1 : (0:ℚ)<t := by exact_mod_cast h0
  have hw := scale_pos
  have hh := up_ok (3*(7*t^2+12*t+6)*z+4*unit) (2*t^3) (by positivity)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  unfold nextC growth
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  field_simp
  unfold scale
  linarith

def Cubic (N b z : ℕ) := Realizes N b (Pure ((z:ℚ)/scale))

theorem drop_even (N a z : ℕ) (ha : 3 ≤ a) (h : Cubic N (2*(a+1)) z) :
    Cubic N (2*a+1) z := by
  obtain ⟨l,hl,hc⟩ := h
  refine ⟨l,skip hl (by omega) ?_,hc⟩
  intro q hq he hp
  have eq : q = 2*(a+1) := by omega
  have h2 := hp.eq_one_or_self_of_dvd 2 (by rw [eq];exact dvd_mul_right _ _)
  omega

theorem middle_odd (N a z : ℕ) (ha : 3 ≤ a) (h : Cubic N (2*a+1) z) :
    Cubic N (2*a) (nextC (2*a) z) := by
  obtain ⟨l,hl,hc⟩ := h
  have hp : 1 < ((2*a+1:ℕ):ℚ) := by exact_mod_cast (show 1 < 2*a+1 by omega)
  have ht : (3/2:ℚ) ≤ (2*a+1:ℕ) := by
    exact le_trans (by norm_num : (3/2:ℚ)≤2) (by exact_mod_cast (show 2 ≤ 2*a+1 by omega))
  have hv : (Gate.mk (2*a+1) (3/2)).Valid :=
    ⟨by dsimp;omega,by norm_num,ht⟩
  refine ⟨_,insert_gate hl (3/2) hv,?_⟩
  have hw := scale_pos
  have H : height N (2*a+1) = N+8+1 := by
    simp [height,show 2*a+1≠3 by omega,show 2*a+1≠5 by omega]
  rw [charge,H]
  exact pure_mono (transform_pure hp (by norm_num) ht (by positivity)
    (charge_good N hl.valid) hc (N+8) pure_three_halves) (cost_mid _ _ (by omega))

def factor (p d : ℕ) : Bool := decide (1 < d ∧ d < p ∧ p%d = 0)
theorem composite {p d : ℕ} (h : factor p d = true) : ¬p.Prime := by
  unfold factor at h
  obtain ⟨h1,h2,h3⟩ := of_decide_eq_true h
  intro hp
  have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h3)
  omega

/- One 10-bit entry per odd candidate in descending order. Zero keeps a
   coordinate. Every omitted candidate has a checked proper divisor. -/
def part (a : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, z, v => decide (z=v)
  | j+1, data, z, v =>
    let d := data%1024
    let t := 2*(a+j)
    (d==0 || factor (t+1) d) &&
      part a j (data >>> 10) (if d=0 then nextC t z else z) v

theorem part_ok {a j data z v : ℕ} (ha : 3 ≤ a) (he : part a j data z v = true)
    (N : ℕ) (h : Cubic N (2*(a+j)) z) : Cubic N (2*a) v := by
  induction j generalizing data z with
  | zero =>
    rw [part,decide_eq_true_eq] at he
    exact he ▸ h
  | succ j ih =>
    rw [part] at he
    dsimp only at he
    rw [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at he
    rw [← Nat.add_assoc] at h
    have h1 := drop_even N (a+j) z (by omega) h
    apply ih he.2
    split
    · exact middle_odd N _ z (by omega) h1
    · rename_i hno
      obtain ⟨l,hl,hc⟩ := h1
      refine ⟨l,skip hl (by omega) ?_,hc⟩
      intro q hq ht
      rw [show q=2*(a+j)+1 by omega]
      exact composite (he.1.resolve_left hno)

def bridge (a b z v : ℕ) : Prop := ∀ N : ℕ, Cubic N (2*b) z → Cubic N (2*a) v

theorem join {a b c x y z : ℕ} (l : bridge b c x y) (r : bridge a b y z) :
    bridge a c x z := fun N h => r N (l N h)

theorem certify {a b z v : ℕ} (data : ℕ)
    (he : (decide (3 ≤ a ∧ a ≤ b) && part a (b-a) data z v) = true) :
    bridge a b z v := by
  rw [Bool.and_eq_true,decide_eq_true_eq] at he
  intro N h
  exact part_ok he.1.1 he.2 N (by rwa [Nat.add_sub_of_le he.1.2])

end Odd45.Unlimited
