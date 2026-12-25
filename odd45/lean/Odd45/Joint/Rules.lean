module

public import Odd45.Joint.Envelope

@[expose] public section
set_option autoImplicit false

namespace Odd45.Joint
open Odd45.Small

/- Parameter and Boolean checks. "short" fixes the 7-coordinate at
   height two; every unmarked coordinate can have arbitrarily many levels. -/
structure Rule where
  s : Step
  short : Bool

namespace Rule
variable (r : Rule)

def p := r.s.p
def k := r.s.k
def n := if r.short then r.p+1 else 1
def d := if r.short then r.p^2 else r.p-1
def b := r.d-r.n*r.k
def e (x : ℕ) := r.b+r.n*(r.k-x)
def j (x : ℕ) := r.n*(x-r.k)
def cap : ℚ := (r.d:ℚ)/r.b
def sigma : ℚ := (r.n:ℚ)/r.d
def last (N : ℕ) := if r.short then 1 else N+8
def height (N : ℕ) := r.last N + 1

def Valid : Prop :=
  1 < r.p ∧ 0 < r.n ∧ 0 < r.b ∧ r.d=r.b+r.n*r.k ∧ r.d ≤ r.p*r.b

instance : Decidable r.Valid := by unfold Valid; infer_instance

variable {r}
theorem Valid.hp (h : r.Valid) : 1 < (r.p:ℚ) := by exact_mod_cast h.1
theorem Valid.p0 (h : r.Valid) : 0 < (r.p:ℚ) := by linarith [h.hp]
theorem Valid.b0 (h : r.Valid) : 0 < (r.b:ℚ) := by exact_mod_cast h.2.2.1
theorem Valid.eq (h : r.Valid) : (r.d:ℚ)=r.b+(r.n:ℚ)*r.k := by
  exact_mod_cast h.2.2.2.1
theorem Valid.d0 (h : r.Valid) : 0 < (r.d:ℚ) := by
  have := h.b0
  rw [h.eq]; positivity
theorem Valid.e0 (h : r.Valid) (x : ℕ) : 0 < (r.e x:ℚ) := by
  have := h.b0
  rw [e];push_cast; positivity
theorem Valid.cap1 (h : r.Valid) : 1 ≤ r.cap := by
  rw [cap,le_div_iff₀ h.b0,one_mul,h.eq]
  exact le_add_of_nonneg_right (by positivity)
theorem Valid.cap0 (h : r.Valid) : 0 ≤ r.cap := le_trans (by norm_num) h.cap1
theorem Valid.cap_le (h : r.Valid) : r.cap ≤ r.p := by
  rw [cap,div_le_iff₀ h.b0]
  exact_mod_cast h.2.2.2.2

theorem risk_limit (h : r.Valid) (N x : ℕ) :
    risk r.p (flat x) (r.height N) ≤ r.sigma*x := by
  have h0 := h.p0
  unfold height last sigma
  cases hs : r.short
  · simp only [Bool.false_eq_true,ite_false,n,d,hs]
    rw [Nat.cast_sub (by have := h.1;omega : 1 ≤ r.p),Nat.cast_one]
    unfold flat;simpa only [div_eq_mul_inv,one_mul,mul_comm] using risk_uniform h.hp x (N+8+1)
  · simp only [n,d,hs,ite_true,risk,flat]
    push_cast
    apply le_of_eq
    field_simp
    ring

theorem child_limit {F : Counts → ℚ} {L : ℚ} (hl : 0 ≤ L)
    (lin : ∀ j : ℕ, F (flat j) ≤ L*j)
    (h : r.Valid) (N x : ℕ) :
    mix r.p (r.last N) (child F x) ≤ L*x*(1+r.p*r.sigma) := by
  have h0 := h.p0
  unfold last sigma
  cases hs : r.short
  · simp only [Bool.false_eq_true,ite_false,n,d,hs]
    rw [Nat.cast_sub (by have := h.1;omega : 1 ≤ r.p),Nat.cast_one]
    simpa [one_div,div_eq_mul_inv] using child_gain hl lin h.hp (N+8) x
  · simp only [n,d,hs,ite_true,mix,child]
    have h1 := h.hp
    have hs1 := mul_le_mul_of_nonneg_left (lin (2*x)) (show 0 ≤ (r.p:ℚ)-1 by linarith)
    have hs2 := lin (3*x)
    push_cast at *
    apply (div_le_iff₀ h0).mpr
    apply le_trans (add_le_add hs1 hs2)
    apply le_of_eq
    field_simp
    ring

theorem parameters (h : r.Valid) (x : ℕ) :
    let y := r.cap*(1-r.sigma*x)-1
    max 0 (-y) = (r.j x:ℚ)/r.b ∧ Stage.inv y = (r.b:ℚ)/r.e x := by
  intro y
  have h1 := h.d0
  have h2 := h.b0
  have h3 := h.e0 x
  have hy : y = ((r.d:ℚ)-r.n*x-r.b)/r.b := by
    unfold y cap sigma
    field_simp
  by_cases hl : x ≤ r.k
  · have e : (r.e x:ℚ) = (r.d:ℚ)-r.n*x := by
      rw [e,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hl,h.eq]
      ring
    have ej : r.j x = 0 := by simp [j,Nat.sub_eq_zero_of_le hl]
    have hy' : y = ((r.e x:ℚ)-r.b)/r.b := by rw [hy,e]
    have h0 : 0 ≤ y := by
      rw [hy']
      apply div_nonneg _ h2.le
      apply sub_nonneg.mpr
      exact_mod_cast (Nat.le_add_right r.b (r.n*(r.k-x)))
    rw [max_eq_left (by linarith : -y ≤ 0),ej]
    refine ⟨by simp,?_⟩
    unfold Stage.inv
    rw [max_eq_right h0,hy',show 1+((r.e x:ℚ)-r.b)/r.b = r.e x / (r.b:ℚ) by
      field_simp;ring]
    field_simp
  · have e : r.e x = r.b := by simp [e,Nat.sub_eq_zero_of_le (by omega : r.k ≤ x)]
    have ej : (r.j x:ℚ) = (r.n:ℚ)*x-r.n*r.k := by
      rw [j,Nat.cast_mul,Nat.cast_sub (by omega : r.k ≤ x)];ring
    have hy' : y = -((r.j x:ℚ)/r.b) := by rw [hy,h.eq,ej];ring
    have h0 : y ≤ 0 := by rw [hy'];exact neg_nonpos.mpr (by positivity)
    rw [max_eq_right (by linarith : 0 ≤ -y),e]
    refine ⟨by rw [hy',neg_neg],?_⟩
    unfold Stage.inv
    rw [max_eq_left h0,add_zero]
    field_simp
end Rule

def mainCheck (r : Rule) (x W Z U V : ℕ) : Prop :=
  let t := r.e x
  let y := r.j x*W*r.p*t + Z*r.p*t*r.b
  y + U*r.d*r.b ≤ V*r.p*t*r.b + Z*r.d*r.b ∧
  y + U*r.d*t + W*r.b*r.b*r.p ≤ V*r.p*t*r.b + Z*r.d*t + W*r.b*t*r.p

instance (r : Rule) (x W Z U V : ℕ) : Decidable (mainCheck r x W Z U V) := by
  unfold mainCheck;dsimp only;infer_instance

theorem step_bound {r : Rule} (hr : r.Valid) (x W Z U V : ℕ)
    (hw : 0 < (W:ℚ)) (hm : mainCheck r x W Z U V) :
    effect r.p r.cap (r.sigma*x) ((Z:ℚ)/W) ((U:ℚ)/W) ≤ (V:ℚ)/W := by
  obtain ⟨h1,h2⟩ := Rule.parameters hr x
  have hp := hr.p0
  have he := hr.e0 x
  have hb := hr.b0
  have hd := hr.d0
  unfold effect
  rw [common_formula,h1,h2,add_max]
  obtain ⟨m1,m2⟩ := hm
  have cast1 := Rat.natCast_le_natCast.mpr m1
  have cast2 := Rat.natCast_le_natCast.mpr m2
  push_cast at cast1 cast2
  unfold Rule.cap
  apply max_le
  · field_simp
    linarith
  · field_simp
    linarith

end Odd45.Joint
