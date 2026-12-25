module

public import Odd45.Unlimited.Schedule

@[expose] public section

set_option autoImplicit false
namespace Odd45.Unlimited
open Odd45.Small Odd45.Joint

/- Two finite geometric-moment bounds. All inequalities hold for every
   finite exponent cutoff, even if the actual period is enormous. -/
def m3 (p j : ℚ) :=
  j^3 + (3*j^2+3*j+1)/(p-1) + (6*j+6)/(p-1)^2 + 6/(p-1)^3

def growth (p : ℚ) := 7/(p-1) + 12/(p-1)^2 + 6/(p-1)^3
def tailCost (p A C x j : ℚ) :=
  A*x*(j+1/(p-1)) + C*x^3*m3 p j

variable {p A C c : ℚ} {F : Counts → ℚ}

theorem moment_step (hp : 1<p) (j : ℚ) :
    ((p-1)*j^3 + m3 p (j+1))/p = m3 p j := by
  have h0 : 0<p := by linarith
  have h1 : 0<p-1 := by linarith
  unfold m3
  field_simp
  ring

theorem m3_ge (hp : 1<p) {j : ℚ} (hj : 0≤j) : j^3 ≤ m3 p j := by
  have h1 : 0<p-1 := by linarith
  unfold m3
  exact le_trans (le_trans (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity))

theorem grow_ge (hp : 1 < p) : 0 ≤ growth p := by
  have h1 : 0<p-1 := by linarith
  unfold growth;positivity

theorem poly_ge (hp : 1<p) (hA : 0≤A) (hC : 0≤C) (h : Poly A C F) (x j : ℕ) :
    F (flat (j*x)) ≤ tailCost p A C x j := by
  apply le_trans (h _)
  have h1 : 0<p-1 := by linarith
  push_cast
  unfold tailCost
  rw [mul_pow]
  have hu := mul_le_mul_of_nonneg_left (m3_ge hp (Nat.cast_nonneg (α:=ℚ) j))
    (show 0≤C*(x:ℚ)^3 by positivity)
  have hv : 0≤A*x*(1/(p-1)) := by positivity
  linarith

theorem mix_poly (hp : 1<p) (hA : 0≤A) (hC : 0≤C) (h : Poly A C F) (n j x : ℕ) :
    mix p n (fun i => F (flat ((i+j)*x))) ≤ tailCost p A C x j := by
  have h0 : 0<p := by linarith
  have h1 : 0<p-1 := by linarith
  induction n generalizing j with
  | zero => simpa [mix] using poly_ge hp hA hC h x j
  | succ n ih =>
    rw [mix,Nat.zero_add]
    have eq : (fun i : ℕ => F (flat ((i+1+j)*x))) =
        (fun i : ℕ => F (flat ((i+(j+1))*x))) := by
      funext i;rw [show i+1+j=i+(j+1) by omega]
    rw [eq]
    apply le_trans (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (h (j*x)) h1.le) (ih (j+1))) h0.le)
    push_cast
    apply le_of_eq
    unfold tailCost
    have hm := (div_eq_iff h0.ne').mp (moment_step hp j)
    rw [show m3 p (j+1) = m3 p j*p - (p-1)*j^3 by linarith]
    field_simp
    ring

theorem tail_as_growth (hp : 1<p) (A C x : ℚ) :
    tailCost p A C x 2 =
      A*x+C*x^3+p*(A*x/(p-1)+C*x^3*growth p) := by
  have h1 : 0<p-1 := by linarith
  unfold tailCost m3 growth
  field_simp
  ring

theorem effect_g {a z u : ℚ} (hp : 0 < p) (hc : 0 ≤ c)
    (hzu : z ≤ u) :
    effect p c a z u ≤ max 0 (-(c*(1-a)-1)) + z + c/p*(u-z) := by
  have hi := (Stage.inv_bounds (c*(1-a)-1)).2
  have h2 := mul_le_mul_of_nonneg_right hi
    (mul_nonneg (div_nonneg hc hp.le) (sub_nonneg.mpr hzu))
  unfold effect
  rw [common_formula,add_max]
  exact max_le (by linarith) (by linarith)

theorem transform_poly (hp : 1<p) (hc : 0≤c) (hc' : c ≤ p)
    (hA : 0≤A) (hC : 0≤C) (hf : Good F) (h : Poly A C F) (n x : ℕ) :
    operator p c (n+1) F (flat x) ≤
      max 0 (-(c*(1-(x:ℚ)/(p-1))-1)) + (A+c*A/(p-1))*x + C*(1+c*growth p)*x^3 := by
  have h0 : 0<p := by linarith
  have h1 : 0<p-1 := by linarith
  have hu : mix p n (child F x) ≤ tailCost p A C x 2 := by
    unfold child;simpa using mix_poly hp hA hC h n 2 x
  rw [tail_as_growth hp] at hu
  have hv : A*x+C*x^3 ≤ A*x+C*x^3+p*(A*x/(p-1)+C*x^3*growth p) := by
    have := grow_ge hp
    exact le_add_of_nonneg_right (by positivity)
  rw [operator_flat hp]
  apply le_trans (effect_mono h0 hc hc' (risk_uniform hp x (n+1))
    (child_min hf hp n x) (h x) hu)
  apply le_trans (effect_g h0 hc hv)
  apply le_of_eq
  field_simp
  ring

theorem transform_pure (hp : 1<p) (hc : 0≤c) (hc' : c ≤ p)
    (hC : 0≤C) (hf : Good F) (h : Pure C F) (n : ℕ) {K : ℚ}
    (hk : ∀ y : ℚ, 0≤y → max 0 (-(c*(1-y)-1)) ≤ K*y^3) :
    Pure (K/(p-1)^3 + C*(1+c*growth p)) (operator p c (n+1) F) := by
  intro x
  have h1 : 0<p-1 := by linarith
  have H : Poly 0 C F := fun x => by simpa using h x
  apply le_trans (transform_poly hp hc hc' le_rfl hC hf H n x)
  have hv := hk (x/(p-1)) (by positivity)
  simp only [zero_mul,mul_zero,zero_div,add_zero]
  rw [div_pow] at hv
  simp only [div_eq_mul_inv] at hv ⊢
  linarith

theorem pure_three_halves (y : ℚ) (hy : 0≤y) :
    max 0 (-((3/2)*(1-y)-1)) ≤ 2*y^3 := by
  have h : 0 ≤ (y+1)*(2*y-1)^2 := by positivity
  exact max_le (by positivity) (by linarith)

theorem pure_six_fifths (y : ℚ) (hy : 0≤y) :
    max 0 (-((6/5)*(1-y)-1)) ≤ (32/5)*y^3 := by
  have h : 0 ≤ (2*y+1)*(4*y-1)^2 := by positivity
  exact max_le (by positivity) (by linarith)

end Odd45.Unlimited
