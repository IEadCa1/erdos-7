module

public import Odd45.Arithmetic.Math
public import Odd45.Core.Compare
public import Odd45.Core.Stage
public import Odd45.Simple.Product
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section
set_option autoImplicit false

namespace Odd45.Joint
open Odd45.Small

/- A truncated geometric average. The last atom carries the full tail.
   Parameter p is rational in order to keep all later inequalities exact. -/
def mix (p : ℚ) : ℕ → (ℕ → ℚ) → ℚ
  | 0, f => f 0
  | h+1, f => ((p-1)*f 0 + mix p h (fun j => f (j+1)))/p

variable {p : ℚ}

theorem mix_succ (hp : 1 < p) (f : ℕ → ℚ) (h : ℕ) :
    mix p (h+1) f = mix p h f + (f (h+1) - f h)/p^(h+1) := by
  have hn : p ≠ 0 := by linarith
  induction h generalizing f with
  | zero =>
    simp only [mix]
    field_simp
    ring
  | succ h ih =>
    rw [mix, ih (fun j => f (j+1))]
    conv => rhs;lhs;rw [mix]
    rw [pow_succ p (h+1)]
    field_simp
    ring

theorem mix_const (hp : 1 < p) (h : ℕ) (a : ℚ) : mix p h (fun _ => a) = a := by
  induction h with
  | zero => rfl
  | succ h ih => rw [mix_succ hp,ih];ring

theorem mix_add (h : ℕ) (f g : ℕ → ℚ) :
    mix p h (fun i => f i + g i) = mix p h f + mix p h g := by
  induction h generalizing f g with
  | zero => rfl
  | succ h ih =>
    simp only [mix]
    rw [ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

theorem mix_mono (hp : 1 < p) (h : ℕ) {f g : ℕ → ℚ}
    (hb : ∀ i ≤ h, f i ≤ g i) : mix p h f ≤ mix p h g := by
  induction h generalizing f g with
  | zero => exact hb 0 (by omega)
  | succ h ih =>
    rw [mix,mix]
    apply div_le_div_of_nonneg_right _ (by linarith)
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (hb 0 (by omega)) (by linarith)
    · exact ih (fun i hi => hb (i+1) (by omega))

theorem mix_le (hp : 1 < p) (h : ℕ) {f : ℕ → ℚ} {a : ℚ}
    (hb : ∀ i ≤ h, f i ≤ a) : mix p h f ≤ a := by
  apply le_trans (mix_mono hp h (g:=fun _ => a) hb)
  exact (mix_const hp h a).le

theorem mix_ge (hp : 1 < p) (h : ℕ) {f : ℕ → ℚ} {a : ℚ}
    (hb : ∀ i ≤ h, a ≤ f i) : a ≤ mix p h f := by
  apply le_trans (mix_const hp h a).ge
  exact mix_mono hp h hb

theorem mix_linear (hp : 1 < p) (h : ℕ) (a b : ℚ) (ha : 0 ≤ a)
    {f : ℕ → ℚ} (hb : ∀ i ≤ h, f i ≤ b + (i:ℚ)*a) :
    mix p h f ≤ b + a/(p-1) := by
  have hq : 0 < p-1 := by linarith
  have hy : 0 < p := by linarith
  induction h generalizing f b with
  | zero =>
    rw [mix]
    have h0 := hb 0 (le_refl _)
    have := div_nonneg ha hq.le
    simp only [Nat.cast_zero, zero_mul] at h0
    linarith
  | succ h ih =>
    rw [mix]
    have hx := ih (a+b) (f:=fun i => f (i+1)) (by
      intro i hi
      have h1 := hb (i+1) (by omega)
      push_cast at h1
      linarith)
    have h0 := hb 0 (by omega)
    simp only [Nat.cast_zero, zero_mul,add_zero] at h0
    apply (div_le_iff₀ hy).mpr
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h0 hq.le) hx)
    exact le_of_eq (by field_simp; ring)

/- The union estimate for the current pure powers. -/
def risk (p : ℚ) (X : Counts) : ℕ → ℚ
  | 0 => 0
  | h+1 => risk p X h + X [h+1]/p^(h+1)

def sectionAt (X : Counts) : ℕ → Counts
  | 0 => fun i => X (0::i)
  | h+1 => fun i => sectionAt X h i + X ((h+1)::i)

def ordered (X Y : Counts) := ∀ i, X i ≤ Y i

theorem sec_base (X : Counts) (h : ℕ) : ordered (sectionAt X 0) (sectionAt X h) := by
  intro i
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem sec_add (X Y : Counts) (h : ℕ) :
    sectionAt (plus X Y) h = plus (sectionAt X h) (sectionAt Y h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    funext i
    simp only [sectionAt,ih,plus]
    omega

theorem sec_mono {X Y : Counts} (h : ℕ) (he : ordered X Y) :
    ordered (sectionAt X h) (sectionAt Y h) := by
  intro i
  induction h with
  | zero => exact he _
  | succ h ih =>
    simp only [sectionAt]
    exact Nat.add_le_add ih (he _)

theorem risk_add (X Y : Counts) (h : ℕ) :
    risk p (plus X Y) h = risk p X h + risk p Y h := by
  induction h with
  | zero => simp [risk]
  | succ h ih =>
    rw [risk,risk,risk,ih]
    simp only [plus,Nat.cast_add];ring

theorem risk_mono (hp : 1 < p) (h : ℕ) {X Y : Counts} (hx : ordered X Y) :
    risk p X h ≤ risk p Y h := by
  have hpos : 0 < p := by linarith
  induction h with
  | zero => exact le_refl _
  | succ h ih =>
    rw [risk,risk]
    exact add_le_add ih (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hx _)) (by positivity))

theorem sec_uniform (x h : ℕ) :
    sectionAt (fun _ => x) h = (fun _ => (h+1)*x) := by
  induction h with
  | zero => funext i;simp [sectionAt]
  | succ h ih =>
    funext i
    rw [sectionAt,ih]
    exact (Nat.succ_mul (h+1) x).symm

theorem risk_uniform (hp : 1 < p) (x h : ℕ) :
    risk p (fun _ => x) h ≤ (x:ℚ)/(p-1) := by
  have hq : 0 < p-1 := by linarith
  have hy : 0 < p := by linarith
  suffices hr : risk p (fun _ => x) h + x/((p-1)*p^h) = x/(p-1) by
    have : 0 ≤ (x:ℚ)/((p-1)*p^h) := by positivity
    linarith
  induction h with
  | zero => simp [risk]
  | succ h ih =>
    rw [risk,pow_succ,← ih]
    field_simp
    ring

end Odd45.Joint
