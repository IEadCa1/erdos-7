module

public import Odd45.Core.Finite

@[expose] public section
set_option autoImplicit false

namespace Odd45

variable {Ω Λ ι : Type}

abbrev VectorN (ι : Type) := ι → Nat

def plus (x y : VectorN ι) : VectorN ι := fun i => x i + y i

structure Dcx (F : VectorN ι → Rat) : Prop where
  inc : ∀ x y, (∀ i, x i ≤ y i) → F x ≤ F y
  diff : ∀ x y d, (∀ i, x i ≤ y i) → F (plus x d) - F x ≤ F (plus y d) - F y

structure Term (Ω Λ ι : Type) where
  step : VectorN ι
  actual : Ω → Bool
  aligned : Λ → Bool

abbrev Block (Ω Λ ι : Type) := List (Term Ω Λ ι)

def ind (x : Bool) : Rat := if x then 1 else 0

def load (p : Term Ω Λ ι → Bool) : Block Ω Λ ι → VectorN ι
  | [] => fun _ => 0
  | a :: t => if p a then plus (load p t) a.step else load p t

def full (t : Block Ω Λ ι) := load (fun _ => true) t
def left (t : Block Ω Λ ι) (x : Ω) := load (fun a => a.actual x) t
def right (t : Block Ω Λ ι) (x : Λ) := load (fun a => a.aligned x) t

theorem load_full (p : Term Ω Λ ι → Bool) (t : Block Ω Λ ι)
    (h : ∀ a ∈ t, p a = true) : load p t = full t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    have h1 := h a (by simp)
    have h2 := ih (by intro b hb; exact h b (by simp [hb]))
    rw [load,ite_eq_left h1,h2]
    rfl

theorem load_le (p : Term Ω Λ ι → Bool) (t : Block Ω Λ ι) (i : ι) :
    load p t i ≤ full t i := by
  induction t with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    change load p (a::t) i ≤ full t i + a.step i
    rw [load]
    split
    · exact Nat.add_le_add_right ih _
    · omega

/-- The list is written in reverse order of adding terms.
Every new comparator event forces all terms to its right. -/
def Nested (μ : Mean Ω) (ν : Mean Λ) : Block Ω Λ ι → Prop
  | [] => True
  | a::ts => μ.E (fun x => ind (a.actual x)) ≤ ν.E (fun x => ind (a.aligned x)) ∧
             (∀ x, a.aligned x = true → ∀ b ∈ ts, b.aligned x = true) ∧ Nested μ ν ts

theorem compare (F : VectorN ι → Rat) (hf : Dcx F) (μ : Mean Ω) (ν : Mean Λ)
    (t : Block Ω Λ ι) (ht : Nested μ ν t) :
    μ.E (fun x => F (left t x)) ≤ ν.E (fun x => F (right t x)) := by
  induction t with
  | nil =>
    change μ.E (fun _ => F (fun _ => 0)) ≤ ν.E (fun _ => F (fun _ => 0))
    rw [μ.const,ν.const]
    exact Rat.le_refl
  | cons a t ih =>
    rw [Nested] at ht
    obtain ⟨hp,hn,ht⟩ := ht
    have h0 := ih ht
    let d := F (plus (full t) a.step) - F (full t)
    have hd : 0 ≤ d := by
      have aux := hf.inc (full t) (plus (full t) a.step) (by intro i; exact Nat.le_add_right _ _)
      unfold d
      grind
    have h1 : ∀ x, F (left (a::t) x) ≤ F (left t x) + d*ind (a.actual x) := by
      intro x
      have hle : ∀ i, left t x i ≤ full t i := load_le _ _
      have h := hf.diff (left t x) (full t) a.step hle
      have eq : F (left (a::t) x) = if a.actual x then F (plus (left t x) a.step) else F (left t x) := by
        unfold left;rw [load];split <;> rfl
      rw [eq]; unfold ind d
      cases a.actual x <;> simp <;> grind
    have h2 : (fun x => F (right (a::t) x)) =
        (fun x => F (right t x) + d*ind (a.aligned x)) := by
      funext x
      by_cases hy : a.aligned x = true
      · have hz : right t x = full t := load_full _ _ (hn x hy)
        have hstep : right (a::t) x = plus (right t x) a.step := by
          unfold right;rw [load,ite_eq_left hy]
        rw [hstep,hz]
        unfold d ind
        rw [ite_eq_left hy]
        grind
      · have hstep : right (a::t) x = right t x := by
          unfold right;rw [load,ite_eq_right hy]
        rw [hstep];unfold ind;rw [ite_eq_right hy];grind
    have h3 := μ.mono h1
    rw [μ.add,μ.scale] at h3
    rw [h2,ν.add,ν.scale]
    have hm := Rat.mul_le_mul_of_nonneg_left hp hd
    grind

end Odd45
