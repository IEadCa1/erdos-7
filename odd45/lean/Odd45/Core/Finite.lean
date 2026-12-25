module

public import Std

@[expose] public section
set_option autoImplicit false

namespace Odd45

/- A positive linear expectation. The constructor below handles all finite
   probability spaces with rational atom weights, including zero weights. -/
structure Mean (Ω : Type) where
  E : (Ω → Rat) → Rat
  const : ∀ a, E (fun _ => a) = a
  add : ∀ f g, E (fun x => f x + g x) = E f + E g
  sub : ∀ f g, E (fun x => f x - g x) = E f - E g
  scale : ∀ c f, E (fun x => c * f x) = c * E f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → E f ≤ E g

variable {Ω : Type}
def weighted : List (Ω × Rat) → (Ω → Rat) → Rat
  | [], _ => 0
  | (x, a) :: xs, f => a * f x + weighted xs f

def fromList (atoms : List (Ω × Rat))
    (pos : ∀ q ∈ atoms, 0 ≤ q.2)
    (mass : weighted atoms (fun _ => 1) = 1) : Mean Ω where
  E := weighted atoms
  const := by
    intro a
    have h : ∀ L : List (Ω × Rat),
        weighted L (fun _ => a) = a * weighted L (fun _ => 1) := by
      intro L
      induction L with
      | nil => simp [weighted] <;> grind
      | cons q l ih =>
        obtain ⟨x,w⟩ := q
        simp only [weighted]; grind
    rw [h, mass]
    grind
  add := by
    intro f g
    clear pos mass
    induction atoms with
    | nil => simp [weighted] <;> grind
    | cons q l ih =>
      obtain ⟨x,w⟩ := q
      simp only [weighted]; grind
  sub := by
    intro f g
    clear pos mass
    induction atoms with
    | nil => simp [weighted] <;> grind
    | cons q l ih =>
      obtain ⟨x,w⟩ := q
      simp only [weighted]; grind
  scale := by
    intro c f
    clear pos mass
    induction atoms with
    | nil => simp [weighted] <;> grind
    | cons q l ih =>
      obtain ⟨x,w⟩ := q
      simp only [weighted]; grind
  mono := by
    intro f g h
    clear mass
    induction atoms with
    | nil => exact Rat.le_refl
    | cons q l ih =>
      obtain ⟨x,w⟩ := q
      have hw : 0 ≤ w := pos (x,w) (by simp)
      have hh := Rat.mul_le_mul_of_nonneg_left (h x) hw
      have ht := ih (by intro y hy; exact pos y (by simp [hy]))
      simp only [weighted]; grind

theorem Mean.nonnegative (μ : Mean Ω) (f : Ω → Rat) (h : ∀ x, 0 ≤ f x) :
    0 ≤ μ.E f := by
  have t := μ.mono (f:=fun _ => 0) (g:=f) h
  rw [μ.const] at t
  exact t

variable {ι : Type}
def total (f : ι → Rat) : List ι → Rat
  | [] => 0
  | i :: l => f i + total f l

theorem total_mono (f g : ι → Rat) (l : List ι) (h : ∀ i ∈ l, f i ≤ g i) :
    total f l ≤ total g l := by
  induction l with
  | nil => exact Rat.le_refl
  | cons i l ih =>
    have hh := h i (by simp)
    have ht := ih (by intro j hj; exact h j (by simp [hj]))
    simp only [total]; grind

theorem total_nonnegative (f : ι → Rat) (l : List ι) (h : ∀ i ∈ l, 0 ≤ f i) :
    0 ≤ total f l := by
  induction l with
  | nil => exact Rat.le_refl
  | cons i l ih =>
    have hh := h i (by simp)
    have ht := ih (by intro j hj; exact h j (by simp [hj]))
    simp only [total]; grind

theorem total_one (f : ι → Rat) (l : List ι) (h : ∀ i ∈ l, 0 ≤ f i)
    (j : ι) (hj : j ∈ l) : f j ≤ total f l := by
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    have hh := h i (by simp)
    have ht : ∀ k ∈ l, 0 ≤ f k := by intro k hk; exact h k (by simp [hk])
    rw [total]
    rcases List.mem_cons.mp hj with rfl | hj
    · have := total_nonnegative f l ht
      grind
    · have := ih ht hj
      grind

theorem mean_total (μ : Mean Ω) (f : ι → Ω → Rat) (l : List ι) :
    μ.E (fun x => total (fun i => f i x) l) = total (fun i => μ.E (f i)) l := by
  induction l with
  | nil => exact μ.const 0
  | cons i l ih =>
    simp only [total]
    rw [μ.add, ih]
end Odd45
