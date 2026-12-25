module

public import Odd45.Core.Finite

@[expose] public section
set_option autoImplicit false

namespace Odd45

variable {Ω Λ : Type}

def shortfall (a : Rat) := max 0 (1-a)
def surplus (a : Rat) := max 0 (a-1)

structure Hole (Ω : Type) where
  hit : Ω → Bool
  base : Ω → Rat
  budget : Rat
  credit : Rat

def Hole.prob (e : Hole Ω) (μ : Mean Ω) : Rat :=
  μ.E fun x => if e.hit x then 1 else 0

def Hole.loss (e : Hole Ω) (x : Ω) : Rat :=
  if e.hit x then shortfall (e.base x) else 0

structure Valid (μ : Mean Ω) (F : Ω → Rat) (e : Hole Ω) : Prop where
  baseBounds : ∀ x, 0 ≤ e.base x ∧ e.base x ≤ F x
  lower : 0 ≤ e.credit
  upper : e.credit ≤ e.budget
  probability : e.prob μ ≤ e.budget
  independent : μ.E e.loss = e.prob μ * μ.E (fun x => shortfall (e.base x))

def Covered (F : Ω → Rat) (es : List (Hole Ω)) : Prop :=
  ∀ x, 1 ≤ F x ∨ ∃ e ∈ es, e.hit x = true

theorem single_discount (u q y f : Rat) (hq : 0 ≤ q) (hu : q ≤ u)
    (hy : 0 ≤ y) (hf : y ≤ f) :
    u * shortfall y ≤ u - q*y + q*surplus f := by
  have h := Rat.mul_le_mul_of_nonneg_right hu hy
  have hl : 0 ≤ surplus f := by unfold surplus; rw [Rat.max_def]; split <;> grind
  have hr : y-1 ≤ surplus f := by unfold surplus; rw [Rat.max_def]; split <;> grind
  have hh := Rat.mul_nonneg hq hl
  have hk := Rat.mul_le_mul_of_nonneg_left hr hq
  unfold shortfall
  rw [Rat.max_def]
  split <;> grind

variable {μ : Mean Ω} {F : Ω → Rat}

theorem mean_discount {e : Hole Ω} (h : Valid μ F e) :
    μ.E e.loss ≤ e.budget - e.credit * μ.E e.base +
       e.credit * μ.E (fun x => surplus (F x)) := by
  have h0 := μ.nonnegative (fun x => shortfall (e.base x)) (by
    intro x; unfold shortfall; rw [Rat.max_def]; split <;> grind)
  rw [h.independent]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h.probability h0)
  have hp := μ.mono
    (f:=fun x => e.budget * shortfall (e.base x))
    (g:=fun x => e.budget - e.credit * e.base x + e.credit * surplus (F x))
    (by
      intro x
      exact single_discount _ _ _ _ h.lower h.upper (h.baseBounds x).1 (h.baseBounds x).2)
  rw [μ.scale,μ.add,μ.sub,μ.const,μ.scale,μ.scale] at hp
  exact hp

theorem loss_covered (es : List (Hole Ω)) (hc : Covered F es)
    (hv : ∀ e ∈ es, Valid μ F e) (x : Ω) :
    shortfall (F x) ≤ total (fun e => e.loss x) es := by
  have hp : ∀ e ∈ es, 0 ≤ e.loss x := by
    intro e _
    unfold Hole.loss shortfall
    rw [Rat.max_def]
    split <;> grind
  rcases hc x with h | ⟨e,he,h⟩
  · have hl := total_nonnegative _ _ hp
    unfold shortfall;rw [Rat.max_def];split <;> grind
  · apply Rat.le_trans _ (total_one _ _ hp e he)
    have hz := ((hv e he).baseBounds x).2
    unfold Hole.loss shortfall
    simp only [h, ↓reduceIte]
    rw [Rat.max_def,Rat.max_def]
    split <;> split <;> grind

theorem sum_discount (es : List (Hole Ω)) (hv : ∀ e ∈ es, Valid μ F e) :
    total (fun e => μ.E e.loss) es ≤
      total Hole.budget es - total (fun e => e.credit * μ.E e.base) es +
      total Hole.credit es * μ.E (fun x => surplus (F x)) := by
  induction es with
  | nil => simp [total] <;> grind
  | cons e es ih =>
    have h := mean_discount (hv e (by simp))
    have ht := ih (by intro t ts; exact hv t (by simp [ts]))
    simp only [total]
    grind

/-- Inequality (B1) for any finite list of bad events. The lower figure
    is a discount of a budget, not a lower bound on the event probability. -/
theorem rebate (es : List (Hole Ω)) (hc : Covered F es)
    (hv : ∀ e ∈ es, Valid μ F e) (hq : total Hole.credit es ≤ 1) :
    1 ≤ total Hole.budget es + μ.E F - total (fun e => e.credit * μ.E e.base) es := by
  have hp := μ.mono (loss_covered es hc hv)
  rw [mean_total μ Hole.loss es] at hp
  have hs := μ.nonnegative (fun x => surplus (F x)) (by
    intro x; unfold surplus; rw [Rat.max_def]; split <;> grind)
  have hh := Rat.mul_le_mul_of_nonneg_right hq hs
  have id : (fun x => shortfall (F x)) = (fun x => 1 - F x + surplus (F x)) := by
    funext x
    unfold shortfall surplus
    rw [Rat.max_def,Rat.max_def]
    split <;> split <;> grind
  rw [id,μ.add,μ.sub,μ.const] at hp
  have hd := sum_discount es hv
  grind

end Odd45
