module

public import Odd45.Core.Rebate

@[expose] public section
set_option autoImplicit false
namespace Odd45

/- The two comparisons used per subset are given explicitly as hypotheses
   of a plan. The mix does not compare a signed difference as a dcx map. -/

variable {Ω Λ : Type} {μ : Mean Ω} {ν : Mean Λ}
variable {F : Ω → Rat} {G : Λ → Rat}

structure Plan (Ω Λ : Type) where
  pi : Hole Ω → Rat
  beta : Hole Ω → Rat
  mask : Hole Ω → Λ → Bool
  rem : Hole Ω → Ω → Rat

def Plan.piece (P : Plan Ω Λ) (G : Λ → Rat) (e : Hole Ω) (y : Λ) : Rat :=
  if P.mask e y then G y else 0

structure Checks (μ : Mean Ω) (F : Ω → Rat) (ν : Mean Λ) (G : Λ → Rat)
    (P : Plan Ω Λ) (e : Hole Ω) : Prop where
  pi_lo : 0 ≤ P.pi e
  pi_hi : P.pi e ≤ 1
  beta_lo : 0 ≤ P.beta e
  credit : e.credit = P.beta e * P.pi e
  inner : μ.E F ≤ μ.E (fun x => P.pi e * e.base x + P.rem e x)
  outer : μ.E (P.rem e) ≤ ν.E (fun y => G y - P.piece G e y)

variable {P : Plan Ω Λ}

theorem transfer_one {e : Hole Ω} (h : Checks μ F ν G P e) :
    P.beta e * ν.E (P.piece G e) ≤
      e.credit * μ.E e.base + P.beta e * (ν.E G - μ.E F) := by
  have h1 := h.inner
  have h2 := h.outer
  rw [μ.add,μ.scale] at h1
  rw [ν.sub] at h2
  have h3 : ν.E (P.piece G e) ≤ P.pi e * μ.E e.base + (ν.E G - μ.E F) := by grind
  have h4 := Rat.mul_le_mul_of_nonneg_left h3 h.beta_lo
  rw [h.credit]
  grind

theorem transfer_all (es : List (Hole Ω)) (hc : ∀ e ∈ es, Checks μ F ν G P e) :
    total (fun e => P.beta e * ν.E (P.piece G e)) es ≤
    total (fun e => e.credit*μ.E e.base) es + total P.beta es * (ν.E G - μ.E F) := by
  induction es with
  | nil => simp [total] <;> grind
  | cons e es ih =>
    have h := transfer_one (hc e (by simp))
    have ht := ih (by intro z hz; exact hc z (by simp [hz]))
    simp only [total]
    grind

theorem transfer_bound (es : List (Hole Ω))
    (hcover : Covered F es) (hgood : ∀ e ∈ es, Valid μ F e)
    (hcomp : μ.E F ≤ ν.E G) (hc : ∀ e ∈ es, Checks μ F ν G P e)
    (budget : total P.beta es ≤ 1) :
    1 ≤ total Hole.budget es +
        ν.E (fun y => G y - total (fun e => P.beta e * P.piece G e y) es) := by
  have hcred : total Hole.credit es ≤ 1 := by
    apply Rat.le_trans _ budget
    apply total_mono
    intro e he
    have k := hc e he
    have hu := Rat.mul_le_mul_of_nonneg_left k.pi_hi k.beta_lo
    rw [k.credit]
    grind
  have h1 := rebate es hcover hgood hcred
  have h2 := transfer_all es hc
  have hd : 0 ≤ ν.E G - μ.E F := by grind
  have h3 := Rat.mul_le_mul_of_nonneg_right budget hd
  have he : (fun e => ν.E (fun y => P.beta e * P.piece G e y)) =
      (fun e => P.beta e * ν.E (P.piece G e)) := by
    funext e
    exact ν.scale (P.beta e) (P.piece G e)
  rw [ν.sub,mean_total ν (fun e y => P.beta e * P.piece G e y),he]
  grind

end Odd45
