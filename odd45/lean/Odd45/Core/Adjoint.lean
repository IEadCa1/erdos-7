module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
namespace Odd45.Forward
open Finset

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- H before subtracting the value at one. Here u is the clipping level. -/
def value (c u f g b eta : K) := f + g + c*b - (c-eta)*min b u

private theorem clip_step {x y u : K} (h : x ≤ y) :
    min y u - min x u ≤ y-x := by
  rcases le_total y u with h1|h1
  · rw [min_eq_left h1, min_eq_left (h.trans h1)]
  · rw [min_eq_right h1]
    rcases le_total x u with h2|h2
    · rw [min_eq_left h2]
      linarith only [h1]
    · rw [min_eq_right h2, sub_self]
      exact sub_nonneg.mpr h

/-- The concave lower bound for the difference of two clipped values (D5).
    It remains valid with any common lower clipping level tau. -/
theorem clipped_increment (c u tau f f' g g' b b' eta eta' : K)
    (hb : b ≤ b') (he : eta ≤ eta') (hc : eta' ≤ c) (hu : tau ≤ u) :
    (f'-f) + (g'-g) + eta'*(b'-b) + (eta'-eta)*min b tau ≤
      value c u f' g' b' eta' - value c u f g b eta := by
  have h0 := mul_nonneg (sub_nonneg.mpr hc)
    (sub_nonneg.mpr (clip_step (u:=u) hb))
  have h1 := mul_nonneg (sub_nonneg.mpr he)
    (sub_nonneg.mpr (min_le_min_left b hu))
  unfold value
  linarith only [h0,h1]

variable {ι κ : Type*}

/-- This is the homogeneous form of the clipping argument. The b j need
    not be probabilities. There is no division and no positivity
    assumption on individual Y j beyond the stated aggregate constraint. -/
theorem min_transport (J : Finset κ) (b Y v : κ → K) (tau : K)
    (hb : ∀ j ∈ J, 0 ≤ b j) (hv : ∀ j ∈ J, 0 ≤ v j)
    (hl : 1 ≤ ∑ j ∈ J, b j * Y j) :
    (∑ j ∈ J, b j * min (v j) (tau * Y j)) ≤
      (∑ j ∈ J, b j * Y j) * min (∑ j ∈ J, b j * v j) tau := by
  have hv' : 0 ≤ ∑ j ∈ J, b j * v j :=
    sum_nonneg fun j hj => mul_nonneg (hb j hj) (hv j hj)
  rcases le_total (∑ j ∈ J, b j * v j) tau with h|h
  · rw [min_eq_left h]
    apply le_trans _ (le_mul_of_one_le_left hv' hl)
    exact sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (min_le_left _ _) (hb j hj)
  · rw [min_eq_right h, sum_mul]
    apply sum_le_sum
    intro j hj
    have h' := mul_le_mul_of_nonneg_left (min_le_right (v j) (tau*Y j)) (hb j hj)
    rwa [← mul_assoc, mul_right_comm] at h'

/-- Finite form of the forward test. Combine (A5) and (A6) to
    force the next test to have value less than one.
    The tests can be restricted to the finite support of Y when omitted
    hinge contributions are nonnegative. An arbitrary family of clipped
    rows is allowed. -/
theorem adjoint_step (I : Finset ι) (J : Finset κ) (a tau : K)
    (b R Y : κ → K) (w : ι → K) (B : ι → κ → K)
    (hb : ∀ j ∈ J, 0 ≤ b j)
    (hR : ∀ j ∈ J, 0 ≤ R j)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hB : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ B i j)
    (cert : ∀ j ∈ J, a * Y j ≤ R j +
        ∑ i ∈ I, w i * min (B i j) (tau * Y j))
    (low : (∑ j ∈ J, b j * R j) +
        (∑ i ∈ I, w i * min (∑ j ∈ J, b j * B i j) tau) < a) :
    (∑ j ∈ J, b j * Y j) < 1 := by
  by_contra! h
  let L := ∑ j ∈ J, b j * Y j
  have hl : 1 ≤ L := h
  have hp : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have hR' : 0 ≤ ∑ j ∈ J, b j * R j :=
    sum_nonneg fun j hj => mul_nonneg (hb j hj) (hR j hj)
  have test : L*a ≤ (∑ j ∈ J, b j * R j) +
      ∑ i ∈ I, w i * (∑ j ∈ J, b j * min (B i j) (tau*Y j)) := by
    calc
      L*a = ∑ j ∈ J, b j * (a * Y j) := by
        unfold L
        rw [sum_mul]
        apply sum_congr rfl
        intro j _
        ring
      _ ≤ ∑ j ∈ J, b j * (R j + ∑ i ∈ I, w i * min (B i j) (tau * Y j)) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (cert j hj) (hb j hj)
      _ = _ := by
        simp only [mul_add, Finset.mul_sum, sum_add_distrib]
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have htest : (∑ i ∈ I, w i * (∑ j ∈ J, b j * min (B i j) (tau*Y j))) ≤
      L * (∑ i ∈ I, w i * min (∑ j ∈ J, b j * B i j) tau) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_left_comm L]
    exact mul_le_mul_of_nonneg_left
      (min_transport J b Y (B i) tau hb (hB i hi) hl) (hw i hi)
  have contra := mul_lt_mul_of_pos_left low hp
  rw [mul_add] at contra
  exact (not_lt_of_ge (test.trans (add_le_add
    (le_mul_of_one_le_left hR' hl) htest))) contra


/-- One full implication on a finite collection of hinge coefficients.
    A contains linear lower prices for the two increments. B contains lower
    prices for the base load at each row. beta accounts for the normalizing
    term at one. All parameters and prices may vary between rows. -/
theorem forward_stage (I : Finset ι) (J : Finset κ) (tau base : K)
    (b Y beta : κ → K) (w c cap f f' g g' x x' eta eta' : ι → K)
    (A B : ι → κ → K)
    (hb : ∀ j ∈ J, 0 ≤ b j) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hbeta : ∀ j ∈ J, 0 ≤ beta j) (hbase : (∑ j ∈ J, b j * beta j) ≤ base)
    (hA : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ A i j)
    (hB : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ B i j)
    (hlinear : ∀ i ∈ I, (∑ j ∈ J, b j * A i j) ≤
      (f' i - f i) + eta' i * (x' i - x i))
    (hload : ∀ i ∈ I, (∑ j ∈ J, b j * B i j) ≤ x i)
    (hx : ∀ i ∈ I, x i ≤ x' i)
    (he : ∀ i ∈ I, eta i ≤ eta' i)
    (hc : ∀ i ∈ I, eta' i ≤ c i)
    (hu : ∀ i ∈ I, tau ≤ cap i)
    (cert : ∀ j ∈ J, (1 - ∑ i ∈ I, w i * (g' i - g i)) * Y j ≤
        beta j + (∑ i ∈ I, w i * A i j) +
        ∑ i ∈ I, w i * (eta' i - eta i) * min (B i j) (tau * Y j))
    (low : (∑ i ∈ I, w i * (value (c i) (cap i) (f' i) (g' i) (x' i) (eta' i)
          - value (c i) (cap i) (f i) (g i) (x i) (eta i))) < 1 - base) :
    (∑ j ∈ J, b j * Y j) < 1 := by
  let q := fun i => w i * (eta' i - eta i)
  have hq : ∀ i ∈ I, 0 ≤ q i :=
    fun i hi => mul_nonneg (hw i hi) (sub_nonneg.mpr (he i hi))
  let R := fun j => beta j + ∑ i ∈ I, w i * A i j
  have hR : ∀ j ∈ J, 0 ≤ R j := by
    intro j hj
    exact add_nonneg (hbeta j hj)
      (sum_nonneg fun i hi => mul_nonneg (hw i hi) (hA i hi j hj))
  apply adjoint_step I J (1 - ∑ i ∈ I, w i * (g' i - g i)) tau b R Y q B hb hR hq hB cert
  have h1 : (∑ j ∈ J, b j * R j) =
      (∑ j ∈ J, b j * beta j) + ∑ i ∈ I, w i * ∑ j ∈ J, b j * A i j := by
    simp only [R, mul_add, sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h2 : (∑ i ∈ I, w i * ∑ j ∈ J, b j * A i j)
          + (∑ i ∈ I, q i * min (∑ j ∈ J, b j * B i j) tau)
          + (∑ i ∈ I, w i * (g' i - g i))
       ≤ (∑ i ∈ I, w i * (value (c i) (cap i) (f' i) (g' i) (x' i) (eta' i)
          - value (c i) (cap i) (f i) (g i) (x i) (eta i))) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have h3 := mul_le_mul_of_nonneg_left (hlinear i hi) (hw i hi)
    have h4 := mul_le_mul_of_nonneg_left
      (min_le_min_right tau (hload i hi)) (hq i hi)
    have h5 := mul_le_mul_of_nonneg_left
      (clipped_increment (c i) (cap i) tau (f i) (f' i) (g i) (g' i)
        (x i) (x' i) (eta i) (eta' i) (hx i hi) (he i hi) (hc i hi) (hu i hi))
      (hw i hi)
    dsimp [q] at h4 ⊢
    linarith only [h3,h4,h5]
  rw [h1]
  linarith only [hbase, lt_of_le_of_lt h2 low]

end Odd45.Forward

