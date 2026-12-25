module

public import Odd45.Joint.Kernel

@[expose] public section
set_option autoImplicit false
namespace Odd45.Joint
open Odd45.Small

/- Six layers suffice at the root. No bound on multiplicities inside the
   recursive comparison is imposed here. -/
def flat (x : ℕ) : Counts := fun _ => x
def clip (X : Counts) (j : ℕ) : Counts := fun i => min (X i) j

def phase (L : List Word) (X : Counts) (j : ℕ) : Counts :=
  fun i => clip X j i + if i ∈ L ∧ j < X i then 1 else 0

def filled (L : List Word) (j : ℕ) := phase L (flat (j+1)) j

theorem filled_eq (L : List Word) (j : ℕ) (i : Word) :
    filled L j i = j + if i ∈ L then 1 else 0 := by
  simp [filled,phase,flat,clip]

theorem phase_le (L : List Word) (X : Counts) (j : ℕ) : ordered (phase L X j) (filled L j) := by
  intro i
  rw [filled_eq]
  unfold phase clip;split <;> split <;> grind

theorem phase_step {i : Word} {L : List Word} (hi : i ∉ L) (X : Counts) (j : ℕ) :
    phase (i::L) X j =
      if j < X i then plus (phase L X j) (unity i) else phase L X j := by
  funext k
  by_cases h : k=i
  · subst k;by_cases e : j < X i <;> simp [phase,unity,plus,hi,e]
  · by_cases e : j < X i <;> simp [phase,unity,plus,h,e]

theorem full_step {i : Word} {L : List Word} (hi : i ∉ L) (j : ℕ) :
    filled (i::L) j = plus (filled L j) (unity i) := by
  unfold filled
  rw [phase_step hi,ite_eq_left (show j<flat (j+1) i from Nat.lt_succ_self _)]

def increase (F : Counts → ℚ) (i : Word) (L : List Word) (j : ℕ) :=
  F (plus (filled L j) (unity i)) - F (filled L j)

theorem inc_pos {F : Counts → ℚ} (hf : Good F) (i : Word) (L : List Word) (j : ℕ) :
    0 ≤ increase F i L j := by
  exact sub_nonneg.mpr (hf.inc _ _ (fun _ => Nat.le_add_right _ _))

theorem inc_mono {F : Counts → ℚ} (hf : Good F) (i : Word) (L : List Word)
    (j k : ℕ) (h : j ≤ k) : increase F i L j ≤ increase F i L k := by
  apply hf.diff
  intro t
  rw [filled_eq,filled_eq]
  omega

def running (a : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | j+1 => running a j + a j

theorem running_mono (a : ℕ → ℚ) (h : ∀ j, 0 ≤ a j) :
    Monotone (running a) := by
  intro i j le
  induction j with
  | zero =>
    rw [show i=0 by omega]
  | succ j ih =>
    by_cases e : i = j+1
    · exact le_of_eq (congrArg _ e)
    · rw [running]
      exact le_trans (ih (by omega)) (le_add_of_nonneg_right (h j))

def knotPrice {F : Counts → ℚ} (hf : Good F) (i : Word) (L : List Word) : Price where
  f := running (fun j => increase F i L (min j 5))
  L := increase F i L 5
  zero := rfl
  inc := by
    intro a b hab
    exact running_mono _ (fun j => inc_pos hf _ _ _) hab
  cv := by
    intro a b h
    simp only [slope,running,add_sub_cancel_left]
    exact inc_mono hf i L _ _ (by omega)
  cap := by
    intro a
    simp only [slope,running,add_sub_cancel_left]
    exact inc_mono hf i L _ _ (by omega)
  pos := inc_pos hf _ _ _

def prices {F : Counts → ℚ} (hf : Good F) : List Word → Bill
  | [] => []
  | i::L => (⟨i,knotPrice hf i L⟩ : Ticket)::prices hf L

variable {F : Counts → ℚ}

theorem prices_step (hf : Good F) (X : Counts) (i : Word) (L : List Word)
    (j : ℕ) (hj : j<6) :
    due (prices hf (i::L)) (clip X (j+1)) - due (prices hf (i::L)) (clip X j) =
      (if j<X i then increase F i L j else 0) +
      (due (prices hf L) (clip X (j+1)) - due (prices hf L) (clip X j)) := by
  have hi : pay (clip X (j+1)) ⟨i,knotPrice hf i L⟩ - pay (clip X j) ⟨i,knotPrice hf i L⟩ =
       if j<X i then increase F i L j else 0 := by
    unfold pay; simp only [clip,knotPrice]
    by_cases l : j < X i
    · rw [min_eq_right (by omega : j+1 ≤ X i), min_eq_right l.le,running,
        min_eq_left (by omega : j ≤ 5),ite_eq_left l,add_sub_cancel_left]
    · rw [min_eq_left (by omega : X i ≤ j+1),min_eq_left (by omega : X i ≤ j),ite_eq_right l]
      exact sub_self _
  simp only [prices,due,total] at *
  linarith

theorem part (hf : Good F) {L : List Word} (h : L.Nodup) (X : Counts) (j : ℕ) (hj : j<6) :
    F (phase L X j) - F (clip X j) ≤
      due (prices hf L) (clip X (j+1)) - due (prices hf L) (clip X j) := by
  induction L with
  | nil =>
    have hq : phase [] X j = clip X j := by funext t;simp [phase]
    rw [hq];simp [prices,due,total]
  | cons i L ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp h
    have h0 := ih ht
    rw [prices_step hf X i L j hj,phase_step hi]
    by_cases h1 : j < X i
    · rw [ite_eq_left h1,ite_eq_left h1]
      have hs := hf.diff _ _ (unity i) (phase_le L X j)
      unfold increase;linarith
    · rw [ite_eq_right h1,ite_eq_right h1,zero_add]
      exact h0

theorem same (hf : Good F) {L : List Word} (h : L.Nodup) (j : ℕ) (hj : j<6) :
    F (filled L j) - F (flat j) = diag (prices hf L) (j+1) - diag (prices hf L) j := by
  have h1 : clip (flat (j+1)) (j+1) = flat (j+1) := by funext i;simp [clip,flat]
  have h0 : clip (flat (j+1)) j = flat j := by funext i;simp [clip,flat]
  induction L with
  | nil =>
    have hq : filled [] j = flat j := by funext t;simp [filled_eq,flat]
    rw [hq];simp [prices,diag,due,total]
  | cons i L ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp h
    have hs := prices_step hf (flat (j+1)) i L j hj
    rw [h1,h0,ite_eq_left (show j<flat (j+1) i from Nat.lt_succ_self _)] at hs
    have ht' := ih ht
    rw [full_step hi]
    unfold increase at hs
    unfold diag at *
    unfold flat at *
    linarith

theorem zero_due (l : Bill) : due l (flat 0)=0 := by
  induction l with
  | nil => rfl
  | cons i L ih =>
    change i.rate.f 0 + due L (flat 0) = _
    rw [i.rate.zero,ih,zero_add]

theorem diag_bill (hf : Good F) {L : List Word} (h : L.Nodup) (j : ℕ) (hj : j≤6) :
    F (flat 0)+diag (prices hf L) j ≤ F (flat j) := by
  induction j with
  | zero =>
    change F (flat 0)+due (prices hf L) (flat 0) ≤ _
    rw [zero_due,add_zero]
  | succ j ih =>
    have h0 := ih (by omega)
    have hs := same hf h j (by omega)
    have hu := hf.inc (filled L j) (flat (j+1)) (by
      intro i;rw [filled_eq];unfold flat;split <;> omega)
    linarith

theorem full_bill (hf : Good F) {L : List Word} (h : L.Nodup) (X : Counts)
    (supp : ∀ i, i ∉ L → X i=0) (bound : ∀ i, X i≤6) :
    F X ≤ F (flat 0)+due (prices hf L) X := by
  suffices hx : ∀ j ≤ 6, F (clip X j) ≤ F (flat 0)+due (prices hf L) (clip X j) by
    have h6 : clip X 6=X := by funext i;exact min_eq_left (bound i)
    simpa [h6] using hx 6 (le_refl _)
  intro j hj
  induction j with
  | zero =>
    have e : clip X 0=flat 0 := by funext i;simp [clip,flat]
    rw [e,zero_due,add_zero]
  | succ j ih =>
    have hs := part hf h X j (by omega)
    have he : phase L X j = clip X (j+1) := by
      funext i
      unfold phase clip
      by_cases hb : i ∈ L
      · simp only [hb,true_and]
        split <;> omega
      · simp [hb,supp i hb]
    rw [he] at hs
    have h0 := ih (by omega)
    linarith

end Odd45.Joint
