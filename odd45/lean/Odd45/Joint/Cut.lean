module

public import Odd45.Joint.Fill

@[expose] public section
set_option autoImplicit false

namespace Odd45.Joint
open Odd45.Small

variable {Ω : Type}

def depth : Box Ω → ℕ
  | .last e _ => e
  | .more e _ _ => e

def event : Box Ω → Ω → Bool
  | .last _ p => p
  | .more _ p _ => p

def tailKey : Box Ω → Word
  | .last .. => []
  | .more _ _ r => r.key

theorem key_eq (q : Box Ω) : q.key = depth q :: tailKey q := by cases q <;> rfl

structure Local (p : ℚ) (H : ℕ) (μ : Mean Ω) (q : Box Ω) : Prop where
  cap : depth q ≤ H
  universal : depth q = 0 → ∀ x, event q x = true
  bound : μ.E (bad (event q)) ≤ 1/p^depth q
  final : tailKey q = [] → 0 < depth q

def masks (test : Box Ω → Prop) [DecidablePred test] : List (Box Ω) → Counts
  | [] => flat 0
  | q::l => if test q then plus (masks test l) (unity (tailKey q)) else masks test l

def here (t : ℕ) (w : Ω) (l : List (Box Ω)) :=
  masks (fun q => depth q = t ∧ event q w = true) l

def fullAt (t : ℕ) (l : List (Box Ω)) :=
  masks (fun q => depth q = t) l

def reached (h : ℕ) (w : Ω) (l : List (Box Ω)) :=
  masks (fun q => depth q ≤ h ∧ event q w = true) l

theorem masks_mono (f g : Box Ω → Prop) [DecidablePred f] [DecidablePred g]
    (l : List (Box Ω)) (h : ∀ q ∈ l, f q → g q) :
    ordered (masks f l) (masks g l) := by
  intro i
  induction l with
  | nil => exact le_rfl
  | cons q l ih =>
    rw [List.forall_mem_cons] at h
    have hh := ih h.2
    rw [masks,masks]
    have := h.1
    split <;> split <;> (try simp only [plus]) <;> grind

theorem full_eq (l : List (Box Ω)) (t : ℕ) (i : Word) :
    fullAt t l i = content l (t::i) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    unfold fullAt at *
    rw [masks,content,vectorAdd,key_eq]
    by_cases hd : depth q=t
    · simp only [hd,ite_true,plus,ih,unity,List.cons.injEq,true_and]
      omega
    · simp [hd,Ne.symm hd,unity,ih]

theorem through (l : List (Box Ω)) (h : ℕ) :
    sectionAt (content l) h = masks (fun q => depth q ≤ h) l := by
  induction h with
  | zero =>
    funext i
    simp only [sectionAt,Nat.le_zero_eq]
    exact (full_eq l 0 i).symm
  | succ h ih =>
    funext i
    rw [sectionAt,ih]
    dsimp only
    rw [← full_eq]
    unfold fullAt
    clear ih
    induction l with
    | nil => rfl
    | cons q l ih =>
      simp only [masks]
      split <;> split <;> split <;> (try simp only [plus]) <;> omega

theorem through_live (l : List (Box Ω)) (h : ℕ) (w : Ω) :
    reached (h+1) w l = plus (reached h w l) (here (h+1) w l) := by
  funext i
  unfold reached here
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [masks,plus] at *
    by_cases e : event q w = true
    · simp only [e,and_true]
      split <;> split <;> split <;> (try simp only [plus]) <;> omega
    · simp [e,ih]

theorem dominated (l : List (Box Ω)) (h : ℕ) (w : Ω) :
    ordered (reached h w l) (sectionAt (content l) h) := by
  rw [through]
  exact masks_mono _ _ _ (fun _ _ h => h.1)

theorem none_active {p : ℚ} {H : ℕ} {μ : Mean Ω} (l : List (Box Ω))
    (good : ∀ q ∈ l, Local p H μ q) (w : Ω) :
    reached 0 w l = sectionAt (content l) 0 := by
  apply funext
  intro i
  apply Nat.le_antisymm (dominated l 0 w i)
  rw [through]
  apply masks_mono _ _ _ _ i
  intro q hq ht
  exact ⟨ht,(good _ hq).universal (by omega) w⟩

theorem after_hit (l : List (Box Ω)) (w : Ω) (H : ℕ) (cap : ∀ q ∈ l, depth q ≤ H) :
    ordered (content (forward w l)) (reached H w l) := by
  intro i
  induction l with
  | nil => exact le_rfl
  | cons q l ih =>
    rw [List.forall_mem_cons] at cap
    have h := ih cap.2
    have hh := cap.1
    clear ih cap
    unfold reached at *
    rw [forward,content_append,vectorAdd,masks]
    simp only [hh,true_and]
    cases q with
    | last e b =>
      rw [show event (Box.last e b) w = b w by rfl]
      cases he : b w <;> simp [Box.send,content,plus] <;> omega
    | more e b t =>
      rw [show event (Box.more e b t) w = b w by rfl]
      cases he : b w <;> simp [Box.send,content,he,plus,tailKey,vectorAdd] <;> omega

theorem always (X Y : Counts) : ordered X (plus X Y) := fun _ => Nat.le_add_right _ _

theorem stage_base (l : List (Box Ω)) (w : Ω) {H : ℕ} {p : ℚ} {μ : Mean Ω}
    (good : ∀ q ∈ l, Local p H μ q) :
    ordered (sectionAt (content l) 0) (reached H w l) := by
  rw [← none_active l good w]
  exact masks_mono _ _ _ (fun _ _ a => ⟨le_trans a.1 (Nat.zero_le H),a.2⟩)

end Odd45.Joint
