module

public import Odd45.Joint.Recursion

@[expose] public section
set_option autoImplicit false
namespace Odd45.Joint
open Odd45.Small

abbrev Link := Rule × Row
abbrev Chain := List Link

def initial : Row := ⟨0,0⟩
def headRow : Chain → Row
  | [] => initial
  | a::_ => a.2

def valid : Chain → Bool
  | [] => true
  | (r,t)::l => decide (admissible r (headRow l) t) && valid l

def bound (N : ℕ) : Chain → Counts → ℚ
  | [] => fun _ => 0
  | (r,_)::l => transform N r (bound N l)

theorem bounds (N : ℕ) (l : Chain) (hl : valid l = true) :
    Bounds (headRow l) (bound N l) := by
  induction l with
  | nil =>
    have hf : Good (fun _ => 0) := by
      refine ⟨⟨fun _ _ _ => le_rfl,?_⟩,fun _ => le_rfl⟩
      intro;intros;simp
    refine ⟨hf,?_,?_⟩
    · intro i; simp [bound,headRow,initial]
    · intro i _; exact div_nonneg (Nat.cast_nonneg _) wpos.le
  | cons a l ih =>
    obtain ⟨r,t⟩ := a
    rw [valid,Bool.and_eq_true,decide_eq_true_eq] at hl
    exact next_bound hl.1 (ih hl.2) N

def close (T : Row) (g law : Grid) : Bool :=
  decide ((law.map fun t => t.2 * T.cell t.1).sum < mass g * scaleN)
def finalTest (l : Chain) : Bool :=
  pictures.all fun p => close (headRow l) p.1 p.2

def CoversAll (l : Chain) : Prop := valid l = true ∧ finalTest l = true

instance (l : Chain) : Decidable (CoversAll l) := by unfold CoversAll; infer_instance

theorem zero_bound (N : ℕ) (l : Chain) (hl : valid l = true) :
    bound N l (flat 0) = 0 := by
  have ht := bounds N l hl
  apply le_antisymm _ (ht.good.pos _)
  simpa using ht.global 0

set_option maxHeartbeats 1000000 in
theorem refuses_grid (N : ℕ) (l : Chain) (hcert : CoversAll l)
    (g law : Grid) (hg : (g,law) ∈ pictures) (X : ℕ → Counts)
    (hc : Controlled g X) (I : List Word) (hi : I.Nodup)
    (hx : ∀ p ∈ g, ∀ i, i ∉ I → X p.1 i = 0)
    (ha : ∀ p ∈ g, 1 ≤ bound N l (X p.1)) : False := by
  have hl : legal g law=true := List.all_eq_true.mp picture_bounds (g,law) hg
  have hm : close (headRow l) g law=true := List.all_eq_true.mp hcert.2 (g,law) hg
  have h0 := zero_bound N l hcert.1
  have ht := bounds N l hcert.1
  have hd := from_masks hl X hc
  let P := prices ht.good I
  have h1 : ∀ p ∈ g, 1 ≤ due P (X p.1) := by
    intro p hp
    have h6 (i : Word) : X p.1 i ≤ 6 := by
      obtain ⟨v,hv,hu⟩ := hd i
      exact le_trans (hu p hp) (hv.2.1 p hp).2
    have h := full_bill ht.good hi (X p.1) (hx p hp) h6
    rw [h0,zero_add] at h
    exact (ha p hp).trans h
  have h2 := sum_mono g (fun _ => 1) (fun i => due P (X i)) h1
  rw [sum_const,mul_one] at h2
  have h3 := le_trans h2 (bill_transfer X hd P)
  apply impossible g law 1 scaleN (diag P) (headRow l).cell (by decide) _ _
    (of_decide_eq_true hm)
  · intro p hp
    obtain ⟨v,hv,_⟩ := hd []
    have h6 := (hv.2.2.1 p hp).2
    have h4 := diag_bill ht.good hi p.1 h6
    rw [h0,zero_add] at h4
    have h5 := le_trans h4 (ht.nodes _ (le_trans h6 (by decide +kernel)))
    have h6' := (le_div_iff₀ wpos).mp h5
    change W * diag P p.1 ≤ _
    rw [mul_comm,Nat.cast_one,mul_one]
    exact h6'
  · simpa using h3

end Odd45.Joint
