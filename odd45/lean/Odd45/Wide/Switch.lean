module

public import Odd45.Unlimited.StrictCore

@[expose] public section

set_option autoImplicit false
namespace Odd45.Wide
open Odd45.Small Odd45.Joint Odd45.Unlimited

/- Give the small coordinates their own heights. Above 5 all heights
   can be replaced by N+9. -/
def estimate (H : ℕ → ℕ) : List Gate → Counts → ℚ
  | [] => fun _ => 0
  | g::l => operator g.p g.c (H g.p) (estimate H l)

theorem estimate_good (H : ℕ → ℕ) {l : List Gate} (h : Unlimited.Valid l) : Good (estimate H l) := by
  induction l with
  | nil =>
    refine ⟨⟨fun _ _ _ => le_rfl,?_⟩,fun _ => le_rfl⟩
    intro;intros;simp [estimate]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    exact good_operator (by exact_mod_cast ha.1) ha.2.1 ha.2.2 _
      (ih (fun g hg => h g (List.mem_cons_of_mem _ hg)))

theorem estimate_tail {H : ℕ → ℕ} {N : ℕ}
    (hh : ∀ p, 5 < p → H p = N+9) (l : List Gate)
    (high : ∀ p ∈ l.map Gate.p, 5<p) :
    estimate H l = charge N l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [List.map_cons,List.forall_mem_cons] at high
    rw [estimate,charge,ih high.2,hh g.p high.1]
    have ht := high.1
    simp [height,show g.p≠3 by omega,show g.p≠5 by omega]

variable {Ω : Type}

def Lawful (μ : Mean Ω) (H : ℕ → ℕ) : List Gate → Box Ω → Prop
  | [], _ => False
  | r::_, .last e m => Local r.p (H r.p) μ (.last e m)
  | r::l, .more e m t => Local r.p (H r.p) μ (.more e m t) ∧ Lawful μ H l t

theorem local_of {H : ℕ → ℕ} {μ : Mean Ω} {r : Gate}
    {l : List Gate} {b : Box Ω} (h : Lawful μ H (r::l) b) :
    Local r.p (H r.p) μ b := by
  cases b <;> simp only [Lawful] at h
  · exact h
  · exact h.1

theorem forward_ok {H : ℕ → ℕ} {μ : Mean Ω} {r : Gate} {l : List Gate}
    {R : List (Box Ω)} (h : ∀ b ∈ R, Lawful μ H (r::l) b)
    (hc : Covers R (l.length + 1)) (w : Ω) (hw : localHit R w = false) :
    (∀ b ∈ forward w R, Lawful μ H l b) ∧ Covers (forward w R) l.length := by
  have h0 : ∀ q ∈ R, q.done w = false ∧ ∀ b ∈ q.send w, b ∈ forward w R := by
    clear h hc
    induction R with
    | nil => simp
    | cons a R ih =>
      rw [localHit,Bool.or_eq_false_iff] at hw
      rw [List.forall_mem_cons,forward]
      exact ⟨⟨hw.1,fun _ x => List.mem_append_left _ x⟩,
        fun q hq => ⟨(ih hw.2 q hq).1,
          fun _ x => List.mem_append_right _ ((ih hw.2 q hq).2 _ x)⟩⟩
  constructor
  · clear hc hw h0
    induction R with
    | nil => simp [forward]
    | cons a R ih =>
      rw [List.forall_mem_cons] at h
      intro q ht
      rw [forward,List.mem_append] at ht
      rcases ht with he | he
      · have ha := h.1
        cases a with
        | last => simp [Box.send] at he
        | more e m a =>
          simp only [Box.send] at he
          split at he
          · simp at he
            subst q
            exact ha.2
          · contradiction
      · exact ih h.2 q he
  · intro vs hh
    obtain ⟨q,hq,hm⟩ := hc (w::vs) (by simp [hh])
    obtain ⟨hp,ht⟩ := h0 q hq
    cases q with
    | last e m => simp [Box.done] at hp;simp [Box.contains,hp] at hm
    | more e m b =>
      rw [Box.contains] at hm
      exact ⟨b,ht b (by simp [Box.send,hm.1]),hm.2⟩


theorem forces (H : ℕ → ℕ) (μ : Mean Ω) (l : List Gate) (hl : Unlimited.Valid l) (R : List (Box Ω))
    (h : ∀ b ∈ R, Lawful μ H l b) (hc : Covers R l.length) :
    1 ≤ estimate H l (content R) := by
  induction l generalizing R with
  | nil =>
    obtain ⟨a,ha,_⟩ := hc [] rfl
    exact (h a ha).elim
  | cons g l ih =>
    have hg := hl g List.mem_cons_self
    have ht : Unlimited.Valid l := fun r hr => hl r (List.mem_cons_of_mem _ hr)
    rw [estimate]
    refine pullback (by exact_mod_cast hg.1) hg.2.1 (estimate_good H ht) R
      (fun b hb => local_of (h b hb)) ?_
    intro w hw
    have hv := forward_ok h hc w hw
    exact ih ht _ hv.1 hv.2

end Odd45.Wide
