module

public import Odd45.Unlimited.Schedule

@[expose] public section

set_option autoImplicit false
namespace Odd45.Unlimited
open Odd45.Small Odd45.Joint

variable {Ω : Type}

def Lawful (μ : Mean Ω) (N : ℕ) : List Gate → Box Ω → Prop
  | [], _ => False
  | r::_, .last e m => Local r.p (height N r.p) μ (.last e m)
  | r::l, .more e m t => Local r.p (height N r.p) μ (.more e m t) ∧ Lawful μ N l t

theorem local_of {N : ℕ} {μ : Mean Ω} {r : Gate}
    {l : List Gate} {b : Box Ω} (h : Lawful μ N (r::l) b) :
    Local r.p (height N r.p) μ b := by
  cases b <;> simp only [Lawful] at h
  · exact h
  · exact h.1

theorem forward_ok {N : ℕ} {μ : Mean Ω} {r : Gate} {l : List Gate}
    {R : List (Box Ω)} (h : ∀ b ∈ R, Lawful μ N (r::l) b)
    (hc : Covers R (l.length + 1)) (w : Ω) (hw : localHit R w = false) :
    (∀ b ∈ forward w R, Lawful μ N l b) ∧ Covers (forward w R) l.length := by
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


theorem forces (N : ℕ) (μ : Mean Ω) (l : List Gate) (hl : Valid l) (R : List (Box Ω))
    (h : ∀ b ∈ R, Lawful μ N l b) (hc : Covers R l.length) :
    1 ≤ charge N l (content R) := by
  induction l generalizing R with
  | nil =>
    obtain ⟨a,ha,_⟩ := hc [] rfl
    exact (h a ha).elim
  | cons g l ih =>
    have hg := hl g List.mem_cons_self
    have ht : Valid l := fun r hr => hl r (List.mem_cons_of_mem _ hr)
    rw [charge]
    refine pullback (by exact_mod_cast hg.1) hg.2.1 (charge_good N ht) R
      (fun b hb => local_of (h b hb)) ?_
    intro w hw
    have hv := forward_ok h hc w hw
    exact ih ht _ hv.1 hv.2

theorem content_flat (R : List (Box Ω)) (hr : (R.map Box.key).Nodup) :
    ordered (content R) (flat 1) := by
  induction R with
  | nil => exact fun _ => Nat.zero_le _
  | cons q R ih =>
    rw [List.map_cons,List.nodup_cons] at hr
    intro i
    rw [content,vectorAdd]
    by_cases e : i = q.key
    · subst i
      have ht := content_support R q.key
        (fun b hb he => hr.1 (List.mem_map.mpr ⟨b,hb,he⟩))
      simp [unity,ht,flat]
    · simpa [plus,unity,e] using ih hr.2 i

end Odd45.Unlimited
