module

public import Odd45.Joint.Chain

@[expose] public section
set_option autoImplicit false
namespace Odd45.Joint
open Odd45.Small

variable {Ω : Type}

def Strong (μ : Mean Ω) (N : ℕ) : Chain → Box Ω → Prop
  | [], _ => False
  | (r,_)::_, .last e m => Local r.p (r.height N) μ (.last e m)
  | (r,_)::l, .more e m t => Local r.p (r.height N) μ (.more e m t) ∧ Strong μ N l t

theorem local_of {N : ℕ} {μ : Mean Ω} {r : Rule} {t : Row}
    {l : Chain} {b : Box Ω} (h : Strong μ N ((r,t)::l) b) :
    Local r.p (r.height N) μ b := by
  cases b <;> simp only [Strong] at h
  · exact h
  · exact h.1

theorem down {N : ℕ} {μ : Mean Ω} {r : Rule} {t : Row} {l : Chain}
    {R : List (Box Ω)} (h : ∀ b ∈ R, Strong μ N ((r,t)::l) b)
    (hc : Covers R (l.length + 1)) (w : Ω) (hw : localHit R w = false) :
    (∀ b ∈ forward w R, Strong μ N l b) ∧ Covers (forward w R) l.length := by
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

theorem forces (N : ℕ) (μ : Mean Ω) (l : Chain) (hl : valid l=true) (R : List (Box Ω))
    (h : ∀ b ∈ R, Strong μ N l b) (hc : Covers R l.length) :
    1 ≤ bound N l (content R) := by
  induction l generalizing R with
  | nil =>
    obtain ⟨a,ha,_⟩ := hc [] rfl
    exact (h a ha).elim
  | cons a l ih =>
    obtain ⟨r,t⟩ := a
    rw [valid,Bool.and_eq_true,decide_eq_true_eq] at hl
    have hr := hl.1.1
    rw [bound,transform]
    refine pullback hr.hp hr.cap0 (bounds N l hl.2).good R
      (fun b hb => local_of (h b hb)) ?_
    intro w hw
    have ht := down h hc w hw
    exact ih hl.2 _ ht.1 ht.2

theorem content_support (l : List (Box Ω)) (i : Word)
    (h : ∀ b ∈ l, b.key ≠ i) : content l i=0 := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [List.forall_mem_cons] at h
    rw [content,vectorAdd,ih h.2,unity,ite_eq_right (Ne.symm h.1),Nat.add_zero]

def ProductCover (s : Chain) (m : Marks) (l : List (Tagged Ω)) : Prop :=
  ∀ r c : ℕ, r<9 → c<5 → ∀ w : List Ω, w.length = s.length →
    (∃ j, 1 ≤ j ∧ j ≤ 5 ∧ activeAt j (pos m j) r c) ∨
    (∃ q ∈ l, activeAt q.1 (m (idx q)) r c ∧ q.2.contains w)

theorem no_product (N : ℕ) (μ : Mean Ω) (s : Chain) (hs : CoversAll s)
    (m : Marks) (l : List (Tagged Ω)) (tags : ∀ q ∈ l, q.1 ≤ 5)
    (unique : (l.map idx).Nodup)
    (ok : ∀ q ∈ l, Strong μ N s q.2)
    (cover : ProductCover s m l) : False := by
  obtain ⟨a⟩ := choose_layout (pos m)
  let I := (l.map (fun q => q.2.key)).eraseDups
  apply refuses_grid N s hs _ _ a.listed _ (on_grid m a l tags unique)
    I List.nodup_eraseDups
  · intro p _ i hi
    apply content_support
    intro b hb he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    apply hi
    exact List.mem_eraseDups.mpr (List.mem_map.mpr
      ⟨q, ((live_iff _ _ _ _ _).mp hq).1,he⟩)
  · intro p hp
    apply forces N μ _ hs.1
    · intro b hb
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
      exact ok q ((live_iff _ _ _ _ _).mp hq).1
    · intro w hw
      obtain ⟨hr,hc⟩ := a.axis p hp
      rcases cover _ _ hr hc w hw with ⟨j,hj,h5,h⟩ | ⟨q,hq,hsel,hx⟩
      · exact False.elim (a.good p hp j hj h5 h)
      · exact ⟨q.2,List.mem_map.mpr ⟨q,(live_iff _ _ _ _ _).mpr ⟨hq,hsel⟩,rfl⟩,hx⟩

end Odd45.Joint
