module

public import Odd45.Simple.Boxes

@[expose] public section
set_option autoImplicit false
namespace Odd45.Small

variable {Ω : Type} {μ : Mean Ω} {s : Step} {d : Deep} {X : Counts}
  {Y : Ω → Counts} {B : Ω → Bool} {l : List Atom} {i : Word}
  {M : Space Ω} {τ : Schedule}

def bit (B : Ω → Bool) (w : Ω) : Nat := if B w then 1 else 0

theorem bit_bad (B : Ω → Bool) : (fun w => (bit B w:Rat)) = bad B := by
  funext w
  cases h : B w <;> simp [bad,bit,h]

theorem column_event (e : Nat) (h : Allowed μ s d e B)
    (hy : ∀ w, Y w i = bit B w) : Column μ s d.atoms (unity (e::i)) Y i := by
  have ht := tails_nonneg d.atoms (unity (e::i)) i
  have hz : (s.c:Rat)*μ.E (fun _ => ((0:Nat):Rat)) ≤ 0 := by
    rw [μ.const];grind
  have hbit : ∀ w, bit B w ≤ 1 := by intro w;unfold bit;split <;> omega
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨hp,h⟩
  · apply column_empty
    intro w
    rw [hy]
    simp [bit,h,unity]
  · refine ⟨bit B,fun _ => 0,fun _ => 0,?_,?_,?_,?_,?_,?_⟩
    · intro w;rw [hy];simp [unity]
    · intro w;simpa [unity] using hbit w
    · simp
    · rw [bit_bad];simp [unity] <;> grind
    · simp [unity] at *;grind
    · exact Rat.le_trans hz ht
  · refine ⟨fun _ => 0,bit B,fun _ => 0,?_,?_,?_,?_,?_,?_⟩
    · intro w;rw [hy];simp [unity]
    · simp
    · intro w;simpa [unity] using hbit w
    · simp [unity] at *;grind
    · rw [bit_bad];simp [unity] <;> grind
    · exact Rat.le_trans hz ht
  · have he0 : 0 ≠ e := by omega
    have he1 : 1 ≠ e := by omega
    have he2 : 2 ≠ e := by omega
    refine ⟨fun _ => 0,fun _ => 0,bit B,?_,?_,?_,?_,?_,?_⟩
    · intro w;rw [hy];simp [unity,he0]
    · simp
    · simp
    · simpa [unity,he1] using hz
    · simpa [unity,he2] using hz
    · rw [bit_bad,tails_unity];exact h

theorem one_box (ss : List Step) (t : Box Ω) (hv : Valid M τ (s::ss) t) :
    Pure (M s) s (τ s).atoms (unity t.key) t.done ∧
    ∀ j, Column (M s) s (τ s).atoms (unity t.key) (fun w => content (t.send w)) j := by
  cases t with
  | last e p =>
    rw [Valid] at hv
    refine ⟨pure_unit e p hv.1 hv.2,?_⟩
    intro j
    apply column_empty
    intro w
    have h := hv.1
    simp [Box.key,Box.send,content,unity,Ne.symm h]
  | more e p t =>
    rw [Valid] at hv
    refine ⟨pure_empty _ _ _ _,?_⟩
    intro j
    by_cases he : j=t.key
    · subst j
      apply column_event e hv.1
      intro w
      by_cases hx : p w = true
      · simp [Box.send,hx,content_single,unity,bit]
      · simp [Box.send,hx,content,bit]
    · apply column_empty
      intro w
      by_cases hx : p w = true
      · simp [Box.key,Box.send,hx,content_single,unity,he]
      · simp [Box.key,Box.send,hx,content,unity,he]

theorem project (ss : List Step) (R : List (Box Ω)) (hv : ∀ t ∈ R, Valid M τ (s::ss) t) :
    Pure (M s) s (τ s).atoms (content R) (localHit R) ∧
    ∀ i, Column (M s) s (τ s).atoms (content R) (fun w => content (forward w R)) i := by
  induction R with
  | nil => exact ⟨pure_empty _ _ _ _, fun i => column_empty _ _ _ _ _ i (by intro; rfl)⟩
  | cons a R ih =>
    rw [List.forall_mem_cons] at hv
    obtain ⟨h1,h2⟩ := one_box ss a hv.1
    obtain ⟨ht,hu⟩ := ih hv.2
    refine ⟨pure_add h1 ht,?_⟩
    intro j
    simp only [forward,content_append]
    exact column_add (h2 j) (hu j)

theorem fibre {ss : List Step} (R : List (Box Ω)) (hv : ∀ t ∈ R, Valid M τ (s::ss) t)
    (hc : Covers R (s::ss).length) (w : Ω) (h : localHit R w = false) :
    (∀ t ∈ forward w R, Valid M τ ss t) ∧ Covers (forward w R) ss.length := by
  have xs : ∀ t ∈ R, t.done w = false ∧
      ∀ u ∈ t.send w, u ∈ forward w R := by
    clear hc hv
    induction R with
    | nil => simp
    | cons a l ih =>
      rw [localHit,Bool.or_eq_false_iff] at h
      rw [List.forall_mem_cons,forward]
      exact ⟨⟨h.1,fun u hu => List.mem_append_left _ hu⟩,
        fun t ht => ⟨(ih h.2 t ht).1,
          fun u hu => List.mem_append_right _ ((ih h.2 t ht).2 u hu)⟩⟩
  constructor
  · clear h xs hc
    induction R with
    | nil => simp [forward]
    | cons a l ih =>
      rw [List.forall_mem_cons] at hv
      intro t ht
      rw [forward,List.mem_append] at ht
      rcases ht with he|he
      · obtain ⟨ha,_⟩ := hv
        cases a with
        | last => simp [Box.send] at he
        | more e p a =>
          simp only [Box.send] at he
          split at he
          · simp at he;subst t;rw [Valid] at ha;exact ha.2
          · simp at he
      · exact ih hv.2 t he
  · intro ws hlen
    obtain ⟨a,ha,ht⟩ := hc (w::ws) (by simp [hlen])
    obtain ⟨h1,h2⟩ := xs a ha
    cases a with
    | last e p => simp [Box.done] at h1;simp [Box.contains,h1] at ht
    | more e p a =>
      rw [Box.contains] at ht
      exact ⟨a,h2 a (by simp [Box.send,ht.1]),ht.2⟩

theorem to_tree (ss : List Step) (R : List (Box Ω))
    (hv : ∀ t ∈ R, Valid M τ ss t) (hc : Covers R ss.length) :
    Tree τ ss (content R) := by
  induction ss generalizing R with
  | nil =>
    obtain ⟨a,ha,_⟩ := hc [] rfl
    exact (hv a ha).elim
  | cons s ss ih =>
    obtain ⟨hp,hq⟩ := project ss R hv
    rw [Tree]
    refine ⟨Ω,M s,localHit R,fun w => content (forward w R),hp,hq,?_⟩
    intro w hw
    obtain ⟨h1,h2⟩ := fibre R hv hc w hw
    exact ih _ h1 h2

/-- At each mod-45 survivor we can even allow distinct choices of the
    suffix boxes, subject to the common prefix masks. -/
theorem no_boxes_39 (M : Space Ω) (τ : Schedule) (g law : Grid)
    (hg : (g,law) ∈ pictures) (R : Nat → List (Box Ω))
    (hshape : Controlled g (fun i => content (R i)))
    (hv : ∀ p ∈ g, ∀ t ∈ R p.1, Valid M τ tail39 t)
    (hc : ∀ p ∈ g, Covers (R p.1) tail39.length) : False :=
  no_tree_39 τ g law hg _ hshape (fun p hp => to_tree _ _ (hv p hp) (hc p hp))

end Odd45.Small
