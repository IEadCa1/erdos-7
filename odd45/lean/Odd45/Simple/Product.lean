module

public import Odd45.Simple.Projection
public import Odd45.Simple.Layout

@[expose] public section
set_option autoImplicit false

namespace Odd45.Small

variable {Ω : Type}

abbrev Tagged (Ω : Type) := Nat × Box Ω
abbrev Slot := Nat × Word
def idx (q : Tagged Ω) : Slot := (q.1,q.2.key)

def totalAt (v : List Slot) (k : Word) :=
  v.count (0,k) + v.count (1,k) + v.count (2,k) +
  v.count (3,k) + v.count (4,k) + v.count (5,k)

theorem add_indicator (j : Nat) (w k : Word) (v : List Slot) (h : j ≤ 5) :
    totalAt ((j,w)::v) k = totalAt v k + if k=w then 1 else 0 := by
  have hv : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [totalAt,List.count_cons,beq_iff_eq,Prod.mk.injEq] <;> grind

theorem by_tags (l : List (Tagged Ω)) (k : Word) (h : ∀ q ∈ l, q.1 ≤ 5) :
    content (l.map Prod.snd) k = totalAt (l.map idx) k := by
  induction l with
  | nil => simp [content,totalAt]
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons,List.map_cons,content,vectorAdd,unity,ih h.2,idx,add_indicator _ _ _ _ h.1]
    omega

theorem count_once (l : List Slot) (hl : l.Nodup) (k : Slot) : l.count k ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.count_cons]
    by_cases h : a=k
    · subst a;rw [List.count_eq_zero.mpr hl.1];simp
    · simpa [h] using ih hl.2

theorem count_part (l : List Slot) (hl : l.Nodup) (k : Slot)
    (P : Prop) [Decidable P] (hp : k ∈ l → P) : l.count k ≤ if P then 1 else 0 := by
  split
  · exact count_once l hl k
  · rename_i h
    rw [List.count_eq_zero.mpr (fun he => h (hp he))];exact Nat.le_refl _

abbrev Marks := Slot → Nat

noncomputable def live (m : Marks) (r c : Nat) (l : List (Tagged Ω)) : List (Tagged Ω) := by
  classical
  exact l.filter fun t => decide (activeAt t.1 (m (idx t)) r c)

theorem live_iff (m : Marks) (r c : Nat) (l : List (Tagged Ω)) (t : Tagged Ω) :
    t ∈ live m r c l ↔ t ∈ l ∧ activeAt t.1 (m (idx t)) r c := by
  simp [live]

def pos (m : Marks) := fun j => m (j,[])
noncomputable def chosen (m : Marks) (a : Layout (pos m)) (i : Nat) (l : List (Tagged Ω)) :=
  live m (a.row i) (a.col i) l

theorem on_grid (m : Marks) (a : Layout (pos m)) (l : List (Tagged Ω))
    (legalTag : ∀ q ∈ l, q.1 ≤ 5) (unique : (l.map idx).Nodup) :
    Controlled a.g (fun i => content ((chosen m a i l).map Prod.snd)) := by
  intro k
  let b := a.br (m (1,k)%3)
  let i := a.lift (m (2,k)%9)
  let c := a.slot (m (3,k)%5)
  let u := 4*a.br (m (4,k)%3)+a.slot (m (4,k)%5)
  let t := 4*a.lift (m (5,k)%9)+a.slot (m (5,k)%5)
  have hu : u < 8 := by
    have := a.smallBr (m (4,k)%3)
    have := a.smallSlot (m (4,k)%5)
    unfold u
    omega
  refine ⟨b,i,c,u,t,a.smallBr _,a.smallLift _,a.smallSlot _,hu,?_⟩
  intro p hp
  obtain ⟨hb,hi,hc⟩ := a.invs p hp
  let V := (chosen m a p.1 l).map idx
  have hv : V.Nodup := unique.sublist (List.filter_sublist.map idx)
  have active (j : Nat) (h : (j,k) ∈ V) : activeAt j (m (j,k)) (a.row p.1) (a.col p.1) := by
    obtain ⟨x,hx,he⟩ := List.mem_map.mp h
    have eq : x.1=j := congrArg Prod.fst he
    have h0 := ((live_iff _ _ _ _ _).mp hx).2
    rwa [he,eq] at h0
  have htag : ∀ q ∈ chosen m a p.1 l, q.1 ≤ 5 :=
    fun q h => legalTag q ((live_iff _ _ _ _ _).mp h).1
  dsimp only;rw [by_tags _ k htag]
  have h0 := count_once V hv (0,k)
  have h1 := count_part V hv (1,k) (side p.1=b)
    (fun h => hb.symm.trans (congrArg a.br (active 1 h)))
  have h2 := count_part V hv (2,k) (p.1/4=i)
    (fun h => hi.symm.trans (congrArg a.lift (active 2 h)))
  have h3 := count_part V hv (3,k) (p.1%4=c)
    (fun h => hc.symm.trans (congrArg a.slot (active 3 h)))
  have h4 := count_part V hv (4,k) (4*side p.1+p.1%4=u) (by
    intro h
    have h0 := active 4 h
    rw [activeAt] at h0
    unfold u
    rw [← hb,← hc,h0.1,h0.2])
  have h5 := count_part V hv (5,k) (p.1=t) (by
    intro h
    have h0 := active 5 h
    rw [activeAt] at h0
    unfold t
    rw [← h0.1,← h0.2,hi,hc]
    omega)
  change totalAt V k ≤ mark (baseLoad b i c u) t p.1
  unfold totalAt mark baseLoad
  omega

def ProductCover (m : Marks) (l : List (Tagged Ω)) : Prop :=
  ∀ r c : Nat, r<9 → c<5 → ∀ w : List Ω, w.length = tail39.length →
    (∃ j, 1 ≤ j ∧ j ≤ 5 ∧ activeAt j (pos m j) r c) ∨
    (∃ q ∈ l, activeAt q.1 (m (idx q)) r c ∧ q.2.contains w)

/-- Five pure small-coordinate masks and an arbitrary family of
    distinct tagged boxes cannot cover the indicated product. -/
theorem no_product_39 (M : Space Ω) (τ : Schedule) (m : Marks) (l : List (Tagged Ω))
    (tags : ∀ q ∈ l, q.1 ≤ 5)
    (unique : (l.map idx).Nodup)
    (valid : ∀ q ∈ l, Valid M τ tail39 q.2)
    (cover : ProductCover m l) : False := by
  obtain ⟨a⟩ := choose_layout (pos m)
  apply no_boxes_39 M τ _ _ a.listed
    (fun i => (chosen m a i l).map Prod.snd) (on_grid m a l tags unique)
  · intro p hp t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact valid q ((live_iff _ _ _ _ _).mp hq).1
  · intro p hp w hw
    obtain ⟨r,c⟩ := a.axis p hp
    rcases cover _ _ r c w hw with ⟨j,hj,h5,h⟩ | ⟨q,hq,hsel,hx⟩
    · exact False.elim (a.good p hp j hj h5 h)
    · exact ⟨q.2,List.mem_map.mpr ⟨q,(live_iff _ _ _ _ _).mpr ⟨hq,hsel⟩,rfl⟩,hx⟩

end Odd45.Small
