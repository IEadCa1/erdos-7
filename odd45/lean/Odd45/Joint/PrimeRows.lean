module

public import Odd45.Joint.Reject
public import Odd45.Arithmetic.OddCover

@[expose] public section
set_option autoImplicit false
namespace Odd45.Joint
open Odd45.Small Finset

def steps (l : Chain) : List Step := l.map fun a => a.1.s
def primes (l : Chain) := (steps l).map Step.p
def support (l : Chain) := (primes l).toFinset

def proper (l : Chain) (limit : ℕ) (low : Bool) :=
  decide (primes l).Nodup &&
  l.all (fun a => decide (a.1.p.Prime ∧ 7 ≤ a.1.p ∧ a.1.p ≤ limit ∧
                           (a.1.short=true → low=true ∧ a.1.p = 7))) &&
  (List.range (limit+1)).all (fun t =>
     decide (t.Prime → t ≠ 2 → t ≠ 3 → t ≠ 5 → t ∈ primes l))

structure SoundList (l : Chain) (limit : ℕ) (low : Bool) : Prop where
  unique : (primes l).Nodup
  facts : ∀ a ∈ l, a.1.p.Prime ∧ 7 ≤ a.1.p ∧ a.1.p ≤ limit ∧
                       (a.1.short=true → low=true ∧ a.1.p=7)
  all : ∀ t ≤ limit, t.Prime → t ≠ 2 → t ≠ 3 → t ≠ 5 → t ∈ primes l

variable {l : Chain} {N P d : ℕ} {low : Bool}

theorem checked_list (h : proper l P low=true) : SoundList l P low := by
  simp only [proper,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨a,b⟩,c⟩ := h
  exact ⟨a,b,fun t ht => c t (by omega)⟩

theorem target_mem {s : Step} (h : s ∈ steps l) : s.p ∈ support l :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,h,rfl⟩)

theorem target_facts (H : SoundList l P low) (p : ℕ) (hp : p ∈ support l) :
    Nat.Prime p ∧ 7 ≤ p ∧ p ≤ P := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  have h := H.facts a ha
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem target_size (H : SoundList l P low) : (support l).card=l.length := by
  rw [support,List.toFinset_card_of_nodup H.unique]
  simp [primes,steps]

theorem outside (H : SoundList l P low) (p : ℕ) (prime : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (no : p ∉ support l) : P < p := by
  by_contra h
  exact no (List.mem_toFinset.mpr (H.all p (by omega) prime h2 h3 h5))

structure Assignment (N : ℕ) (l : Chain) where
  q : ℕ → ℕ
  isprime : ∀ t ∈ support l, Nat.Prime (q t)
  grows : ∀ t ∈ support l, t ≤ q t
  injective : Set.InjOn q ↑(support l)
  uses : ∀ x ∈ residual N, ∃ t ∈ support l, q t = x
  keeps : ∀ x ∈ residual N, x ∈ support l → q x=x

theorem allocate (H : SoundList l P low) (N : ℕ) (h2 : ¬ 2 ∣ N) (hc : (residual N).card ≤ l.length) :
    Nonempty (Assignment N l) := by
  classical
  let S := residual N
  let L := S \ (support l)
  let R := (support l) \ S
  have le : L.card ≤ R.card := by
    change (S \ (support l)).card ≤ ((support l) \ S).card
    rw [card_sdiff,card_sdiff,inter_comm S (support l),(target_size H)]
    exact Nat.sub_le_sub_right hc _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card L ≤ Fintype.card R by simpa using le)
  let used := fun t : ℕ => ∃ i : L, (e i).val=t
  let q := fun t : ℕ => if h : used t then (Classical.choose h).val else t
  have fat (i : L) : Nat.Prime i.val ∧ P < i.val := by
    obtain ⟨hi,hno⟩ := mem_sdiff.mp i.property
    obtain ⟨hin,hex⟩ := mem_sdiff.mp hi
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hin
    have ht : i.val ≠ 2 := by intro h;apply h2; rwa [← h]
    simp only [mem_insert,mem_singleton,not_or] at hex
    exact ⟨hp,outside H _ hp ht hex.1 hex.2 hno⟩
  have at_e (i : L) : q (e i).val = i.val := by
    have h : used (e i).val := ⟨i,rfl⟩
    dsimp only [q];rw [dite_eq_left h]
    have he : (e (Classical.choose h)).val=(e i).val := Classical.choose_spec h
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  have hs (t : ℕ) (h : used t) : P < q t := by
    obtain ⟨i,rfl⟩ := h;rw [at_e];exact (fat i).2
  have hn (t : ℕ) (h : ¬ used t) : q t=t := by dsimp only [q];rw [dite_eq_right h]
  refine ⟨⟨q,?_,?_,?_,?_,?_⟩⟩
  · intro t ht
    by_cases h : used t
    · obtain ⟨i,rfl⟩ := h;rw [at_e];exact (fat i).1
    · rw [hn _ h];exact (target_facts H _ ht).1
  · intro t ht
    by_cases h : used t
    · exact le_trans (target_facts H _ ht).2.2 (hs _ h).le
    · rw [hn _ h]
  · intro t ht u hu he
    have hlt := (target_facts H t ht).2.2
    have hlu := (target_facts H u hu).2.2
    by_cases a : used t
    · by_cases b : used u
      · obtain ⟨i,rfl⟩ := a
        obtain ⟨j,rfl⟩ := b
        rw [at_e,at_e] at he
        rw [show i=j from Subtype.ext he]
      · rw [hn _ b] at he
        have := hs _ a
        omega
    · rw [hn _ a] at he
      by_cases b : used u
      · have := hs _ b;omega
      · rw [hn _ b] at he;exact he
  · intro p hp
    by_cases b : p ∈ (support l)
    · have h : ¬used p := by
        rintro ⟨i,rfl⟩
        exact (mem_sdiff.mp (e i).property).2 hp
      exact ⟨p,b,hn p h⟩
    · let i : L := ⟨p,mem_sdiff.mpr ⟨hp,b⟩⟩
      exact ⟨(e i).val,(mem_sdiff.mp (e i).property).1,at_e i⟩

  · intro x hx h
    apply hn
    rintro ⟨i,rfl⟩
    exact (mem_sdiff.mp (e i).property).2 hx

end Odd45.Joint
