module

public import Odd45.Arithmetic.Math
public import Mathlib.Data.Fintype.EquivFin
public import Odd45.Simple.Product

@[expose] public section
set_option autoImplicit false

namespace Odd45.Small
open Finset

def target : Finset ℕ := (tail39.map Step.p).toFinset

theorem target_length : target.card = 37 := by
  have h : (tail39.map Step.p).Nodup := by decide +kernel
  rw [target,List.toFinset_card_of_nodup h]
  rfl

theorem target_distinct : (tail39.map Step.p).Nodup := by decide +kernel

theorem target_mem (s : Step) (h : s ∈ tail39) : s.p ∈ target :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,h,rfl⟩)

theorem target_facts (p : ℕ) (hp : p ∈ target) :
    Nat.Prime p ∧ 7 ≤ p ∧ p ≤ 173 := by
  have cert : (tail39.map Step.p).all
      (fun t => decide (Nat.Prime t ∧ 7 ≤ t ∧ t ≤ 173)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp cert p (List.mem_toFinset.mp hp))

set_option maxHeartbeats 1200000 in
theorem outside (p : ℕ) (prime : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5)
    (no : p ∉ target) : 173 < p := by
  have cert : (List.range 174).all (fun t =>
      decide (t.Prime → t ≠ 2 → t ≠ 3 → t ≠ 5 → t ∈ tail39.map Step.p)) = true := by
    decide +kernel
  by_contra h
  have hx : p ∈ List.range 174 := List.mem_range.mpr (by omega)
  exact no (List.mem_toFinset.mpr ((of_decide_eq_true (List.all_eq_true.mp cert _ hx)) prime h2 h3 h5))

def residual (N : ℕ) : Finset ℕ := N.primeFactors \ {3,5}

structure Assignment (N : ℕ) where
  q : ℕ → ℕ
  isprime : ∀ t ∈ target, Nat.Prime (q t)
  grows : ∀ t ∈ target, t ≤ q t
  injective : Set.InjOn q ↑target
  uses : ∀ x ∈ residual N, ∃ t ∈ target, q t = x

/-- Keep common primes. Assign each prime above 173 to a different
    empty position. No inequality about the nth prime is needed. -/
theorem allocate (N : ℕ) (h2 : ¬ 2 ∣ N) (hc : (residual N).card ≤ 37) :
    Nonempty (Assignment N) := by
  classical
  let S := residual N
  let L := S \ target
  let R := target \ S
  have le : L.card ≤ R.card := by
    change (S \ target).card ≤ (target \ S).card
    rw [card_sdiff,card_sdiff,inter_comm S target,target_length]
    exact Nat.sub_le_sub_right hc _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card L ≤ Fintype.card R by simpa using le)
  let used := fun t : ℕ => ∃ i : L, (e i).val=t
  let q := fun t : ℕ => if h : used t then (Classical.choose h).val else t
  have fat (i : L) : Nat.Prime i.val ∧ 173 < i.val := by
    obtain ⟨hi,hno⟩ := mem_sdiff.mp i.property
    obtain ⟨hin,hex⟩ := mem_sdiff.mp hi
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hin
    have ht : i.val ≠ 2 := by intro h;apply h2; rwa [← h]
    simp only [mem_insert,mem_singleton,not_or] at hex
    exact ⟨hp,outside _ hp ht hex.1 hex.2 hno⟩
  have at_e (i : L) : q (e i).val = i.val := by
    have h : used (e i).val := ⟨i,rfl⟩
    dsimp only [q];rw [dite_eq_left h]
    have he : (e (Classical.choose h)).val=(e i).val := Classical.choose_spec h
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  have hs (t : ℕ) (h : used t) : 173 < q t := by
    obtain ⟨i,rfl⟩ := h;rw [at_e];exact (fat i).2
  have hn (t : ℕ) (h : ¬ used t) : q t=t := by dsimp only [q];rw [dite_eq_right h]
  refine ⟨⟨q,?_,?_,?_,?_⟩⟩
  · intro t ht
    by_cases h : used t
    · obtain ⟨i,rfl⟩ := h;rw [at_e];exact (fat i).1
    · rw [hn _ h];exact (target_facts _ ht).1
  · intro t ht
    by_cases h : used t
    · exact le_trans (target_facts _ ht).2.2 (hs _ h).le
    · rw [hn _ h]
  · intro t ht u hu he
    have hlt := (target_facts t ht).2.2
    have hlu := (target_facts u hu).2.2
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
    by_cases b : p ∈ target
    · have h : ¬used p := by
        rintro ⟨i,rfl⟩
        exact (mem_sdiff.mp (e i).property).2 hp
      exact ⟨p,b,hn p h⟩
    · let i : L := ⟨p,mem_sdiff.mpr ⟨hp,b⟩⟩
      exact ⟨(e i).val,(mem_sdiff.mp (e i).property).1,at_e i⟩

end Odd45.Small
