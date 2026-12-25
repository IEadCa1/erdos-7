module

public import Odd45.Unlimited.Wheel

@[expose] public section

set_option autoImplicit false
namespace Odd45.Unlimited
open Odd45.Small Odd45.Joint Finset

def highList (l : List ℕ) := l.map (fun p => (⟨p,6/5⟩:Gate))

theorem high_valid {l : List ℕ} (h : ∀ p ∈ l, p.Prime ∧ stop < p) :
    Valid (highList l) := by
  intro g hg
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
  have ht : 1 < p := (h p hp).1.one_lt
  have hc : (2:ℚ)≤p := by exact_mod_cast (show 2 ≤ p by omega)
  exact ⟨ht,by norm_num,by dsimp;linarith⟩

/- Previously consumed smaller primes are remembered solely to bound the
   current position. All states contain just finitely many actual primes. -/
theorem consume (N : ℕ) (l : List ℕ) (ordered : l.Pairwise (· ≤ ·)) (nd : l.Nodup)
    (hs : ∀ p ∈ l, p.Prime ∧ stop < p)
    (used : Finset ℕ) (hu : ∀ x ∈ used, x.Prime ∧ stop < x ∧ ∀ p ∈ l, x < p) :
    Pure (6/(lower used.card)^2) (charge N (highList l)) := by
  induction l generalizing used with
  | nil =>
    intro x
    change 0 ≤ _
    positivity
  | cons p l ih =>
    rw [List.pairwise_cons] at ordered
    rw [List.nodup_cons] at nd
    rw [List.forall_mem_cons] at hs
    have hp : p ∉ used := fun hx => lt_irrefl p ((hu p hx).2.2 _ List.mem_cons_self)
    have hx : ∀ q ∈ l, p<q := by
      intro q hq
      exact lt_of_le_of_ne (ordered.1 q hq) (fun he => nd.1 (he ▸ hq))
    have hu' : ∀ x ∈ insert p used, x.Prime ∧ stop < x ∧ ∀ q ∈ l, x<q := by
      intro x hit
      rcases mem_insert.mp hit with h|h
      · subst x; exact ⟨hs.1.1,hs.1.2,hx⟩
      · obtain ⟨ha,hb,hc⟩ := hu x h
        exact ⟨ha,hb,fun q hq => hc q (List.mem_cons_of_mem _ hq)⟩
    have hj := ih ordered.2 nd.2 hs.2 _ hu'
    rw [card_insert_of_notMem hp] at hj
    apply gain_far N p (charge_good N (high_valid hs.2)) used.card hs.1.2 _ hj
    apply ranks used p hs.1.2
    intro x hm
    obtain ⟨ha,hb,hc⟩ := hu x hm
    exact ⟨ha,hb,hc _ List.mem_cons_self⟩

theorem beyond (N : ℕ) : Realizes N stop (Pure (6/321090^2)) := by
  let s := N.primeFactors.filter (fun p => stop < p)
  let l := s.sort (· ≤ ·)
  have hm (p) : p ∈ l ↔ p ∈ N.primeFactors ∧ stop < p := by
    rw [show l = s.sort (· ≤ ·) by rfl,mem_sort];exact mem_filter
  have hv : ∀ p ∈ l, p.Prime ∧ stop < p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors ((hm p).mp hp).1,((hm p).mp hp).2⟩
  have hd : l.Nodup := s.sort_nodup _
  have he : (highList l).map Gate.p = l := by simp [highList,Function.comp_def]
  refine ⟨highList l,⟨high_valid hv,he.symm ▸ hd,?_,?_⟩,?_⟩
  · rw [he];exact fun p hp => (hv p hp).2
  · rw [he];exact fun p hp ht => (hm p).mpr ⟨hp,ht⟩
  · simpa [lower] using consume N l (s.pairwise_sort _) hd hv ∅ (by simp)

end Odd45.Unlimited
