module

public import Odd45.Unlimited.Middle

@[expose] public section

set_option autoImplicit false
namespace Odd45.Wide
open Odd45.Small Odd45.Joint Odd45.Unlimited Finset

/- The same telescoping argument, starting farther out. -/
def cutoff : ℕ := 1732500
def rankLimit (j : ℕ) : ℚ := 1730190 + 24*(j:ℚ)/5

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
theorem ranks_aux (wheel : List ℕ) (wsize : wheel.length = 480)
    (hwheel : ∀ x : ℕ, x.Prime → cutoff < x → x % 2310 ∈ wheel)
    (s : Finset ℕ) (p : ℕ) (hp : cutoff < p)
    (h : ∀ x ∈ s, x.Prime ∧ cutoff < x ∧ x < p) :
    rankLimit s.card ≤ (p:ℚ)-1 := by
  let blocks := (p-1)/2310+1-750
  have hle : s.card ≤ ((range blocks) ×ˢ wheel.toFinset).card := by
    apply card_le_card_of_injOn (fun x : ℕ => (x/2310-750,x%2310))
    · intro x hx
      have hx' := (h x hx).1
      have hb := (h x hx).2.1
      have hu := (h x hx).2.2
      refine mem_product.mpr ⟨mem_range.mpr ?_,List.mem_toFinset.mpr (hwheel x hx' hb)⟩
      change x/2310-750 < blocks
      unfold blocks
      unfold cutoff at hb
      omega
    · intro x hx y hy he
      have h1 := (h x hx).2.1
      have h2 := (h y hy).2.1
      unfold cutoff at h1 h2
      simp only [Prod.mk.injEq] at he
      omega
  rw [card_product,card_range] at hle
  have h1 := hle.trans (Nat.mul_le_mul_left blocks (List.toFinset_card_le _))
  rw [wsize] at h1
  unfold blocks at h1
  unfold cutoff at hp
  have h2 : (1730190:ℕ)*5 + 24*s.card + 5 ≤ 5*p := by omega
  have h3 := Rat.natCast_le_natCast.mpr h2
  push_cast at h3
  unfold rankLimit
  linarith

theorem ranks (s : Finset ℕ) (p : ℕ) (hp : cutoff < p)
    (h : ∀ x ∈ s, x.Prime ∧ cutoff < x ∧ x < p) :
    rankLimit s.card ≤ (p:ℚ)-1 :=
    ranks_aux wheel size_wheel (fun x hx hs => in_wheel x hx ((show stop < 1732500 by decide).trans hs)) s p hp h

theorem rankLimit_ge (j : ℕ) : 1000 ≤ rankLimit j := by
  unfold rankLimit
  linarith [Nat.cast_nonneg (α:=ℚ) j]

theorem gain_far (N : ℕ) (p : ℕ) {F : Counts → ℚ} (hf : Good F) (j : ℕ)
    (hp : cutoff < p) (ht : rankLimit j ≤ (p:ℚ)-1)
    (h : Pure (6/(rankLimit (j+1))^2) F) :
    Pure (6/(rankLimit j)^2) (operator p (6/5) (height N p) F) := by
  have h0 := rankLimit_ge j
  have hp' : 1<(p:ℚ) := by linarith
  have h1 : height N p = N+8+1 := by
    unfold cutoff at hp
    simp [height,show p≠3 by omega,show p≠5 by omega]
  rw [h1]
  apply pure_mono (transform_pure hp' (by norm_num : (0:ℚ)≤6/5)
    (by linarith) (by positivity) hf h (N+8) pure_six_fifths)
  rw [show rankLimit (j+1) = rankLimit j+24/5 by unfold rankLimit;push_cast;ring]
  exact amortize h0 ht

/- Previously consumed smaller primes are remembered solely to bound the
   current position. All states contain just finitely many actual primes. -/
theorem consume (N : ℕ) (l : List ℕ) (ordered : l.Pairwise (· ≤ ·)) (nd : l.Nodup)
    (hs : ∀ p ∈ l, p.Prime ∧ cutoff < p)
    (used : Finset ℕ) (hu : ∀ x ∈ used, x.Prime ∧ cutoff < x ∧ ∀ p ∈ l, x < p) :
    Pure (6/(rankLimit used.card)^2) (charge N (highList l)) := by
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
    have hu' : ∀ x ∈ insert p used, x.Prime ∧ cutoff < x ∧ ∀ q ∈ l, x<q := by
      intro x hit
      rcases mem_insert.mp hit with h|h
      · subst x; exact ⟨hs.1.1,hs.1.2,hx⟩
      · obtain ⟨ha,hb,hc⟩ := hu x h
        exact ⟨ha,hb,fun q hq => hc q (List.mem_cons_of_mem _ hq)⟩
    have hj := ih ordered.2 nd.2 hs.2 _ hu'
    rw [card_insert_of_notMem hp] at hj
    apply gain_far N p (charge_good N (high_valid (fun q hq => ⟨(hs.2 q hq).1,(show stop < cutoff by decide).trans (hs.2 q hq).2⟩))) used.card hs.1.2 _ hj
    apply ranks used p hs.1.2
    intro x hm
    obtain ⟨ha,hb,hc⟩ := hu x hm
    exact ⟨ha,hb,hc _ List.mem_cons_self⟩

theorem beyond (N : ℕ) : Realizes N cutoff (Pure (6/1730190^2)) := by
  let s := N.primeFactors.filter (fun p => cutoff < p)
  let l := s.sort (· ≤ ·)
  have hm (p) : p ∈ l ↔ p ∈ N.primeFactors ∧ cutoff < p := by
    rw [show l = s.sort (· ≤ ·) by rfl,mem_sort];exact mem_filter
  have hv : ∀ p ∈ l, p.Prime ∧ cutoff < p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors ((hm p).mp hp).1,((hm p).mp hp).2⟩
  have hd : l.Nodup := s.sort_nodup _
  have he : (highList l).map Gate.p = l := by simp [highList,Function.comp_def]
  refine ⟨highList l,⟨high_valid (fun p hp => ⟨(hv p hp).1,(show stop < cutoff by decide).trans (hv p hp).2⟩),he.symm ▸ hd,?_,?_⟩,?_⟩
  · rw [he];exact fun p hp => (hv p hp).2
  · rw [he];exact fun p hp ht => (hm p).mpr ⟨hp,ht⟩
  · simpa [rankLimit] using consume N l (s.pairwise_sort _) hd hv ∅ (by simp)

end Odd45.Wide
