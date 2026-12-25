module

public import Odd45.Wide.Prefix
public import Odd45.Wide.Numeric

@[expose] public section

set_option autoImplicit false
namespace Odd45.Gap
open Odd45.Small Odd45.Joint Odd45.Unlimited Odd45.Wide Finset

variable {T U : Wide.Data} {p b N : ℕ}

def onlyPossible (p b : ℕ) : Bool :=
  decide (p ≤ b) && (List.range' (p+1) (b-p)).all fun q => decide (¬Nat.Prime q)

theorem delete_missing (h : FitsData N b T) (hp : ¬p ∣ N)
    (he : onlyPossible p b=true) : FitsData N (p-1) T := by
  obtain ⟨l,hl,hc⟩ := h
  rw [onlyPossible,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨l,⟨hl.valid,hl.unique,?_,?_⟩,hc⟩
  · intro q hq
    have := hl.above q hq
    omega
  · intro q hq ht
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hq
    have hne : q ≠ p := fun eq => hp (eq ▸ h2)
    apply hl.uses q hq
    by_contra! hu
    have hm : q ∈ List.range' (p+1) (b-p) := by
      simp only [List.mem_range'_1]
      omega
    exact (of_decide_eq_true (List.all_eq_true.mp he.2 q hm)) h1

theorem permitted22 (N : ℕ) : FitsData N 22 grid22 := by
  apply until22 N
  exact Wide.seed_ok (by decide +kernel) (medium_bound N)

theorem must_include (h : Profile N) (a : ℕ → ℕ) (hc : CoversPeriod N a)
    (earlier : window 22 b grid22 T) (skip : onlyPossible p b=true)
    (later : window (p-1) 5 T U) (endTest : denies U=true) :
    p ∣ N := by
  by_contra hp
  have ht := earlier N (permitted22 N)
  exact gap_contradiction h a hc (later N (delete_missing ht hp skip)) endTest

end Odd45.Gap
