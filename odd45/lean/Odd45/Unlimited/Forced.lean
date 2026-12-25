module

public import Odd45.Unlimited.StrictCore
public import Odd45.Unlimited.GridProof
public import Odd45.Unlimited.Segment0

@[expose] public section

set_option autoImplicit false
namespace Odd45.Unlimited
open Odd45.Small Odd45.Joint

theorem middle_result (N : ℕ) : Cubic N 6400 8091052251223 := by
  apply Segment0 N
  refine weaken (b:=stop) (beyond N) ?_
  intro F h
  exact pure_mono h (by norm_num [scale,unit])

theorem tables (N : ℕ) : FitsData N 5 finalTable := by
  apply allRows N
  exact seed_ok (by decide +kernel) (middle_result N)

theorem comparison : score finalTable = 31622941381438753257857 := by decide +kernel

/-- With no bound on the number or size of the prime factors, even an
assignment to every divisor other than 1 and 3 fails to cover. -/
theorem period_needs_three {N : ℕ} (h : Profile N) (a : ℕ → ℕ) :
    ¬ CoversExcept3 N a :=
  refusal (tables N) (by rw [comparison]; decide +kernel) h a

end Odd45.Unlimited

namespace Odd45
open Finset Small Unlimited

/-- A distinct odd covering system under the two exponent caps must
contain the modulus 3 itself. No condition is placed on the support. -/
theorem three_mem (D : Finset ℕ) (a : ℕ → ℤ)
    (hD : ∀ d ∈ D, 1 < d ∧ Odd d)
    (cover : ∀ x : ℤ, ∃ d ∈ D, x ≡ a d [ZMOD (d:ℤ)])
    (h3 : (D.lcm id).factorization 3 ≤ 2)
    (h5 : (D.lcm id).factorization 5 ≤ 1) : 3 ∈ D := by
  let Q := D.lcm id
  have hn : Q ≠ 0 := Finset.lcm_ne_zero_iff.mpr (by
    intro d hd
    have hm := (hD d hd).1
    exact show d ≠ 0 by omega)
  have h2 : ¬ 2 ∣ Q := by
    intro h
    have hprod : 2 ∣ D.prod id := h.trans (Finset.lcm_dvd_prod D id)
    exact Nat.not_even_iff_odd.mpr (odd_product D hD) (even_iff_two_dvd.mpr hprod)
  have h3pow := fun k => Nat.prime_three.pow_dvd_iff_le_factorization (k:=k) hn
  have h5pow := fun k => Nat.prime_five.pow_dvd_iff_le_factorization (k:=k) hn
  change Q.factorization 3 ≤ 2 at h3
  change Q.factorization 5 ≤ 1 at h5
  have prof : Profile Q := by
    refine ⟨h2,?_,?_⟩
    · intro h
      have := (h3pow 3).mp h
      omega
    · intro h
      have := (h5pow 2).mp h
      omega
  by_contra no
  let residues := fun d : ℕ => (a d % (d:ℤ)).toNat
  apply period_needs_three prof residues
  intro x
  obtain ⟨d,hd,hx⟩ := cover (x:ℤ)
  have hb := (hD d hd).1
  have hp : (d:ℤ) ≠ 0 := by omega
  refine ⟨d,hb,fun eq => no (eq ▸ hd),Finset.dvd_lcm (f:=id) hd,?_⟩
  apply Int.natCast_modEq_iff.mp
  change (x:ℤ) % (d:ℤ) = (↑(a d % (d:ℤ)).toNat:ℤ) % (d:ℤ)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp),Int.emod_emod]
  exact hx

#check three_mem
#print axioms three_mem
end Odd45
