module

public import Odd45.Wide.PrimeSet
public import Odd45.Wide.Divisibility

@[expose] public section

set_option autoImplicit false

namespace Odd45
open Small Finset

theorem capped_period {N : ℕ} (h : Profile N) (a : ℕ → ℕ)
    (hc : CoversPeriod N a) : 14549535 ∣ N := by
  have h45 := Wide.fortyfive_period h.odd a hc
  have h7 := Wide.required7 h a hc
  have h11 := Wide.required11 h a hc
  have h13 := Wide.required13 h a hc
  have h17 := Wide.required17 h a hc
  have h19 := Wide.required19 h a hc
  have a1 : 315 ∣ N := (by decide : Nat.Coprime 45 7).mul_dvd_of_dvd_of_dvd h45 h7
  have a2 : 3465 ∣ N := (by decide : Nat.Coprime 315 11).mul_dvd_of_dvd_of_dvd a1 h11
  have a3 : 45045 ∣ N := (by decide : Nat.Coprime 3465 13).mul_dvd_of_dvd_of_dvd a2 h13
  have a4 : 765765 ∣ N := (by decide : Nat.Coprime 45045 17).mul_dvd_of_dvd_of_dvd a3 h17
  exact (by decide : Nat.Coprime 765765 19).mul_dvd_of_dvd_of_dvd a4 h19

/-- 9 × 5 × 7 × 11 × 13 × 17 × 19 divides the LCM under the two exponent caps. -/
theorem primes_through_19 (D : Finset ℕ) (a : ℕ → ℤ)
    (hD : ∀ d ∈ D, 1 < d ∧ Odd d)
    (cover : ∀ x : ℤ, ∃ d ∈ D, x ≡ a d [ZMOD (d:ℤ)])
    (h3 : (D.lcm id).factorization 3 ≤ 2)
    (h5 : (D.lcm id).factorization 5 ≤ 1) :
    (9*5*7*11*13*17*19:ℕ) ∣ D.lcm id := by
  let Q := D.lcm id
  have hn : Q ≠ 0 := Finset.lcm_ne_zero_iff.mpr (by
    intro d hd
    have hm := (hD d hd).1
    exact show d ≠ 0 by omega)
  have h2 : ¬ 2 ∣ Q := by
    intro h
    have hprod : 2 ∣ D.prod id := h.trans (Finset.lcm_dvd_prod D id)
    exact Nat.not_even_iff_odd.mpr (odd_product D hD) (even_iff_two_dvd.mpr hprod)
  change Q.factorization 3 ≤ 2 at h3
  change Q.factorization 5 ≤ 1 at h5
  have h : Profile Q := by
    refine ⟨h2,?_,?_⟩
    · intro hv
      have := (Nat.prime_three.pow_dvd_iff_le_factorization (k:=3) hn).mp hv
      omega
    · intro hv
      have := (Nat.prime_five.pow_dvd_iff_le_factorization (k:=2) hn).mp hv
      omega
  let residues := fun d : ℕ => (a d % (d:ℤ)).toNat
  apply capped_period h residues
  intro x
  obtain ⟨d,hd,hx⟩ := cover (x:ℤ)
  have hb := (hD d hd).1
  have hp : (d:ℤ) ≠ 0 := by omega
  refine ⟨d,hb,Finset.dvd_lcm (f:=id) hd,?_⟩
  apply Int.natCast_modEq_iff.mp
  change (x:ℤ) % (d:ℤ) = (↑(a d % (d:ℤ)).toNat:ℤ) % (d:ℤ)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp),Int.emod_emod]
  exact hx

#check primes_through_19
#print axioms primes_through_19
end Odd45
