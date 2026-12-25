module

public import Odd45.Joint.IntegerCover
public import Odd45.Joint.Cert51
public import Odd45.Joint.Cert61

@[expose] public section

set_option autoImplicit false
namespace Odd45.Joint
open Small Finset

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
theorem primes51 : SoundList cert51 239 false := checked_list (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
theorem primes61 : SoundList cert61 293 true := checked_list (by decide +kernel)

/-- The small-index case, without assuming that 3 and 5 divide the period. -/
theorem many_large_primes {N : ℕ} (h : Profile N)
    (a : ℕ → ℕ) (hc : CoversPeriod N a) :
    50 ≤ (residual N).card := by
  have hv := more_primes primes51 passes51 h (by simp [Fixed7]) a hc
  have he : cert51.length=49 := by decide +kernel
  omega

theorem integer_bound {l : Chain} {limit : ℕ} {low : Bool}
    (H : SoundList l limit low) (good : CoversAll l) (D : Finset ℕ) (a : ℕ → ℤ)
    (hD : ∀ d ∈ D, 1 < d ∧ Odd d)
    (cover : ∀ x : ℤ, ∃ d ∈ D, x ≡ a d [ZMOD (d:ℤ)])
    (h3 : (D.lcm id).factorization 3 = 2)
    (h5 : (D.lcm id).factorization 5 = 1)
    (h7 : Fixed7 (D.lcm id) low) :
    l.length+3 ≤ (D.lcm id).primeFactors.card := by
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
  change Q.factorization 3 = 2 at h3
  change Q.factorization 5 = 1 at h5
  have prof : Profile Q := by
    refine ⟨h2,?_,?_⟩
    · intro h
      have := (h3pow 3).mp h
      omega
    · intro h
      have := (h5pow 2).mp h
      omega
  have h9 : 9 ∣ Q := (h3pow 2).mpr h3.ge
  have hv : 5 ∣ Q := by simpa using (h5pow 1).mpr h5.ge
  let residues := fun d : ℕ => (a d % (d:ℤ)).toNat
  apply count_period H good prof h7 h9 hv residues
  intro x
  obtain ⟨d,hd,hx⟩ := cover (x:ℤ)
  have hb := (hD d hd).1
  have hp : (d:ℤ) ≠ 0 := by omega
  refine ⟨d,hb,Finset.dvd_lcm (f:=id) hd,?_⟩
  apply Int.natCast_modEq_iff.mp
  change (x:ℤ) % (d:ℤ) = (↑(a d % (d:ℤ)).toNat:ℤ) % (d:ℤ)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp),Int.emod_emod]
  exact hx

end Odd45.Joint

namespace Odd45
open Joint
/-- Odd distinct cover with the specified exact exponents at 3 and 5. -/
theorem omega_ge_52 (D : Finset ℕ) (a : ℕ → ℤ)
    (hD : ∀ d ∈ D, 1 < d ∧ Odd d)
    (cover : ∀ x : ℤ, ∃ d ∈ D, x ≡ a d [ZMOD (d:ℤ)])
    (h3 : (D.lcm id).factorization 3 = 2)
    (h5 : (D.lcm id).factorization 5 = 1) :
    52 ≤ (D.lcm id).primeFactors.card := by
  have h := integer_bound primes51 passes51 D a hD cover h3 h5 (by simp [Fixed7])
  rw [show cert51.length = 49 by decide +kernel] at h
  exact h

/-- The finite-height refinement at 7 does not assume that 11 divides Q. -/
theorem omega_ge_62 (D : Finset ℕ) (a : ℕ → ℤ)
    (hD : ∀ d ∈ D, 1 < d ∧ Odd d)
    (cover : ∀ x : ℤ, ∃ d ∈ D, x ≡ a d [ZMOD (d:ℤ)])
    (h3 : (D.lcm id).factorization 3 = 2)
    (h5 : (D.lcm id).factorization 5 = 1)
    (h7 : (D.lcm id).factorization 7 = 2) :
    62 ≤ (D.lcm id).primeFactors.card := by
  have hdiv : 7 ∣ D.lcm id := by
    by_contra he
    have := Nat.factorization_eq_zero_of_not_dvd he
    omega
  have h := integer_bound primes61 passes61 D a hD cover h3 h5
    (fun _ => ⟨hdiv,h7.le⟩)
  rw [show cert61.length = 59 by decide +kernel] at h
  exact h

end Odd45
