module

public import Odd45.Wide.Divisibility
public import Odd45.Unlimited.Forced
public import Odd45.Joint.Final

@[expose] public section

set_option autoImplicit false

namespace Odd45
open Finset

/-- From the two upper caps alone. No divisibility theorem is assumed. -/
theorem capped_profile (D : Finset ℕ) (a : ℕ → ℤ)
    (hD : ∀ d ∈ D, 1 < d ∧ Odd d)
    (cover : ∀ x : ℤ, ∃ d ∈ D, x ≡ a d [ZMOD (d:ℤ)])
    (h3 : (D.lcm id).factorization 3 ≤ 2)
    (h5 : (D.lcm id).factorization 5 ≤ 1) :
    (D.lcm id).factorization 3 = 2 ∧
    (D.lcm id).factorization 5 = 1 ∧
    3 ∈ D ∧ 52 ≤ (D.lcm id).primeFactors.card ∧
    ((D.lcm id).factorization 7 = 2 → 62 ≤ (D.lcm id).primeFactors.card) := by
  have hn : D.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr (by
    intro d hd
    have hm := (hD d hd).1
    exact show d ≠ 0 by omega)
  have hm := fortyfive_dvd D a hD cover
  have he : (D.lcm id).factorization 3 = 2 := by
    exact le_antisymm h3 ((Nat.prime_three.pow_dvd_iff_le_factorization hn).mp
      ((by decide : 3^2 ∣ 45).trans hm))
  have hf : (D.lcm id).factorization 5 = 1 := by
    exact le_antisymm h5 ((Nat.prime_five.pow_dvd_iff_le_factorization hn).mp
      ((by decide : 5^1 ∣ 45).trans hm))
  exact ⟨he,hf,three_mem D a hD cover h3 h5,omega_ge_52 D a hD cover he hf,
    omega_ge_62 D a hD cover he hf⟩

#check capped_profile
#print axioms capped_profile
end Odd45
