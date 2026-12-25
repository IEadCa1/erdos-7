module

public import Odd45.Arithmetic.OddPeriod
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Int.ModEq

@[expose] public section
set_option autoImplicit false

namespace Odd45
open Finset Small

theorem odd_product (D : Finset ℕ) (h : ∀ d ∈ D, 1 < d ∧ Odd d) :
    Odd (D.prod id) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert d D hd ih =>
    have ho := (h d (by simp)).2
    have hi := ih (fun b hb => h b (by simp [hb]))
    rw [Finset.prod_insert hd]
    exact ho.mul hi

/-- The ordinary integer covering problem with distinct moduli. A finite
set indexes the moduli; thus there is only one chosen class per modulus. -/
theorem omega_ge_40 (D : Finset ℕ) (a : ℕ → ℤ)
    (hD : ∀ d ∈ D, 1 < d ∧ Odd d)
    (cover : ∀ x : ℤ, ∃ d ∈ D, x ≡ a d [ZMOD (d:ℤ)])
    (h3 : (D.lcm id).factorization 3 = 2)
    (h5 : (D.lcm id).factorization 5 = 1) :
    40 ≤ (D.lcm id).primeFactors.card := by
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
  apply omega40 prof h9 hv residues
  intro x
  obtain ⟨d,hd,hx⟩ := cover (x:ℤ)
  have hb := (hD d hd).1
  have hp : (d:ℤ) ≠ 0 := by omega
  refine ⟨d,hb,Finset.dvd_lcm (f:=id) hd,?_⟩
  apply Int.natCast_modEq_iff.mp
  change (x:ℤ) % (d:ℤ) = (↑(a d % (d:ℤ)).toNat:ℤ) % (d:ℤ)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp),Int.emod_emod]
  exact hx

end Odd45
