module

public import Odd45.Wide.Numeric
public import Odd45.Wide.Every

@[expose] public section

set_option autoImplicit false
namespace Odd45.Wide
open Odd45.Small Odd45.Joint Odd45.Unlimited Finset

variable {N : ℕ}

theorem exponent (ho : ¬ 2 ∣ N) (d : ℕ) (hd : d ∣ N) (p : ℕ) :
    d.factorization p ≤ N+9 := by
  have h0 := Nat.pos_of_ne_zero (nz ho)
  have h1 := (Nat.pos_of_dvd_of_pos hd h0).ne'
  have := lt_of_lt_of_le (Nat.factorization_lt p h1) (Nat.le_of_dvd h0 hd)
  omega

theorem must_five (ho : ¬ 2 ∣ N) (a : ℕ → ℕ) (hc : CoversPeriod N a) :
    5 ∣ N := by
  by_contra hm
  obtain ⟨l,hl,ht⟩ := available N
  have hs : Fits N 3 l := by
    refine ⟨hl.valid,hl.unique,fun p hp => by have := hl.above p hp; omega,?_⟩
    intro p hp hp3
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    have h4 : p≠4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ prime)
    have h5 : p≠5 := fun e => hm (e ▸ dvd)
    exact hl.uses p hp (by omega)
  have hs' : Fits N 2 (⟨3,2⟩::l) := insert_gate hs _ (by norm_num [Gate.Valid])
  have hv := required (H:=fun _ => N+9) ho hs' (exponent ho) a hc
  rw [estimate,estimate_tail (N:=N) (by intros;rfl) l hl.above] at hv
  have ha := excludeFive (charge_good N hl.valid) ht (by rw [five_score];decide +kernel) N
  exact not_le.mpr ha (by norm_num at hv; exact hv)

theorem must_nine (ho : ¬ 2 ∣ N) (a : ℕ → ℕ) (hc : CoversPeriod N a) :
    9 ∣ N := by
  by_contra hm
  obtain ⟨l,hl,ht⟩ := available N
  have h5 : Fits N 4 (⟨5,4/3⟩::l) := insert_gate hl _ (by norm_num [Gate.Valid])
  have h3 : Fits N 3 (⟨5,4/3⟩::l) := skip h5 (by decide) (by
    intro p hp hu
    rw [show p=4 by omega]
    decide)
  have hs : Fits N 2 (⟨3,3/2⟩::⟨5,4/3⟩::l) := insert_gate h3 _ (by norm_num [Gate.Valid])
  let H : ℕ → ℕ := fun p => if p=3 then 1 else N+9
  have hh : ∀ d, d ∣ N → ∀ p, d.factorization p ≤ H p := by
    intro d hd p
    unfold H
    split
    · subst p
      by_contra he
      have h0 := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (nz ho))).ne'
      have hpow : 3^2 ∣ d := (Nat.prime_three.pow_dvd_iff_le_factorization h0).mpr (by omega)
      exact hm (hpow.trans hd)
    · exact exponent ho _ hd _
  have hv := required ho hs hh a hc
  rw [estimate,estimate,estimate_tail (N:=N) (by intro p hp;simp [H,show p≠3 by omega])
        l hl.above] at hv
  have ha := excludeNine (charge_good N hl.valid) ht (by rw [nine_score];decide +kernel) N
  exact not_le.mpr ha (by norm_num [H] at hv;exact hv)

/-- Any odd covering period is divisible by 45. One arbitrary residue is
allowed for each divisor greater than one. -/
theorem fortyfive_period (ho : ¬ 2 ∣ N) (a : ℕ → ℕ) (hc : CoversPeriod N a) :
    45 ∣ N :=
  (by decide : Nat.Coprime 9 5).mul_dvd_of_dvd_of_dvd (must_nine ho a hc) (must_five ho a hc)

end Odd45.Wide

namespace Odd45
open Finset Small Wide

/-- Independent formal verification of the 45-divisibility statement.
No assumption on the factorization of the LCM is made. -/
theorem fortyfive_dvd (D : Finset ℕ) (a : ℕ → ℤ)
    (hD : ∀ d ∈ D, 1 < d ∧ Odd d)
    (cover : ∀ x : ℤ, ∃ d ∈ D, x ≡ a d [ZMOD (d:ℤ)]) :
    45 ∣ D.lcm id := by
  let Q := D.lcm id
  have h2 : ¬ 2 ∣ Q := by
    intro h
    have hprod : 2 ∣ D.prod id := h.trans (Finset.lcm_dvd_prod D id)
    exact Nat.not_even_iff_odd.mpr (odd_product D hD) (even_iff_two_dvd.mpr hprod)
  let residues := fun d : ℕ => (a d % (d:ℤ)).toNat
  apply fortyfive_period h2 residues
  intro x
  obtain ⟨d,hd,hx⟩ := cover (x:ℤ)
  have hb := (hD d hd).1
  have hp : (d:ℤ) ≠ 0 := by omega
  refine ⟨d,hb,Finset.dvd_lcm (f:=id) hd,?_⟩
  apply Int.natCast_modEq_iff.mp
  change (x:ℤ) % (d:ℤ) = (↑(a d % (d:ℤ)).toNat:ℤ) % (d:ℤ)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp),Int.emod_emod]
  exact hx

#check fortyfive_dvd
#print axioms fortyfive_dvd
end Odd45
