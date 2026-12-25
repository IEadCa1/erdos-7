module

public import Odd45.Arithmetic.CRTBridge

@[expose] public section
set_option autoImplicit false
namespace Odd45.Small
open Finset

variable {N d : ℕ}

noncomputable def encodedList (A : Assignment N) (a : ℕ → ℕ) : List ℕ :=
  N.divisors.toList.filter (fun d => (encode A.q d (a d) tail39).isSome)

theorem encoded_iff (A : Assignment N) (a : ℕ → ℕ) :
    d ∈ encodedList A a ↔ (d ∣ N ∧ N ≠ 0) ∧ ∃ b, encode A.q d (a d) tail39 = some b := by
  simp only [encodedList,List.mem_filter,Finset.mem_toList,Nat.mem_divisors,
    Option.isSome_iff_exists]

def boxAt (A : Assignment N) (a : ℕ → ℕ) (d : ℕ) : Tagged ℕ :=
  (tag d,(encode A.q d (a d) tail39).getD (.last 1 (fun _ => false)))

theorem idx_box (A : Assignment N) (a : ℕ → ℕ) (he : d ∈ encodedList A a) :
    idx (boxAt A a d) = slot A.q a d := by
  obtain ⟨b,hb⟩ := ((encoded_iff A a).mp he).2
  simp only [slot,boxAt,idx,hb,Option.getD_some,code]

noncomputable def suffixBoxes (A : Assignment N) (a : ℕ → ℕ) := (encodedList A a).map (boxAt A a)

theorem distinct (h : Profile N) (A : Assignment N) (a : ℕ → ℕ) :
    ((suffixBoxes A a).map idx).Nodup := by
  rw [suffixBoxes,List.map_map]
  have hu : (encodedList A a).Nodup := List.Nodup.sublist List.filter_sublist N.divisors.nodup_toList
  apply List.Nodup.map_on _ hu
  intro d hd n hn eq
  simp only [Function.comp_apply,idx_box A a hd,idx_box A a hn] at eq
  exact slot_injective h A a ((encoded_iff A a).mp hd).1.1 ((encoded_iff A a).mp hn).1.1 eq

theorem valid_all (h : Profile N) (A : Assignment N) (a : ℕ → ℕ) :
    ∀ q ∈ suffixBoxes A a, Valid (fun _ => uniform N h.nonzero) (schedule N) tail39 q.2 := by
  intro q hq
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨hm,_⟩,b,hb⟩ := (encoded_iff A a).mp hd
  simp only [boxAt,hb,Option.getD_some]
  exact valid_encoding h A hm _ _ (by intro x hx;exact hx) _ hb

theorem tags_all (h : Profile N) (A : Assignment N) (a : ℕ → ℕ) :
    ∀ q ∈ suffixBoxes A a, q.1 ≤ 5 := by
  intro q hq
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
  exact h.tag_le ((encoded_iff A a).mp hd).1.1

noncomputable def labels (A : Assignment N) (a : ℕ → ℕ) : Marks :=
  fun q => a (Function.invFunOn (slot A.q a) {m | m ∣ N} q)

theorem label_of_dvd (h : Profile N) (A : Assignment N) (a : ℕ → ℕ)
    (hd : d ∣ N) : labels A a (slot A.q a d) = a d := by
  have hi : Set.InjOn (slot A.q a) {m | m ∣ N} :=
    fun _ x _ y eq => slot_injective h A a x y eq
  exact congrArg a (hi.leftInvOn_invFunOn hd)

def CoversPeriod (N : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, ∃ d : ℕ, 1 < d ∧ d ∣ N ∧ x ≡ a d [MOD d]

theorem build_product (h : Profile N) (A : Assignment N) (a : ℕ → ℕ)
    (hc : CoversPeriod N a) : ProductCover (labels A a) (suffixBoxes A a) := by
  intro r c hr hc' xs hx
  obtain ⟨y,rfl⟩ := arbitrary_suffix A xs hx
  obtain ⟨x,hx⟩ := crt N (choices r c y)
  obtain ⟨d,hm,hd,ha⟩ := hc x
  have ha' := agree d N x (a d) h.nonzero hd _ hx ha
  have hsmall := small_classes h hd r c _ hr hc' y ha'
  have hmark := label_of_dvd h A a hd
  cases he : encode A.q d (a d) tail39 with
  | none =>
    left
    refine ⟨tag d, pure_tag h A a hd hm he, h.tag_le hd,?_⟩
    simp only [slot,he,code] at hmark
    unfold pos
    rwa [hmark]
  | some b =>
    right
    have ht : d ∈ encodedList A a := (encoded_iff A a).mpr ⟨⟨hd,h.nonzero⟩,b,he⟩
    refine ⟨boxAt A a d,List.mem_map.mpr ⟨d,ht,rfl⟩,?_,?_⟩
    · rw [idx_box A a ht,hmark]
      exact hsmall
    · simp only [boxAt,he,Option.getD_some]
      exact box_contains A _ r c y ha' tail39 (fun _ hx => hx) b he

/-- The arithmetic theorem. The period need not be the least one.
    Even allowing one residue for *every* divisor greater than one
    forces at least 38 distinct primes outside {3,5}. -/
theorem period_primes (h : Profile N) (a : ℕ → ℕ) (hc : CoversPeriod N a) :
    38 ≤ (residual N).card := by
  by_contra hh
  obtain ⟨A⟩ := allocate N h.odd (by omega)
  exact no_product_39 (fun _ => uniform N h.nonzero) (schedule N) (labels A a)
    (suffixBoxes A a) (tags_all h A a) (distinct h A a) (valid_all h A a)
    (build_product h A a hc)

theorem omega40 (h : Profile N) (h9 : 9 ∣ N) (h5 : 5 ∣ N) (a : ℕ → ℕ)
    (hc : CoversPeriod N a) : 40 ≤ N.primeFactors.card := by
  have hv : ({3,5} : Finset ℕ) ⊆ N.primeFactors := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by decide +kernel, dvd_trans (by decide : 3 ∣ 9) h9,h.nonzero⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide +kernel, h5,h.nonzero⟩
  have hs : (residual N).card + ({3,5} : Finset ℕ).card = N.primeFactors.card :=
    card_sdiff_add_card_eq_card hv
  have h2 : ({3,5} : Finset ℕ).card=2 := by decide +kernel
  have := period_primes h a hc
  omega

end Odd45.Small
