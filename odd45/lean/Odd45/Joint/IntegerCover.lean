module

public import Odd45.Joint.EncodeJoint

@[expose] public section
set_option autoImplicit false
namespace Odd45.Joint
open Finset Odd45.Small
variable {l : Chain} {N P d n : ℕ} {low : Bool}

theorem arbitrary_suffix (H : SoundList l P low)
    (A : Assignment N l) (w : List ℕ) (hw : w.length=l.length) :
    ∃ y : ℕ → ℕ, (steps l).map (fun s => y (A.q s.p)) = w := by
  apply values_of_list (steps l) (fun s => A.q s.p) _ w (by simpa [steps] using hw)
  have hu : (((steps l).map Step.p).map A.q).Nodup := List.Nodup.map_on
    (fun _ hi _ hj he => A.injective (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj) he)
    H.unique
  simpa only [List.map_map,Function.comp_def] using hu


theorem box_contains (H : SoundList l P low) (A : Assignment N l) (a r c : ℕ) (y : ℕ → ℕ)
    (ha : ∀ p : ℕ, p.Prime → choices r c y p ≡ a [MOD p^(d.factorization p)])
    (ss : List Step) (hs : ∀ s ∈ ss, s ∈ steps l)
    (b : Box ℕ) (he : encode A.q d a ss = some b) :
    b.contains (ss.map (fun s => y (A.q s.p))) := by
  induction ss generalizing b with
  | nil => simp [encode] at he
  | cons s ss ih =>
    rw [List.forall_mem_cons] at hs
    have ht := target_mem hs.1
    have hg := (target_facts H _ ht).2.1.trans (A.grows _ ht)
    let p := A.q s.p
    have ho : choices r c y p = y p := by
      have h3 : p ≠ 3 := by unfold p; omega
      have h5 : p ≠ 5 := by unfold p; omega
      simp [choices,h3,h5]
    have hmatch := ha p (A.isprime _ ht)
    rw [ho] at hmatch
    have hh : residue (p^d.factorization p) a (y p) = true := decide_eq_true hmatch
    simp only [encode] at he
    cases q : encode A.q d a ss with
    | none =>
      rw [q,prepend] at he
      split at he
      · contradiction
      · injection he with eq; subst b;exact hh
    | some z =>
      rw [q,prepend] at he
      injection he with eq
      subst b
      exact ⟨hh,ih hs.2 z q⟩

noncomputable def encodedList (A : Assignment N l) (a : ℕ → ℕ) : List ℕ :=
  N.divisors.toList.filter (fun d => (encode A.q d (a d) (steps l)).isSome)

theorem encoded_iff (A : Assignment N l) (a : ℕ → ℕ) :
    d ∈ encodedList A a ↔ (d ∣ N ∧ N ≠ 0) ∧ ∃ b, encode A.q d (a d) (steps l) = some b := by
  simp only [encodedList,List.mem_filter,Finset.mem_toList,Nat.mem_divisors,
    Option.isSome_iff_exists]

def boxAt (A : Assignment N l) (a : ℕ → ℕ) (d : ℕ) : Tagged ℕ :=
  (tag d,(encode A.q d (a d) (steps l)).getD (.last 1 (fun _ => false)))

theorem idx_box (A : Assignment N l) (a : ℕ → ℕ) (he : d ∈ encodedList A a) :
    idx (boxAt A a d) = slot l A.q a d := by
  obtain ⟨b,hb⟩ := ((encoded_iff A a).mp he).2
  simp only [slot,boxAt,idx,hb,Option.getD_some,Small.code]

noncomputable def suffixBoxes (A : Assignment N l) (a : ℕ → ℕ) := (encodedList A a).map (boxAt A a)

theorem distinct (h : Profile N) (A : Assignment N l) (a : ℕ → ℕ) :
    ((suffixBoxes A a).map idx).Nodup := by
  rw [suffixBoxes,List.map_map]
  have hu : (encodedList A a).Nodup := List.Nodup.sublist List.filter_sublist N.divisors.nodup_toList
  apply List.Nodup.map_on _ hu
  intro d hd n hn eq
  simp only [Function.comp_apply,idx_box A a hd,idx_box A a hn] at eq
  exact slot_injective h A a ((encoded_iff A a).mp hd).1.1 ((encoded_iff A a).mp hn).1.1 eq

theorem valid_all (h : Profile N) (H : SoundList l P low) (h7 : Fixed7 N low) (A : Assignment N l) (a : ℕ → ℕ) :
    ∀ q ∈ suffixBoxes A a, Strong (uniform N h.nonzero) N l q.2 := by
  intro q hq
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨hm,_⟩,b,hb⟩ := (encoded_iff A a).mp hd
  simp only [boxAt,hb,Option.getD_some]
  exact valid_encoding h H A h7 hm _ _ (by intro x hx;exact hx) _ hb

theorem tags_all (h : Profile N) (A : Assignment N l) (a : ℕ → ℕ) :
    ∀ q ∈ suffixBoxes A a, q.1 ≤ 5 := by
  intro q hq
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
  exact h.tag_le ((encoded_iff A a).mp hd).1.1

noncomputable def labels (A : Assignment N l) (a : ℕ → ℕ) : Marks :=
  fun q => a (Function.invFunOn (slot l A.q a) {m | m ∣ N} q)

theorem label_of_dvd (h : Profile N) (A : Assignment N l) (a : ℕ → ℕ)
    (hd : d ∣ N) : labels A a (slot l A.q a d) = a d := by
  have hi : Set.InjOn (slot l A.q a) {m | m ∣ N} :=
    fun _ x _ y eq => slot_injective h A a x y eq
  exact congrArg a (hi.leftInvOn_invFunOn hd)

theorem build_product (h : Profile N) (H : SoundList l P low) (A : Assignment N l) (a : ℕ → ℕ)
    (hc : CoversPeriod N a) : ProductCover l (labels A a) (suffixBoxes A a) := by
  intro r c hr hc' xs hx
  obtain ⟨y,rfl⟩ := arbitrary_suffix H A xs hx
  obtain ⟨x,hx⟩ := crt N (choices r c y)
  obtain ⟨d,hm,hd,ha⟩ := hc x
  have ha' := agree d N x (a d) h.nonzero hd _ hx ha
  have hsmall := small_classes h hd r c _ hr hc' y ha'
  have hmark := label_of_dvd h A a hd
  cases he : encode A.q d (a d) (steps l) with
  | none =>
    left
    refine ⟨tag d, pure_tag h A a hd hm he, h.tag_le hd,?_⟩
    simp only [slot,he,Small.code] at hmark
    unfold pos
    rwa [hmark]
  | some b =>
    right
    have ht : d ∈ encodedList A a := (encoded_iff A a).mpr ⟨⟨hd,h.nonzero⟩,b,he⟩
    refine ⟨boxAt A a d,List.mem_map.mpr ⟨d,ht,rfl⟩,?_,?_⟩
    · rw [idx_box A a ht,hmark]
      exact hsmall
    · simp only [boxAt,he,Option.getD_some]
      exact box_contains H A _ r c y ha' (steps l) (fun _ hx => hx) b he

/-- Any valid numerical chain over the specified prime list gives a
    lower bound on the number of primes other than 3 and 5. -/
theorem more_primes (H : SoundList l P low) (good : CoversAll l) (h : Profile N)
    (h7 : Fixed7 N low) (a : ℕ → ℕ) (hc : CoversPeriod N a) :
    l.length < (residual N).card := by
  by_contra hh
  obtain ⟨A⟩ := allocate H N h.odd (by omega)
  exact no_product N (uniform N h.nonzero) l good (labels A a)
    (suffixBoxes A a) (tags_all h A a) (distinct h A a) (valid_all h H h7 A a)
    (build_product h H A a hc)

theorem count_period (H : SoundList l P low) (good : CoversAll l) (h : Profile N)
    (h7 : Fixed7 N low) (h9 : 9 ∣ N) (h5 : 5 ∣ N)
    (a : ℕ → ℕ) (hc : CoversPeriod N a) :
    l.length+3 ≤ N.primeFactors.card := by
  have hv : ({3,5} : Finset ℕ) ⊆ N.primeFactors := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by decide +kernel,dvd_trans (by decide : 3 ∣ 9) h9,h.nonzero⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide +kernel,h5,h.nonzero⟩
  have hs : (residual N).card + ({3,5} : Finset ℕ).card = N.primeFactors.card :=
    card_sdiff_add_card_eq_card hv
  have h2 : ({3,5} : Finset ℕ).card=2 := by decide +kernel
  have := more_primes H good h h7 a hc
  omega

end Odd45.Joint
