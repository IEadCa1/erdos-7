module

public import Odd45.Joint.PrimeRows

@[expose] public section
set_option autoImplicit false

namespace Odd45.Joint
open Finset Odd45.Small

variable {l : Chain} {N P d n : ℕ} {low : Bool}

def slot (l : Chain) (q a : ℕ → ℕ) (d : ℕ) : Slot :=
  (tag d,code (encode q d (a d) (steps l)))

/-- The short input keeps the actual 7-coordinate. -/
def Fixed7 (N : ℕ) (low : Bool) := low=true → 7 ∣ N ∧ N.factorization 7 ≤ 2

theorem prob {p q a e : ℕ} (hn : N ≠ 0) (le : p ≤ q) (hp : 0<p) (hd : q^e ∣ N) :
    (uniform N hn).E (bad (residue (q^e) a)) ≤ 1 / (p:ℚ)^e := by
  have hq : 0<q := by omega
  have h1 := residue_bound N hn a (q^e) hd
  apply le_trans h1
  rw [← Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul]
  exact_mod_cast Nat.pow_le_pow_left le e

theorem height_ok (H : SoundList l P low) (A : Assignment N l) (hn : N ≠ 0)
    (h7 : Fixed7 N low) (hd : d ∣ N) (k : Link) (hk : k ∈ l) :
    d.factorization (A.q k.1.p) ≤ k.1.height N := by
  have he := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)).ne'
  rw [Rule.height,Rule.last]
  split
  · rename_i hc
    obtain ⟨hs,hp⟩ := (H.facts k hk).2.2.2 hc
    obtain ⟨h0,h1⟩ := h7 hs
    have h2 : 7 ∈ support l := by
      rw [← hp]
      exact target_mem (List.mem_map.mpr ⟨k,hk,rfl⟩)
    have h3 : 7 ∈ residual N := mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨by decide +kernel,h0,hn⟩,by simp⟩
    rw [hp,A.keeps 7 h3 h2]
    exact ((Nat.factorization_le_iff_dvd he hn).mpr hd 7).trans h1
  · have ht := lt_of_lt_of_le (Nat.factorization_lt (A.q k.1.p) he)
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
    omega

theorem slot_injective (h : Profile N) (A : Assignment N l) (a : ℕ → ℕ)
    (hd : d ∣ N) (hn : n ∣ N) (eq : slot l A.q a d = slot l A.q a n) : d=n := by
  have h0 : tag d = tag n := congrArg Prod.fst eq
  have h1 : code (encode A.q d (a d) (steps l)) = code (encode A.q n (a n) (steps l)) :=
    congrArg Prod.snd eq
  have pd := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h.nonzero)).ne'
  have pn := (Nat.pos_of_dvd_of_pos hn (Nat.pos_of_ne_zero h.nonzero)).ne'
  apply Nat.factorization_inj (show d ∈ {x : ℕ | x ≠ 0} from pd)
    (show n ∈ {x : ℕ | x ≠ 0} from pn)
  apply Finsupp.ext
  intro p
  have hd0 := h.caps hd
  have hn0 := h.caps hn
  unfold tag at h0
  by_cases h3 : p=3
  · subst p;omega
  by_cases h5 : p=5
  · subst p;omega
  by_cases hp : p ∈ residual N
  · obtain ⟨t,ht,rfl⟩ := A.uses _ hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    exact recover (steps l) h1 s hs
  · rw [off_support hd _ h3 h5 h.nonzero hp,off_support hn _ h3 h5 h.nonzero hp]

theorem pure_tag (h : Profile N) (A : Assignment N l) (a : ℕ → ℕ)
    (hd : d ∣ N) (hm : 1 < d) (he : encode A.q d (a d) (steps l) = none) :
    1 ≤ tag d := by
  by_contra hx
  have hs : slot l A.q a d = slot l A.q a 1 := by
    have eq : tag d = 0 := by omega
    simp [slot,he,encode_one,eq,show tag 1 = 0 by simp [tag]]
  have := slot_injective h A a hd (one_dvd N) hs
  omega

theorem valid_encoding (h : Profile N) (H : SoundList l P low) (A : Assignment N l)
    (h7 : Fixed7 N low) (hd : d ∣ N) (a : ℕ)
    (ss : Chain) (hs : ∀ k ∈ ss, k ∈ l)
    (b : Box ℕ) (hb : encode A.q d a (steps ss) = some b) :
    Strong (uniform N h.nonzero) N ss b := by
  induction ss generalizing b with
  | nil => simp [encode,steps] at hb
  | cons k ss ih =>
    rw [List.forall_mem_cons] at hs
    have hx : k.1.p ∈ support l := target_mem (List.mem_map.mpr ⟨k,hs.1,rfl⟩)
    have hq := A.isprime _ hx
    have hp := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h.nonzero)).ne'
    let q := A.q k.1.p
    let e := d.factorization q
    have hpow : q^e ∣ d := (hq.pow_dvd_iff_le_factorization hp).mpr (le_refl _)
    have hv : 0 < k.1.p := lt_of_lt_of_le (by decide : 0 < 7) (H.facts k hs.1).2.1
    have law := prob (a:=a) h.nonzero (A.grows _ hx) hv (hpow.trans hd)
    have cap := height_ok H A h.nonzero h7 hd k hs.1
    have univ : e=0 → ∀ x, residue (q^e) a x = true := by
      intro eq x
      simp [eq,residue,Nat.mod_one]
    rw [show steps (k::ss) = k.1.s :: steps ss by rfl] at hb
    simp only [encode] at hb
    cases ho : encode A.q d a (steps ss) with
    | none =>
      rw [ho,prepend] at hb
      split at hb
      · contradiction
      · rename_i hn
        injection hb with eq
        subst b
        rw [Strong]
        exact ⟨cap,univ,law,fun _ => Nat.pos_of_ne_zero hn⟩
    | some y =>
      rw [ho,prepend] at hb
      injection hb with eq
      subst b
      rw [Strong]
      exact ⟨⟨cap,univ,law,fun h0 => False.elim (y.key_ne h0)⟩,ih hs.2 y ho⟩

end Odd45.Joint
