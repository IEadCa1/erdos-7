module

public import Odd45.Arithmetic.Measure

@[expose] public section
set_option autoImplicit false
namespace Odd45.Small
open Finset

def prepend (e : ℕ) (m : ℕ → Bool) : Option (Box ℕ) → Option (Box ℕ)
  | none => if e=0 then none else some (.last e m)
  | some z => some (.more e m z)

def code : Option (Box ℕ) → Word
  | none => []
  | some z => z.key

theorem code_head (e : ℕ) (m : ℕ → Bool) (o : Option (Box ℕ)) :
    (code (prepend e m o)).headD 0 = e := by
  cases o with
  | none => rw [prepend];split <;> simp_all [code,Box.key]
  | some z => rfl

theorem code_tail (e : ℕ) (m : ℕ → Bool) (o : Option (Box ℕ)) :
    (code (prepend e m o)).tail = code o := by
  cases o with
  | none => rw [prepend];split <;> rfl
  | some z => rfl

def encode (q : ℕ → ℕ) (d a : ℕ) : List Step → Option (Box ℕ)
  | [] => none
  | s::ss =>
    let p := q s.p
    let j := d.factorization p
    prepend j (residue (p^j) a) (encode q d a ss)

theorem recover {q : ℕ → ℕ} {d a n b : ℕ} (ss : List Step)
    (h : code (encode q d a ss) = code (encode q n b ss)) :
    ∀ s ∈ ss, d.factorization (q s.p)=n.factorization (q s.p) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [encode] at h
    have h0 := congrArg (fun w => List.headD w 0) h
    have ht := congrArg List.tail h
    simp only [code_head] at h0
    simp only [code_tail] at ht
    exact List.forall_mem_cons.mpr ⟨h0,ih ht⟩

theorem encode_one (q : ℕ → ℕ) (a : ℕ) (ss : List Step) : encode q 1 a ss = none := by
  induction ss with
  | nil => rfl
  | cons _ _ ih => simp [encode,ih,prepend]

def tag (d : ℕ) := d.factorization 3 + 3*d.factorization 5

def slot (q a : ℕ → ℕ) (d : ℕ) : Slot :=
  (tag d,code (encode q d (a d) tail39))

structure Profile (N : ℕ) : Prop where
  odd : ¬ 2 ∣ N
  three : ¬ 27 ∣ N
  five : ¬ 25 ∣ N

variable {N d n : ℕ}

theorem Profile.nonzero (h : Profile N) : N ≠ 0 := by
  rintro rfl;exact h.odd (dvd_zero _)

theorem Profile.caps (h : Profile N) (hd : d ∣ N) :
    d.factorization 3 ≤ 2 ∧ d.factorization 5 ≤ 1 := by
  have he := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h.nonzero)
  constructor
  · by_contra hbad
    have hpow : 3^3 ∣ d :=
      ((show Nat.Prime 3 by decide +kernel).pow_dvd_iff_le_factorization he.ne').mpr (by omega)
    exact h.three (hpow.trans hd)
  · by_contra hbad
    have hpow : 5^2 ∣ d :=
      ((show Nat.Prime 5 by decide +kernel).pow_dvd_iff_le_factorization he.ne').mpr (by omega)
    exact h.five (hpow.trans hd)

theorem Profile.tag_le (h : Profile N) (hd : d ∣ N) : tag d ≤ 5 := by
  obtain ⟨_,_⟩ := h.caps hd
  unfold tag;omega

theorem off_support (hd : d ∣ N) (p : ℕ) (h3 : p ≠ 3) (h5 : p ≠ 5)
    (hn : N ≠ 0) (hp : p ∉ residual N) : d.factorization p = 0 := by
  rw [Nat.factorization_eq_zero_iff]
  by_contra hb
  push Not at hb
  apply hp
  exact mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hb.1,hb.2.1.trans hd,hn⟩,
    by simp [h3,h5]⟩

theorem slot_injective (h : Profile N) (A : Assignment N) (a : ℕ → ℕ)
    (hd : d ∣ N) (hn : n ∣ N) (eq : slot A.q a d = slot A.q a n) : d=n := by
  have h0 : tag d = tag n := congrArg Prod.fst eq
  have h1 : code (encode A.q d (a d) tail39) = code (encode A.q n (a n) tail39) :=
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
    exact recover tail39 h1 s hs
  · rw [off_support hd _ h3 h5 h.nonzero hp,off_support hn _ h3 h5 h.nonzero hp]

theorem pure_tag (h : Profile N) (A : Assignment N) (a : ℕ → ℕ)
    (hd : d ∣ N) (hm : 1 < d) (he : encode A.q d (a d) tail39 = none) :
    1 ≤ tag d := by
  by_contra hx
  have hs : slot A.q a d = slot A.q a 1 := by
    have eq : tag d = 0 := by omega
    simp [slot,he,encode_one,eq,show tag 1 = 0 by simp [tag]]
  have := slot_injective h A a hd (one_dvd N) hs
  omega

theorem valid_encoding (h : Profile N) (A : Assignment N) (hd : d ∣ N)
    (a : ℕ) (ss : List Step) (hs : ∀ s ∈ ss, s ∈ tail39)
    (b : Box ℕ) (hb : encode A.q d a ss = some b) :
    Valid (fun _ => uniform N h.nonzero) (schedule N) ss b := by
  induction ss generalizing b with
  | nil => simp [encode] at hb
  | cons s ss ih =>
    rw [List.forall_mem_cons] at hs
    have hx := target_mem s hs.1
    have hq := A.isprime _ hx
    have hp := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h.nonzero)).ne'
    have hpow := (hq.pow_dvd_iff_le_factorization hp).mpr
      (le_refl (d.factorization (A.q s.p)))
    have he := lt_of_lt_of_le (Nat.factorization_lt (A.q s.p) hp)
      (Nat.le_of_dvd (Nat.pos_of_ne_zero h.nonzero) hd)
    have law := allowed_residue N h.nonzero s hs.1 (A.q s.p) a _
      (A.grows _ hx) (hpow.trans hd) he
    simp only [encode] at hb
    cases ho : encode A.q d a ss with
    | none =>
      rw [ho,prepend] at hb
      split at hb
      · contradiction
      · rename_i hn
        injection hb with eq
        subst b
        exact ⟨hn,law⟩
    | some y =>
      rw [ho,prepend] at hb
      injection hb with eq
      subst b
      exact ⟨law,ih hs.2 y ho⟩

end Odd45.Small
