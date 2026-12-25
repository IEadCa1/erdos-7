module

public import Odd45.Arithmetic.Encoding

@[expose] public section
set_option autoImplicit false
namespace Odd45.Small

variable {N d : ℕ}

theorem values_of_list (ss : List Step) (k : Step → ℕ)
    (hs : (ss.map k).Nodup) (w : List ℕ) (hw : w.length = ss.length) :
    ∃ y : ℕ → ℕ, ss.map (fun s => y (k s)) = w := by
  induction ss generalizing w with
  | nil => exact ⟨fun _ => 0, by simp_all⟩
  | cons s l ih =>
    rw [List.map_cons,List.nodup_cons] at hs
    cases w with
    | nil => simp at hw
    | cons a w =>
      obtain ⟨y,hy⟩ := ih hs.2 w (by simpa using hw)
      let z := fun n => if n=k s then a else y n
      have hz : l.map (fun t => z (k t)) = l.map (fun t => y (k t)) := by
        apply List.map_congr_left
        intro t ht
        have hh : k t ≠ k s := fun h => hs.1 (List.mem_map.mpr ⟨t,ht,h⟩)
        simp [z,hh]
      refine ⟨z,?_⟩
      rw [List.map_cons,hz,hy]
      simp [z]

theorem arbitrary_suffix (A : Assignment N) (w : List ℕ) (hw : w.length=tail39.length) :
    ∃ y : ℕ → ℕ, tail39.map (fun s => y (A.q s.p)) = w := by
  apply values_of_list tail39 (fun s => A.q s.p) _ w hw
  have hu : ((tail39.map Step.p).map A.q).Nodup := List.Nodup.map_on
    (fun _ hi _ hj he => A.injective (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj) he)
    target_distinct
  simpa only [List.map_map,Function.comp_def] using hu

theorem crt (N : ℕ) (f : ℕ → ℕ) :
    ∃ x : ℕ, ∀ p : ℕ, x ≡ f p [MOD p^(N.factorization p)] := by
  let b := fun p => p ^ (N.factorization p)
  have nonzero : ∀ p ∈ N.primeFactors, b p ≠ 0 :=
    fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have pc : (↑N.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime b) := by
    intro p hp q hq h
    have cop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr h
    exact cop.pow _ _
  obtain ⟨x,h⟩ := Nat.chineseRemainderOfFinset f b N.primeFactors nonzero pc
  refine ⟨x,fun p => ?_⟩
  by_cases hp : p ∈ N.primeFactors
  · exact h p hp
  have he : N.factorization p=0 := by
    rw [Nat.factorization_eq_zero_iff]
    rw [Nat.mem_primeFactors] at hp
    tauto
  rw [he,pow_zero]
  exact Nat.modEq_one

theorem agree (d N x a : ℕ) (hN : N ≠ 0) (hd : d ∣ N)
    (f : ℕ → ℕ) (h : ∀ p, x ≡ f p [MOD p^(N.factorization p)])
    (ha : x ≡ a [MOD d]) (p : ℕ) (hp : p.Prime) :
    f p ≡ a [MOD p^(d.factorization p)] := by
  have h0 := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hN)).ne'
  have he := (Nat.factorization_le_iff_dvd h0 hN).mpr hd p
  have h1 := (h p).of_dvd (pow_dvd_pow p he)
  have h2 := ha.of_dvd ((hp.pow_dvd_iff_le_factorization h0).mpr (le_refl _))
  exact h1.symm.trans h2

def choices (r c : ℕ) (y : ℕ → ℕ) (p : ℕ) :=
  if p=3 then r else if p=5 then c else y p

theorem small_classes (h : Profile N) (hd : d ∣ N)
    (r c a : ℕ) (hr : r < 9) (hc : c < 5) (y : ℕ → ℕ)
    (ha : ∀ p : ℕ, p.Prime → choices r c y p ≡ a [MOD p^(d.factorization p)]) :
    activeAt (tag d) a r c := by
  have h3 : r % (3 ^ d.factorization 3) = a % (3 ^ d.factorization 3) :=
    ha 3 (by decide +kernel)
  have h5 : c % (5 ^ d.factorization 5) = a % (5 ^ d.factorization 5) :=
    ha 5 (by decide +kernel)
  have hb (e : d.factorization 3=1) : r % 3 = a % 3 := by rw [e] at h3; exact h3
  have hn (e : d.factorization 3=2) : r = a % 9 := by
    rw [e] at h3
    change r%9=a%9 at h3
    rwa [Nat.mod_eq_of_lt hr] at h3
  have hv (e : d.factorization 5=1) : c = a % 5 := by
    rw [e] at h5
    change c%5=a%5 at h5
    rwa [Nat.mod_eq_of_lt hc] at h5
  obtain ⟨h0,h1⟩ := h.caps hd
  have u : d.factorization 3=0 ∨ d.factorization 3=1 ∨ d.factorization 3=2 := by omega
  have v : d.factorization 5=0 ∨ d.factorization 5=1 := by omega
  unfold tag
  rcases v with v|v <;> rcases u with u|u|u <;> rw [u,v]
  · exact True.intro
  · exact hb u
  · exact hn u
  · exact hv v
  · exact ⟨hb u,hv v⟩
  · exact ⟨hn u,hv v⟩

theorem box_contains (A : Assignment N) (a r c : ℕ) (y : ℕ → ℕ)
    (ha : ∀ p : ℕ, p.Prime → choices r c y p ≡ a [MOD p^(d.factorization p)])
    (ss : List Step) (hs : ∀ s ∈ ss, s ∈ tail39)
    (b : Box ℕ) (he : encode A.q d a ss = some b) :
    b.contains (ss.map (fun s => y (A.q s.p))) := by
  induction ss generalizing b with
  | nil => simp [encode] at he
  | cons s ss ih =>
    rw [List.forall_mem_cons] at hs
    have ht := target_mem s hs.1
    have hg := (target_facts _ ht).2.1.trans (A.grows _ ht)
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

end Odd45.Small
