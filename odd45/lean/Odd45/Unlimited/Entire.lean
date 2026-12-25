module

public import Odd45.Unlimited.FullCover

@[expose] public section

set_option autoImplicit false
namespace Odd45.Unlimited
open Odd45.Small Odd45.Joint Finset

def stepsOf (l : List Gate) := l.map fun g => (⟨g.p,0⟩:Step)
def atBox (l : List Gate) (a : ℕ → ℕ) (d : ℕ) := encode id d (a d) (stepsOf l)

variable {N d m : ℕ} {l : List Gate}

theorem coordinate (l : List Gate) :
    (stepsOf l).map Step.p = l.map Gate.p := by simp [stepsOf,Function.comp_def]

theorem det (prof : Profile N) (hl : Fits N 2 l) (hd : d ∣ N) (p : ℕ)
    (hp : p ∉ l.map Gate.p) : d.factorization p = 0 := by
  rw [Nat.factorization_eq_zero_iff]
  by_contra hh
  push Not at hh
  have hx : p ∣ N := hh.2.1.trans hd
  have hq := hh.1.two_le
  have he : p ≠ 2 := fun h => prof.odd (h ▸ hx)
  exact hp (hl.uses p (Nat.mem_primeFactors.mpr ⟨hh.1,hx,prof.nonzero⟩) (by omega))

theorem same (h : Profile N) (hl : Fits N 2 l) (a : ℕ → ℕ)
    (hd : d ∣ N) (hm : m ∣ N) (he : code (atBox l a d) = code (atBox l a m)) :
    d=m := by
  have hp := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h.nonzero)).ne'
  have hq := (Nat.pos_of_dvd_of_pos hm (Nat.pos_of_ne_zero h.nonzero)).ne'
  apply Nat.factorization_inj (show d ∈ {x : ℕ | x ≠ 0} from hp)
    (show m ∈ {x : ℕ | x ≠ 0} from hq)
  apply Finsupp.ext
  intro p
  by_cases hx : p ∈ l.map Gate.p
  · rw [← coordinate] at hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    exact recover (stepsOf l) he g hg
  · rw [det h hl hd p hx,det h hl hm p hx]

theorem not_empty (h : Profile N) (hl : Fits N 2 l) (a : ℕ → ℕ)
    (hd : d ∣ N) (hb : 1 < d) : ∃ q, atBox l a d = some q := by
  cases he : atBox l a d with
  | none =>
    have hh : atBox l a 1 = none := encode_one _ _ _
    have := same h hl a hd (one_dvd N) (by rw [he,hh])
    omega
  | some q => exact ⟨q,rfl⟩

theorem not_first (h : Profile N) {g : Gate} (hg : g.p=3) (hl : Fits N 2 (g::l))
    (a : ℕ → ℕ) (hd : d ∣ N) (hne : d≠3) :
    code (atBox (g::l) a d) ≠ [1] := by
  intro hh
  simp only [atBox,stepsOf,List.map_cons,encode,id_eq,hg] at hh
  have htail := congrArg List.tail hh
  have hhead := congrArg (fun w => List.headD w 0) hh
  rw [code_tail] at htail
  simp only [code_head,List.headD_cons] at hhead
  have hz : code (atBox l a d) = code (atBox l a 1) := by
    have ht : atBox l a 1 = none := encode_one _ _ _
    rw [ht]
    exact htail
  have h0 := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h.nonzero)).ne'
  apply hne
  apply Nat.factorization_inj (show d ∈ {x : ℕ | x ≠ 0} from h0)
    (show 3 ∈ {x : ℕ | x ≠ 0} by decide)
  apply Finsupp.ext
  intro p
  by_cases hp : p=3
  · rw [hp,hhead,Nat.prime_three.factorization_self]
  have hm : Nat.factorization 3 p=0 := by
    by_contra hq
    exact hp (Nat.prime_three.eq_of_factorization_pos hq).symm
  rw [hm]
  by_cases hx : p ∈ l.map Gate.p
  · rw [← coordinate] at hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    have ht := recover (stepsOf l) hz s hs
    simpa using ht
  · exact det h hl hd p (by simp [hg,hp,hx])

theorem all_encoded (h : Profile N) (hd : d ∣ N) (a : ℕ → ℕ) (l : List Gate)
    (good : Valid l) (b : Box ℕ) (hb : atBox l a d = some b) :
    Lawful (uniform N h.nonzero) N l b := by
  induction l generalizing b with
  | nil => simp [atBox,stepsOf,encode] at hb
  | cons g l ih =>
    have hp := good _ List.mem_cons_self
    have h0 := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h.nonzero)).ne'
    let p := g.p
    let e := d.factorization p
    have hpow : p^e ∣ d := by
      by_cases ht : p.Prime
      · exact (ht.pow_dvd_iff_le_factorization h0).mpr (le_refl _)
      · simp [e,Nat.factorization_eq_zero_of_not_prime _ ht]
    have hv : 0<p := lt_trans (by decide) hp.1
    have law := Joint.prob (a:=a d) h.nonzero (le_refl p) hv (hpow.trans hd)
    have cap : e ≤ height N p := by
      unfold height e
      split
      · rename_i eq;rw [eq];exact (h.caps hd).1
      · split
        · rename_i eq;rw [eq];exact (h.caps hd).2
        · have := lt_of_lt_of_le (Nat.factorization_lt p h0)
            (Nat.le_of_dvd (Nat.pos_of_ne_zero h.nonzero) hd)
          omega
    have univ : e=0 → ∀ x, residue (p^e) (a d) x = true := by
      intro eq x
      simp [eq,residue,Nat.mod_one]
    change prepend e (residue (p^e) (a d)) (atBox l a d) = some b at hb
    cases ho : atBox l a d with
    | none =>
      rw [ho,prepend] at hb
      split at hb
      · contradiction
      · rename_i hn
        injection hb with eq
        subst b
        exact ⟨cap,univ,law,fun _ => Nat.pos_of_ne_zero hn⟩
    | some y =>
      rw [ho,prepend] at hb
      injection hb with eq
      subst b
      exact ⟨⟨cap,univ,law,fun h0 => False.elim (y.key_ne h0)⟩,
        ih (fun s hs => good _ (List.mem_cons_of_mem _ hs)) y ho⟩

end Odd45.Unlimited
