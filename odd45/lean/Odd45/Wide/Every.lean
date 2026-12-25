module

public import Odd45.Wide.Switch

@[expose] public section

set_option autoImplicit false
namespace Odd45.Wide
open Odd45.Small Odd45.Joint Odd45.Unlimited Finset
variable {N d m : ℕ} {l : List Gate}

theorem nz (h : ¬ 2 ∣ N) : N≠0 := fun e => h (by rw [e];exact dvd_zero _)

theorem det (prof : ¬ 2 ∣ N) (hl : Fits N 2 l) (hd : d ∣ N) (p : ℕ)
    (hp : p ∉ l.map Gate.p) : d.factorization p = 0 := by
  rw [Nat.factorization_eq_zero_iff]
  by_contra hh
  push Not at hh
  have hx : p ∣ N := hh.2.1.trans hd
  have hq := hh.1.two_le
  have he : p ≠ 2 := fun h => prof (h ▸ hx)
  exact hp (hl.uses p (Nat.mem_primeFactors.mpr ⟨hh.1,hx,(nz prof)⟩) (by omega))

theorem same (h : ¬ 2 ∣ N) (hl : Fits N 2 l) (a : ℕ → ℕ)
    (hd : d ∣ N) (hm : m ∣ N) (he : code (atBox l a d) = code (atBox l a m)) :
    d=m := by
  have hp := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (nz h))).ne'
  have hq := (Nat.pos_of_dvd_of_pos hm (Nat.pos_of_ne_zero (nz h))).ne'
  apply Nat.factorization_inj (show d ∈ {x : ℕ | x ≠ 0} from hp)
    (show m ∈ {x : ℕ | x ≠ 0} from hq)
  apply Finsupp.ext
  intro p
  by_cases hx : p ∈ l.map Gate.p
  · rw [← coordinate] at hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    exact recover (stepsOf l) he g hg
  · rw [det h hl hd p hx,det h hl hm p hx]

theorem not_empty (h : ¬ 2 ∣ N) (hl : Fits N 2 l) (a : ℕ → ℕ)
    (hd : d ∣ N) (hb : 1 < d) : ∃ q, atBox l a d = some q := by
  cases he : atBox l a d with
  | none =>
    have hh : atBox l a 1 = none := encode_one _ _ _
    have := same h hl a hd (one_dvd N) (by rw [he,hh])
    omega
  | some q => exact ⟨q,rfl⟩

theorem all_encoded (h : ¬ 2 ∣ N) {H : ℕ → ℕ} (hh : ∀ p : ℕ, d.factorization p ≤ H p) (hd : d ∣ N) (a : ℕ → ℕ) (l : List Gate)
    (good : Unlimited.Valid l) (b : Box ℕ) (hb : atBox l a d = some b) :
    Lawful (uniform N (nz h)) H l b := by
  induction l generalizing b with
  | nil => simp [atBox,stepsOf,encode] at hb
  | cons g l ih =>
    have hp := good _ List.mem_cons_self
    have h0 := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (nz h))).ne'
    let p := g.p
    let e := d.factorization p
    have hpow : p^e ∣ d := by
      by_cases ht : p.Prime
      · exact (ht.pow_dvd_iff_le_factorization h0).mpr (le_refl _)
      · simp [e,Nat.factorization_eq_zero_of_not_prime _ ht]
    have hv : 0<p := lt_trans (by decide) hp.1
    have law := Joint.prob (a:=a d) (nz h) (le_refl p) hv (hpow.trans hd)
    have cap : e ≤ H p := hh p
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

noncomputable def availableDivisors (N : ℕ) :=
  N.divisors.toList.filter (fun d => decide (1<d))

theorem divisor_iff : d ∈ availableDivisors N ↔ (d ∣ N ∧ N ≠ 0) ∧ 1 < d := by
  simp only [availableDivisors,List.mem_filter,Finset.mem_toList,Nat.mem_divisors,decide_eq_true_eq]

theorem get_placed (h : ¬ 2 ∣ N) (hl : Fits N 2 l) (a : ℕ → ℕ)
    (hd : d ∈ availableDivisors N) : atBox l a d = some (placed l a d) := by
  obtain ⟨⟨ht,_⟩,hm⟩ := divisor_iff.mp hd
  obtain ⟨b,hb⟩ := not_empty h hl a ht hm
  simp [placed,hb]

theorem key_of (h : ¬ 2 ∣ N) (hl : Fits N 2 l) (a : ℕ → ℕ) (hd : d ∈ availableDivisors N) :
    (placed l a d).key = code (atBox l a d) := by rw [get_placed h hl a hd];rfl

noncomputable def family (N : ℕ) (l : List Gate) (a : ℕ → ℕ) :=
  (availableDivisors N).map (placed l a)

theorem many_boxes (h : ¬ 2 ∣ N) (hl : Fits N 2 l) (a : ℕ → ℕ)
    (hc : CoversPeriod N a) :
    Covers (family N l a) l.length := by
  intro vs hv
  obtain ⟨y,rfl⟩ := values_of_list (stepsOf l) Step.p
    (by rw [coordinate];exact hl.unique) vs (by simpa [stepsOf] using hv)
  obtain ⟨x,hx⟩ := crt N y
  obtain ⟨d,hm,hd,ha⟩ := hc x
  have hd' : d ∈ availableDivisors N := divisor_iff.mpr ⟨⟨hd,(nz h)⟩,hm⟩
  exact ⟨placed l a d,List.mem_map.mpr ⟨d,hd',rfl⟩,
    in_box a y (agree _ _ _ _ (nz h) hd y hx ha) _ _ (get_placed h hl a hd')⟩

theorem required {H : ℕ → ℕ} (h : ¬ 2 ∣ N) (hl : Fits N 2 l)
    (hh : ∀ d, d ∣ N → ∀ p, d.factorization p ≤ H p)
    (a : ℕ → ℕ) (hc : CoversPeriod N a) :
    1 ≤ estimate H l (flat 1) := by
  have hd : ((family N l a).map Box.key).Nodup := by
    rw [family,List.map_map]
    apply List.Nodup.map_on _ (List.Nodup.sublist List.filter_sublist N.divisors.nodup_toList)
    intro d hd m hm he
    change d ∈ availableDivisors N at hd
    change m ∈ availableDivisors N at hm
    simp only [Function.comp_apply,key_of h hl a hd,key_of h hl a hm] at he
    exact same h hl a (divisor_iff.mp hd).1.1 (divisor_iff.mp hm).1.1 he
  apply le_trans _ ((estimate_good H hl.valid).inc _ _ (content_flat _ hd))
  apply Wide.forces H (uniform N (nz h)) _ hl.valid _ _ (many_boxes h hl a hc)
  intro b hb
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
  have ht := (divisor_iff.mp hd).1.1
  exact all_encoded h (hh d ht) ht a _ hl.valid _ (get_placed h hl a hd)

end Odd45.Wide
