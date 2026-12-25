module

public import Odd45.Unlimited.Entire
public import Odd45.Unlimited.Top

@[expose] public section

set_option autoImplicit false
namespace Odd45.Unlimited
open Odd45.Small Odd45.Joint Finset

variable {N d m : ℕ} {l : List Gate}

theorem in_box (a y : ℕ → ℕ)
    (ha : ∀ p : ℕ, p.Prime → y p ≡ a d [MOD p^(d.factorization p)])
    (l : List Gate) (b : Box ℕ) (he : atBox l a d = some b) :
    b.contains ((stepsOf l).map (fun s => y s.p)) := by
  induction l generalizing b with
  | nil => simp [atBox,encode,stepsOf] at he
  | cons g l ih =>
    let p := g.p
    let e := d.factorization p
    have hmatch : y p ≡ a d [MOD p^e] := by
      by_cases hp : p.Prime
      · exact ha p hp
      · rw [show e=0 by exact Nat.factorization_eq_zero_of_not_prime _ hp,pow_zero]
        exact Nat.modEq_one
    have hh : residue (p^e) (a d) (y p) = true := decide_eq_true hmatch
    change prepend e (residue (p^e) (a d)) (atBox l a d) = some b at he
    cases q : atBox l a d with
    | none =>
      rw [q,prepend] at he
      split at he
      · contradiction
      · injection he with eq;subst b;exact hh
    | some z =>
      rw [q,prepend] at he
      injection he with eq
      subst b
      exact ⟨hh,ih z q⟩

noncomputable def exceptList (N : ℕ) :=
  N.divisors.toList.filter (fun d => decide (1<d ∧ d≠3))

theorem except_iff : d ∈ exceptList N ↔ (d ∣ N ∧ N ≠ 0) ∧ 1 < d ∧ d≠3 := by
  simp only [exceptList,List.mem_filter,Finset.mem_toList,Nat.mem_divisors,decide_eq_true_eq]

def placed (l : List Gate) (a : ℕ → ℕ) (d : ℕ) : Box ℕ :=
  (atBox l a d).getD (.last 1 (fun _ => false))

theorem get_placed (h : Profile N) (hl : Fits N 2 l) (a : ℕ → ℕ)
    (hd : d ∈ exceptList N) : atBox l a d = some (placed l a d) := by
  obtain ⟨⟨ht,_⟩,hm,_⟩ := except_iff.mp hd
  obtain ⟨b,hb⟩ := not_empty h hl a ht hm
  simp [placed,hb]

theorem key_of (h : Profile N) (hl : Fits N 2 l) (a : ℕ → ℕ) (hd : d ∈ exceptList N) :
    (placed l a d).key = code (atBox l a d) := by rw [get_placed h hl a hd];rfl

def CoversExcept3 (N : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, ∃ d : ℕ, 1<d ∧ d≠3 ∧ d ∣ N ∧ x ≡ a d [MOD d]

noncomputable def family (N : ℕ) (l : List Gate) (a : ℕ → ℕ) :=
  (exceptList N).map (placed l a)

theorem many_boxes (h : Profile N) (hl : Fits N 2 l) (a : ℕ → ℕ)
    (hc : CoversExcept3 N a) :
    Covers (family N l a) l.length := by
  intro vs hv
  obtain ⟨y,rfl⟩ := values_of_list (stepsOf l) Step.p
    (by rw [coordinate];exact hl.unique) vs (by simpa [stepsOf] using hv)
  obtain ⟨x,hx⟩ := crt N y
  obtain ⟨d,hm,h3,hd,ha⟩ := hc x
  have hd' : d ∈ exceptList N := except_iff.mpr ⟨⟨hd,h.nonzero⟩,hm,h3⟩
  exact ⟨placed l a d,List.mem_map.mpr ⟨d,hd',rfl⟩,
    in_box a y (agree _ _ _ _ h.nonzero hd y hx ha) _ _ (get_placed h hl a hd')⟩

theorem sparse_content (h : Profile N) (hl : Fits N 2 (g3::l)) (a : ℕ → ℕ) :
    ordered (content (family N (g3::l) a)) omitFirst := by
  have hn : ((family N (g3::l) a).map Box.key).Nodup := by
    rw [family,List.map_map]
    apply List.Nodup.map_on _ (List.Nodup.sublist List.filter_sublist N.divisors.nodup_toList)
    intro d hd m hm he
    change d ∈ exceptList N at hd
    change m ∈ exceptList N at hm
    simp only [Function.comp_apply,key_of h hl a hd,key_of h hl a hm] at he
    exact same h hl a (except_iff.mp hd).1.1 (except_iff.mp hm).1.1 he
  intro i
  unfold omitFirst
  split
  · subst i
    apply le_of_eq
    apply content_support
    intro b hb
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
    rw [key_of h hl a hd]
    exact not_first h rfl hl a (except_iff.mp hd).1.1 (except_iff.mp hd).2.2
  · exact content_flat _ hn i

theorem refusal {T : Data} (H : FitsData N 5 T) (he : score T < 32*unit)
    (h : Profile N) (a : ℕ → ℕ) : ¬ CoversExcept3 N a := by
  intro hc
  obtain ⟨l,hl,hv⟩ := tops H he
  have h1 := (charge_good N hl.valid).inc _ _ (sparse_content h hl a)
  apply (not_le.mpr hv) (le_trans _ h1)
  apply Unlimited.forces N (uniform N h.nonzero) _ hl.valid _ _ (many_boxes h hl a hc)
  intro b hb
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
  exact all_encoded h (except_iff.mp hd).1.1 a _ hl.valid _ (get_placed h hl a hd)

end Odd45.Unlimited
