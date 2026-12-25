module

public import Odd45.Wide.AverageTest
public import Odd45.Unlimited.StrictCore

@[expose] public section

set_option autoImplicit false
namespace Odd45.Gap
open Odd45.Small Odd45.Joint Odd45.Unlimited Odd45.Wide Finset

variable {N d m : ℕ} {l : List Gate}

def idAt (l : List Gate) (a : ℕ → ℕ) (d : ℕ) : Slot := (tag d,code (atBox l a d))

theorem residualLarge (N : ℕ) (h : Profile N) (p : ℕ) (hp : p ∈ residual N) :
    5<p := by
  obtain ⟨hu,hx⟩ := mem_sdiff.mp hp
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hu
  have ht := prime.two_le
  have hs : p≠2 := fun he => h.odd (he ▸ dvd)
  have h4 : p≠4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ prime)
  simp only [mem_insert,mem_singleton,not_or] at hx
  omega

theorem slot_same (h : Profile N) (hl : Fits N 5 l) (a : ℕ → ℕ)
    (hd : d ∣ N) (hm : m ∣ N) (he : idAt l a d = idAt l a m) : d=m := by
  have h0 : tag d = tag m := congrArg Prod.fst he
  have h1 : code (atBox l a d) = code (atBox l a m) := congrArg Prod.snd he
  have pd := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h.nonzero)).ne'
  have pm := (Nat.pos_of_dvd_of_pos hm (Nat.pos_of_ne_zero h.nonzero)).ne'
  apply Nat.factorization_inj (show d ∈ {x : ℕ | x ≠ 0} from pd)
    (show m ∈ {x : ℕ | x ≠ 0} from pm)
  apply Finsupp.ext
  intro p
  have hd0 := h.caps hd
  have hm0 := h.caps hm
  unfold tag at h0
  by_cases h3 : p=3
  · subst p;omega
  by_cases h5 : p=5
  · subst p;omega
  by_cases hp : p ∈ residual N
  · have hx := hl.uses p (mem_sdiff.mp hp).1 (residualLarge _ h _ hp)
    rw [← coordinate] at hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact recover (stepsOf l) h1 u hu
  · rw [off_support hd _ h3 h5 h.nonzero hp,off_support hm _ h3 h5 h.nonzero hp]

noncomputable def activeNumbers (N : ℕ) (l : List Gate) (a : ℕ → ℕ) : List ℕ :=
  N.divisors.toList.filter (fun d => (atBox l a d).isSome)

theorem active_iff (a : ℕ → ℕ) :
    d ∈ activeNumbers N l a ↔ (d ∣ N ∧ N ≠ 0) ∧ ∃ b, atBox l a d = some b := by
  simp only [activeNumbers,List.mem_filter,Finset.mem_toList,Nat.mem_divisors,
    Option.isSome_iff_exists]

def tagged (l : List Gate) (a : ℕ → ℕ) (d : ℕ) : Tagged ℕ := (tag d,placed l a d)

theorem tagged_id (a : ℕ → ℕ) (he : d ∈ activeNumbers N l a) :
    idx (tagged l a d) = idAt l a d := by
  obtain ⟨b,hb⟩ := ((active_iff a).mp he).2
  simp only [tagged,placed,idAt,idx,hb,Option.getD_some,Small.code]

noncomputable def items (N : ℕ) (l : List Gate) (a : ℕ → ℕ) :=
  (activeNumbers N l a).map (tagged l a)

theorem unique (h : Profile N) (hl : Fits N 5 l) (a : ℕ → ℕ) :
    ((items N l a).map idx).Nodup := by
  rw [items,List.map_map]
  have hu : (activeNumbers N l a).Nodup := List.Nodup.sublist List.filter_sublist N.divisors.nodup_toList
  apply List.Nodup.map_on _ hu
  intro d hd n hn eq
  simp only [Function.comp_apply,tagged_id a hd,tagged_id a hn] at eq
  exact slot_same h hl a ((active_iff a).mp hd).1.1 ((active_iff a).mp hn).1.1 eq

noncomputable def marks (N : ℕ) (l : List Gate) (a : ℕ → ℕ) : Marks :=
  fun q => a (Function.invFunOn (idAt l a) {m | m ∣ N} q)

theorem lookup (h : Profile N) (hl : Fits N 5 l) (a : ℕ → ℕ)
    (hd : d ∣ N) : marks N l a (idAt l a d) = a d := by
  have hi : Set.InjOn (idAt l a) {m | m ∣ N} := fun _ hd _ hm => slot_same h hl a hd hm
  exact congrArg a (hi.leftInvOn_invFunOn hd)

theorem prefix_covers (h : Profile N) (hl : Fits N 5 l) (a : ℕ → ℕ)
    (hc : CoversPeriod N a) (r c : ℕ) (hr : r<9) (hcol : c<5)
    (vs : List ℕ) (hv : vs.length=l.length) :
    (∃ j, 1 ≤ j ∧ j ≤ 5 ∧ activeAt j (pos (marks N l a) j) r c) ∨
    (∃ q ∈ items N l a, activeAt q.1 (marks N l a (idx q)) r c ∧ q.2.contains vs) := by
  obtain ⟨y,rfl⟩ := values_of_list (stepsOf l) Step.p
    (by rw [coordinate];exact hl.unique) vs (by simpa [stepsOf] using hv)
  obtain ⟨x,hx⟩ := crt N (choices r c y)
  obtain ⟨d,hm,hd,ha⟩ := hc x
  have ha' := agree d N x (a d) h.nonzero hd _ hx ha
  have hsmall := small_classes h hd r c _ hr hcol y ha'
  have hmark := lookup h hl a hd
  cases he : atBox l a d with
  | none =>
    have h1 : 1 ≤ tag d := by
      by_contra hn
      have ht : atBox l a 1 = none := encode_one _ _ _
      have eq : idAt l a d = idAt l a 1 := by
        rw [idAt,idAt,he,ht,show tag d=0 by omega,show tag 1=0 by simp [tag]]
      have := slot_same h hl a hd (one_dvd N) eq
      omega
    left
    simp only [idAt,he,Small.code] at hmark
    exact ⟨tag d,h1,h.tag_le hd,by unfold pos;rwa [hmark]⟩
  | some b =>
    right
    have ht : d ∈ activeNumbers N l a := (active_iff a).mpr ⟨⟨hd,h.nonzero⟩,b,he⟩
    refine ⟨tagged l a d,List.mem_map.mpr ⟨d,ht,rfl⟩,?_,?_⟩
    · rw [tagged_id a ht,hmark]
      exact hsmall
    · simp only [tagged,placed,he,Option.getD_some]
      have eq : (stepsOf l).map (fun s => choices r c y s.p) =
                (stepsOf l).map (fun s => y s.p) := by
        apply List.map_congr_left
        intro s hs
        have hw : s.p ∈ l.map Gate.p := by
          rw [← coordinate]
          exact List.mem_map.mpr ⟨s,hs,rfl⟩
        have h5 := hl.above _ hw
        simp [choices,show s.p≠3 by omega,show s.p≠5 by omega]
      rw [← eq]
      exact in_box a _ ha' _ _ he

theorem gap_contradiction {T : Wide.Data} (h : Profile N) (a : ℕ → ℕ)
    (hc : CoversPeriod N a) (hv : FitsData N 5 T) (hcst : denies T=true) : False := by
  obtain ⟨l,hl,hctrl⟩ := hv
  let L := items N l a
  let m := marks N l a
  obtain ⟨u⟩ := choose_layout (pos m)
  let I := (L.map (fun q => q.2.key)).eraseDups
  have tags : ∀ q ∈ L, q.1 ≤ 5 := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
    exact h.tag_le ((active_iff a).mp hd).1.1
  apply denies_any (charge_good N hl.valid) hctrl hcst _ _ u.listed _ (on_grid m u L tags (unique h hl a))
    I List.nodup_eraseDups
  · intro p _ j hj
    apply content_support
    intro b hb he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    apply hj
    exact List.mem_eraseDups.mpr (List.mem_map.mpr
      ⟨q, ((live_iff _ _ _ _ _).mp hq).1,he⟩)
  · intro p hp
    apply Unlimited.forces N (uniform N h.nonzero) _ hl.valid
    · intro b hb
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ((live_iff _ _ _ _ _).mp hq).1
      obtain ⟨⟨hm,_⟩,b,hb⟩ := (active_iff a).mp hd
      simp only [tagged,placed,hb,Option.getD_some]
      exact all_encoded h hm a l hl.valid b hb
    · intro vs hv
      obtain ⟨r,c⟩ := u.axis p hp
      rcases prefix_covers h hl a hc _ _ r c vs hv with ⟨j,hj,h5,hs⟩ | ⟨q,hq,hs,hx⟩
      · exact (u.good p hp j hj h5 hs).elim
      · exact ⟨q.2,List.mem_map.mpr ⟨q,(live_iff _ _ _ _ _).mpr ⟨hq,hs⟩,rfl⟩,hx⟩

end Odd45.Gap
