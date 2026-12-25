module

public import Odd45.Wide.RowProof
public import Odd45.Unlimited.FullCover

@[expose] public section

set_option autoImplicit false
namespace Odd45.Wide
open Odd45.Small Odd45.Joint Odd45.Unlimited

/- Interface between the sparse grid and the six finite pictures.
   The mass at five is zero. The entry at six also works at five. -/
def samples (T : Data) : ℕ → ℕ
 | 1 => T.atNode 0
 | 2 => T.atNode 1
 | 3 => T.atNode 15
 | 4 => T.atNode 2
 | _ => T.atNode 16

def affordable (T : Data) (g q : Grid) :=
  decide ((q.map fun t => t.2 * samples T t.1).sum < mass g * unit)

def denies (T : Data) := pictures.all fun v => affordable T v.1 v.2

theorem sample_upper {T : Data} {F : Counts → ℚ} (a : Good F)
    (h : Controls T F) (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 6) :
    F (flat j) ≤ (samples T j:ℚ)/scale := by
  have hx := h.localBound 16 6 (by decide +kernel)
  interval_cases j
  · exact h.localBound 0 1 (by decide +kernel)
  · exact h.localBound 1 2 (by decide +kernel)
  · exact h.localBound 15 3 (by decide +kernel)
  · exact h.localBound 2 4 (by decide +kernel)
  · exact (a.inc _ _ (show ordered (flat 5) (flat 6) from fun _ => (by decide : (5:ℕ)≤6))).trans hx
  · exact hx

set_option maxHeartbeats 1200000 in
theorem denies_any {F : Counts → ℚ} {T : Data} (hf : Good F) (ht : Controls T F)
    (hcert : denies T=true)
    (g law : Grid) (hg : (g,law) ∈ pictures) (X : ℕ → Counts)
    (hc : Controlled g X) (I : List Word) (hi : I.Nodup)
    (hx : ∀ p ∈ g, ∀ i, i ∉ I → X p.1 i = 0)
    (ha : ∀ p ∈ g, 1 ≤ F (X p.1)) : False := by
  have hl : legal g law=true := List.all_eq_true.mp picture_bounds (g,law) hg
  have hm : affordable T g law=true := List.all_eq_true.mp hcert (g,law) hg
  have h0 : F (flat 0) = 0 := by
    apply le_antisymm _ (hf.pos _)
    simpa using ht.global 0
  have hd := from_masks hl X hc
  let P := prices hf I
  have h1 : ∀ p ∈ g, 1 ≤ due P (X p.1) := by
    intro p hp
    have h6 (i : Word) : X p.1 i ≤ 6 := by
      obtain ⟨v,hv,hu⟩ := hd i
      exact le_trans (hu p hp) (hv.2.1 p hp).2
    have h := full_bill hf hi (X p.1) (hx p hp) h6
    rw [h0,zero_add] at h
    exact (ha p hp).trans h
  have h2 := sum_mono g (fun _ => 1) (fun i => due P (X i)) h1
  rw [sum_const,mul_one] at h2
  have h3 := le_trans h2 (bill_transfer X hd P)
  apply impossible g law 1 unit (diag P) (samples T) (by decide) _ _
    (of_decide_eq_true hm)
  · intro p hp
    obtain ⟨v,hv,_⟩ := hd []
    have h6 := hv.2.2.1 p hp
    have h4 := diag_bill hf hi p.1 h6.2
    rw [h0,zero_add] at h4
    have h5 := le_trans h4 (sample_upper hf ht _ h6.1 h6.2)
    have h6' := (le_div_iff₀ scale_pos).mp h5
    change scale * diag P p.1 ≤ _
    rw [mul_comm,Nat.cast_one,mul_one]
    exact h6'
  · simpa using h3

end Odd45.Wide
