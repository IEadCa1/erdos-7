module

public import Odd45.Joint.Averages

@[expose] public section
set_option autoImplicit false
namespace Odd45.Joint
open Odd45.Small

def sampled (F : Counts → ℚ) (X : Counts) (v : ℕ) := F (sectionAt X v)

def bonus (F : Counts → ℚ) (p c : ℚ) (h : ℕ) (X : Counts) :=
  c*(mix p h (sampled F X) - sampled F X 0)

def loadArg (p c : ℚ) (h : ℕ) (X : Counts) :=
  c*(1-risk p X h)-1

def operator (p c : ℚ) (h : ℕ) (F : Counts → ℚ) (X : Counts) :=
  Stage.val 1 (loadArg p c h X) (sampled F X 0) (bonus F p c h X)

structure Good (F : Counts → ℚ) : Prop extends Dcx F where
  pos : ∀ X, 0 ≤ F X

variable {p c : ℚ} {F : Counts → ℚ}

theorem bonus_nonneg (hp : 1<p) (hc : 0 ≤ c) (h : ℕ)
    (hf : Good F) (X : Counts) : 0 ≤ bonus F p c h X := by
  apply mul_nonneg hc
  apply sub_nonneg.mpr
  exact mix_ge hp h (fun j _ => hf.inc _ _ (sec_base X j))

theorem bonus_mono (hp : 1<p) (hc : 0 ≤ c) (h : ℕ) (hf : Good F)
    (X Y : Counts) (hxy : ordered X Y) : bonus F p c h X ≤ bonus F p c h Y := by
  let Z : Counts := fun i => Y i - X i
  have he : Y = plus X Z := by funext i; exact (Nat.add_sub_of_le (hxy i)).symm
  rw [he]
  let a := sampled F (plus X Z) 0 - sampled F X 0
  have h1 : ∀ j ≤ h, sampled F X j + a ≤ sampled F (plus X Z) j := by
    intro j _
    have hd := hf.diff _ _ (sectionAt Z 0) (sec_base X j)
    have hu := hf.inc (plus (sectionAt X j) (sectionAt Z 0))
      (plus (sectionAt X j) (sectionAt Z j))
      (fun i => Nat.add_le_add_left (sec_base Z j i) _)
    unfold a sampled
    rw [sec_add,sec_add]
    linarith
  have hh := mix_mono hp h h1
  rw [mix_add h (sampled F X) (fun _ => a),mix_const hp] at hh
  apply mul_le_mul_of_nonneg_left _ hc
  unfold a at hh
  linarith

theorem load_anti (hp : 1<p) (hc : 0 ≤ c) (h : ℕ) {X Y : Counts} (hxy : ordered X Y) :
    loadArg p c h Y ≤ loadArg p c h X := by
  have hw := mul_le_mul_of_nonneg_left (risk_mono hp h hxy) hc
  unfold loadArg
  linarith

theorem sample_square (hf : Good F) (X Y Z : Counts) (i : ℕ) :
    sampled F (plus X Y) i + sampled F (plus X Z) i ≤
      sampled F X i + sampled F (plus (plus X Y) Z) i := by
  have hb : ordered (sectionAt X i) (sectionAt (plus X Y) i) :=
    sec_mono i (fun j => Nat.le_add_right _ _)
  have hd := hf.diff _ _ (sectionAt Z i) hb
  unfold sampled
  rw [sec_add X Z,sec_add (plus X Y) Z]
  linarith

theorem top_square (hp : 1<p) (hc : 0 ≤ c) (hcap : c ≤ p)
    (h : ℕ) (hf : Good F) (X Y Z : Counts) :
    sampled F (plus X Y) 0 + bonus F p c h (plus X Y) +
    sampled F (plus X Z) 0 + bonus F p c h (plus X Z) ≤
    sampled F X 0 + bonus F p c h X +
    sampled F (plus (plus X Y) Z) 0 + bonus F p c h (plus (plus X Y) Z) := by
  have h0 := sample_square hf X Y Z 0
  cases h with
  | zero => simpa [bonus,mix] using h0
  | succ h =>
    let tail := fun T : Counts => mix p h (fun i => sampled F T (i+1))
    have ht : tail (plus X Y) + tail (plus X Z) ≤
        tail X + tail (plus (plus X Y) Z) := by
      unfold tail
      rw [← mix_add,← mix_add]
      exact mix_mono hp h (fun i _ => sample_square hf X Y Z (i+1))
    have hpos : 0<p := by linarith
    have hh : ∀ T, sampled F T 0 + bonus F p c (h+1) T =
        (1-c/p)*sampled F T 0 + (c/p)*tail T := by
      intro T
      unfold bonus tail
      rw [mix]
      field_simp
      ring
    have hn : 0 ≤ 1-c/p := sub_nonneg.mpr ((div_le_one hpos).mpr hcap)
    have ha := mul_le_mul_of_nonneg_left h0 hn
    have hb := mul_le_mul_of_nonneg_left ht (div_nonneg hc hpos.le)
    linarith [hh (plus X Y),hh (plus X Z),hh X,hh (plus (plus X Y) Z)]

theorem good_operator (hp : 1<p) (hc : 0 ≤ c) (hcap : c ≤ p)
    (h : ℕ) (hf : Good F) : Good (operator p c h F) := by
  have R : (0:ℚ) ≤ 1 := by decide
  constructor
  · constructor
    · intro X Y hxy
      exact Stage.increasing R (bonus_nonneg hp hc h hf X) (load_anti hp hc h hxy)
        (hf.inc _ _ (sec_mono 0 hxy)) (bonus_mono hp hc h hf X Y hxy)
    · intro X W Z hX
      let Y : Counts := fun i => W i - X i
      have he : W = plus X Y := by funext i;exact (Nat.add_sub_of_le (hX i)).symm
      rw [he]
      have h1 : ordered X (plus X Y) := fun _ => Nat.le_add_right _ _
      have h2 : ordered X (plus X Z) := fun _ => Nat.le_add_right _ _
      have h3 : ordered (plus X Y) (plus (plus X Y) Z) := fun _ => Nat.le_add_right _ _
      have h4 : ordered (plus X Z) (plus (plus X Y) Z) :=
        fun i => Nat.add_le_add_right (h1 i) _
      have hq : loadArg p c h X + loadArg p c h (plus (plus X Y) Z) =
          loadArg p c h (plus X Y)+loadArg p c h (plus X Z) := by
        simp only [loadArg,risk_add]
        ring
      have ht := Stage.stage_dcx 1 _ _ _ _ _ _ _ _ _ _ _ _ R
        (bonus_nonneg hp hc h hf (plus (plus X Y) Z))
        (load_anti hp hc h h1) (load_anti hp hc h h2) hq
        (bonus_mono hp hc h hf _ _ h1) (bonus_mono hp hc h hf _ _ h2)
        (bonus_mono hp hc h hf _ _ h3) (bonus_mono hp hc h hf _ _ h4)
        (sample_square hf X Y Z 0) (top_square hp hc hcap h hf X Y Z)
      unfold operator
      linarith
  · intro X
    have hval : 0 ≤ Stage.val 1 (loadArg p c h X) 0 0 := by
      simp [Stage.val,Stage.curve]
    exact hval.trans (Stage.increasing R le_rfl le_rfl (hf.pos _) (bonus_nonneg hp hc h hf X))

end Odd45.Joint
