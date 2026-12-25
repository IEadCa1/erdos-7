module

public import Odd45.Joint.Cut

@[expose] public section
set_option autoImplicit false
namespace Odd45.Joint
open Odd45.Small

variable {Ω : Type} {p c : ℚ} {μ : Mean Ω} {H : ℕ} {F : Counts → ℚ}

theorem plus_assoc (X Y Z : Counts) : plus X (plus Y Z) = plus (plus X Y) Z := by
  funext i;exact (Nat.add_assoc _ _ _).symm

theorem plus_zero (X : Counts) : plus X (flat 0) = X := by
  funext i;exact Nat.add_zero _

theorem one_increment (hf : Good F) (Y : Ω → Counts) (V D : Counts) (E : Ω → Bool)
    (hsub : ∀ w, ordered (Y w) V) (q : ℚ) (h : μ.E (bad E) ≤ q) :
    μ.E (fun w => F (if E w then plus (Y w) D else Y w)) ≤
      μ.E (fun w => F (Y w)) + q*(F (plus V D) - F V) := by
  have hx : ∀ w, F (if E w then plus (Y w) D else Y w) ≤
      F (Y w) + (F (plus V D) - F V) * bad E w := by
    intro w
    have hs := hf.diff (Y w) V D (hsub w)
    cases he : E w <;> simp only [bad,he,ite_true,Bool.false_eq_true,ite_false] <;> linarith
  have hu := μ.mono hx
  rw [μ.add,μ.scale] at hu
  have h0 := sub_nonneg.mpr (hf.inc _ _ (always V D))
  have hw := mul_le_mul_of_nonneg_right h h0
  linarith

theorem layer_bound (hf : Good F) (h : ℕ) (Y : Ω → Counts) (V : Counts)
    (hsub : ∀ w, ordered (Y w) V) (l : List (Box Ω))
    (good : ∀ q ∈ l, Local p H μ q) :
    μ.E (fun w => F (plus (Y w) (here h w l))) ≤
        μ.E (fun w => F (Y w)) + (F (plus V (fullAt h l)) - F V)/p^h := by
  induction l with
  | nil =>
    simp [here,fullAt,masks,plus_zero]
  | cons q l ih =>
    rw [List.forall_mem_cons] at good
    have ih' := ih good.2
    by_cases he : depth q=h
    · have ht : ∀ w, ordered (plus (Y w) (here h w l)) (plus V (fullAt h l)) := by
        intro w i
        have h1 : ordered (here h w l) (fullAt h l) :=
          masks_mono _ _ _ (fun _ _ h => h.1)
        exact Nat.add_le_add (hsub w i) (h1 i)
      have hb := good.1.bound
      rw [he] at hb
      have add := one_increment hf (fun w => plus (Y w) (here h w l))
        (plus V (fullAt h l)) (unity (tailKey q)) (event q) ht _ hb
      have f : fullAt h (q::l) = plus (fullAt h l) (unity (tailKey q)) := by
        simp [fullAt,masks,he]
      have g (w) : plus (Y w) (here h w (q::l)) =
          if event q w then plus (plus (Y w) (here h w l)) (unity (tailKey q))
          else plus (Y w) (here h w l) := by
        unfold here
        rw [masks]
        by_cases hd : event q w = true <;> simp [he,hd,plus_assoc]
      simp only [g,f,plus_assoc]
      simp only [div_eq_mul_inv] at add ih' ⊢
      linarith
    · have f : fullAt h (q::l) = fullAt h l := by simp [fullAt,masks,he]
      have g (w) : here h w (q::l) = here h w l := by simp [here,masks,he]
      simpa only [g,f] using ih'

theorem projected (hp : 1 < p) (hf : Good F) (l : List (Box Ω))
    (good : ∀ q ∈ l, Local p H μ q) (n : ℕ) :
    μ.E (fun w => F (reached n w l)) ≤ mix p n (sampled F (content l)) := by
  induction n with
  | zero =>
    rw [show (fun w => F (reached 0 w l)) =
      (fun _ => F (sectionAt (content l) 0)) by funext i;rw [none_active l good i]]
    exact (μ.const _).le
  | succ n ih =>
    have hs := layer_bound hf (n+1) (fun w => reached n w l)
      (sectionAt (content l) n) (dominated l n) l good
    have he : sectionAt (content l) (n+1) =
        plus (sectionAt (content l) n) (fullAt (n+1) l) := by
      funext i
      simp only [sectionAt,plus,full_eq]
    rw [mix_succ hp]
    simp only [through_live, sampled,he]
    exact le_trans hs (by linarith)

theorem risk_ge_zero (hp : 1<p) (X : Counts) (h : ℕ) : 0 ≤ risk p X h := by
  have hp0 : 0 < p := by linarith
  induction h with
  | zero => exact le_rfl
  | succ j ih => rw [risk];exact add_nonneg ih (by positivity)

theorem risk_single (hp : 1<p) (h e : ℕ) (he : 0 < e) (le : e ≤ h) :
    1/p^e ≤ risk p (unity [e]) h := by
  have hp0 : 0 < p := by linarith
  induction h with
  | zero => omega
  | succ n ih =>
    rw [risk]
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · subst e
      have ht := risk_ge_zero hp (unity [n+1]) n
      simp [unity] at *
      linarith
    · exact le_add_of_le_of_nonneg (ih (by omega)) (by positivity)

theorem pure_union (hp : 1 < p) (l : List (Box Ω))
    (good : ∀ q ∈ l, Local p H μ q) :
    μ.E (bad (localHit l)) ≤ risk p (content l) H := by
  induction l with
  | nil =>
    have h := risk_ge_zero hp (content ([]:List (Box Ω))) H
    rw [show bad (localHit ([]:List (Box Ω))) = fun _ => 0 by rfl,μ.const]
    exact h
  | cons q l ih =>
    rw [List.forall_mem_cons] at good
    have h1 : μ.E (bad q.done) ≤ risk p (unity q.key) H := by
      cases q with
      | last e b =>
        have u := good.1
        exact le_trans u.bound (risk_single hp H e (u.final rfl) u.cap)
      | more e b r =>
        change μ.E (fun _ => 0) ≤ _
        rw [μ.const]
        exact risk_ge_zero hp _ _
    have hu : ∀ w, bad (localHit (q::l)) w ≤ bad q.done w + bad (localHit l) w := by
      intro w
      cases hx : q.done w <;> cases hy : localHit l w <;> simp [localHit,bad,hx,hy]
    have hh := μ.mono hu
    rw [μ.add] at hh
    change μ.E (bad (localHit (q::l))) ≤ risk p (plus (unity q.key) (content l)) H
    rw [risk_add]
    exact hh.trans (add_le_add h1 (ih good.2))

theorem pullback (hp : 1<p) (hc : 0 ≤ c) (hf : Good F) (l : List (Box Ω))
    (good : ∀ q ∈ l, Local p H μ q)
    (hcov : ∀ w, localHit l w = false → 1 ≤ F (content (forward w l))) :
    1 ≤ operator p c H F (content l) := by
  let z := sampled F (content l) 0
  have hu : ∀ w, 1-(1-z)*bad (localHit l) w ≤ F (reached H w l) := by
    intro w
    cases he : localHit l w with
    | false =>
      have ho := hf.inc _ _ (after_hit l w H (fun q hq => (good q hq).cap))
      simpa [bad,he] using (le_trans (hcov w he) ho)
    | true =>
      have ho : z ≤ F (reached H w l) := hf.inc _ _ (stage_base l w good)
      simpa [bad,he] using ho
  have he := (μ.mono hu).trans (projected hp hf l good H)
  rw [μ.sub,μ.const,μ.scale] at he
  have hz : 0 ≤ z := hf.pos _
  apply Stage.necessary (by decide) (bonus_nonneg hp hc H hf (content l)) (by
    change 1-z ≤ 1; linarith)
  intro hyp
  change z < 1 at hyp
  have hh := mul_le_mul_of_nonneg_left (pure_union hp l good) (sub_nonneg.mpr hyp.le)
  have hw : (1-risk p (content l) H)*(1-z) ≤ mix p H (sampled F (content l)) - z := by linarith
  have h0 := mul_le_mul_of_nonneg_left hw hc
  change (1+(c*(1-risk p (content l) H)-1))*(1-z) ≤
     c*(mix p H (sampled F (content l)) - z)
  linarith

end Odd45.Joint
