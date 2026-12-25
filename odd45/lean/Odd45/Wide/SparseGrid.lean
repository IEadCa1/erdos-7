module

public import Odd45.Unlimited.Middle

@[expose] public section

set_option autoImplicit false
namespace Odd45.Wide
open Odd45.Small Odd45.Joint Odd45.Unlimited

/- A larger sparse grid. The factors 5 and 7 are interpolated at
   the midpoint of two adjacent even factors. For p at least 170 the
   cubic estimate starts at 4. -/
def nodes : List (ℕ × ℕ) :=
  ((List.range 9).flatMap fun b =>
    (List.range 15).map fun a => (a+15*b,2^a*3^b)).filter fun u => decide (u.2 ≤ 16384)

def present (i x : ℕ) := decide (16384 < x ∨ (i,x) ∈ nodes)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem closes : nodes.all (fun u =>
    present (u.1+1) (2*u.2) && present (u.1+15) (3*u.2) && present (u.1+2) (4*u.2) &&
    present (u.1+16) (6*u.2) && present (u.1+3) (8*u.2)) =
    true := by decide +kernel

structure Data where
  A : ℕ
  C : ℕ
  cells : ℕ

def Data.atNode (T : Data) (i : ℕ) := (T.cells >>> (108*i)) % (2^108)

def Data.get (T : Data) (i x : ℕ) :=
  if 16384 < x then T.A*x + T.C*x^3 else T.atNode i

def Data.leftover (T : Data) (p x j : ℕ) :=
  let t := p-1
  up (T.A*x*(j*t+1)*t^2 +
      T.C*x^3*((j*t)^3+(3*j^2+3*j+1)*t^2+(6*j+6)*t+6)) (t^3)

def midpoint (a b : ℕ) := up (a+b) 2
def weighted (p x y : ℕ) := up ((p-1)*x+y) p

def Data.future (T : Data) (p i x : ℕ) :=
  let y2 := T.get (i+1) (2*x)
  let y3 := T.get (i+15) (3*x)
  let y4 := T.get (i+2) (4*x)
  let y6 := T.get (i+16) (6*x)
  let y8 := T.get (i+3) (8*x)
  let h7 := if p < 7 then
    weighted p (midpoint y6 y8) (weighted p y8 (T.leftover p x 9))
    else T.leftover p x 7
  let h4 := if p < 170 then
    weighted p y4 (weighted p (midpoint y4 y6) (weighted p y6 h7))
    else T.leftover p x 4
  weighted p y2 (weighted p y3 h4)

structure Controls (T : Data) (F : Counts → ℚ) : Prop where
  global : Poly ((T.A:ℚ)/scale) ((T.C:ℚ)/scale) F
  localBound : ∀ i x : ℕ, (i,x) ∈ nodes → F (flat x) ≤ (T.atNode i:ℚ)/scale

variable {F : Counts → ℚ} {T : Data}

theorem Controls.lookup (h : Controls T F) (i x : ℕ) (hv : present i x = true) :
    F (flat x) ≤ (T.get i x:ℚ)/scale := by
  unfold present at hv
  have hyp := of_decide_eq_true hv
  unfold Data.get
  split
  · refine le_trans (h.global x) ?_
    push_cast; exact le_of_eq (by ring)
  · exact h.localBound i x (hyp.resolve_left ‹_›)

theorem Controls.rest (h : Controls T F) {p : ℕ} (hp : 1<p) (n x j : ℕ) :
    mix p n (fun i => F (flat ((i+j)*x))) ≤ (T.leftover p x j:ℚ)/scale := by
  have hw := scale_pos
  have hp' : (1:ℚ)<p := by exact_mod_cast hp
  have h1 : (0:ℚ)<p-1 := by linarith
  apply le_trans (mix_poly hp' (by positivity) (by positivity) h.global _ j x)
  let t := p-1
  have ht : 0<t := by unfold t;omega
  let num := T.A*x*(j*t+1)*t^2+
        T.C*x^3*((j*t)^3+(3*j^2+3*j+1)*t^2+(6*j+6)*t+6)
  have hu := up_ok num (t^3) (by positivity)
  have he : ((num:ℕ):ℚ) ≤ (t:ℚ)^3 * up num (t^3) := by
    rw [Nat.cast_pow] at hu; exact hu
  have ht' : (t:ℚ)=(p:ℚ)-1 := by
    unfold t;rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
  change _ ≤ (up num (t^3):ℚ)/scale
  generalize up num (t^3) = Y at he ⊢
  unfold num at he
  push_cast at he
  rw [ht'] at he
  unfold tailCost m3
  field_simp
  linarith

theorem avg {x y : ℚ} {p X Y : ℕ} (hp : 1<p)
    (hx : x ≤ (X:ℚ)/scale) (hy : y ≤ (Y:ℚ)/scale) :
    (((p:ℚ)-1)*x+y)/p ≤ (up ((p-1)*X+Y) p:ℚ)/scale := by
  have hpos : (1:ℚ)<p := by exact_mod_cast hp
  have h0 := scale_pos
  have h1 : 0<(p:ℚ) := by linarith
  have h2 := up_ok ((p-1)*X+Y) p (by omega)
  have h3 := mul_le_mul_of_nonneg_left hx (show 0 ≤ (p:ℚ)-1 by linarith)
  apply le_trans (div_le_div_of_nonneg_right (add_le_add h3 hy) h1.le)
  apply (div_le_iff₀ h1).mpr
  rw [← mul_div_assoc,← add_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ h0.le
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at h2
  rwa [mul_comm _ (p:ℚ)]

theorem peel (p n i x : ℕ) (F : Counts → ℚ) :
    mix p (n+1) (fun j => F (flat ((j+i)*x))) =
      (((p:ℚ)-1)*F (flat (i*x))+
        mix p n (fun j => F (flat ((j+(i+1))*x))))/p := by
  simp only [mix,Nat.zero_add,add_assoc,add_comm 1 i]

theorem midpoint_ok {v x a b : ℕ} (hf : Good F)
    (ha : F (flat (v*x)) ≤ (a:ℚ)/scale)
    (hb : F (flat ((v+2)*x)) ≤ (b:ℚ)/scale) :
    F (flat ((v+1)*x)) ≤ (midpoint a b:ℚ)/scale := by
  have h1 : ordered (flat (v*x)) (flat ((v+1)*x)) := by
    intro; unfold flat;rw [Nat.succ_mul];omega
  have hh := hf.diff _ _ (flat x) h1
  have hx (i : ℕ) : plus (flat (i*x)) (flat x) = flat ((i+1)*x) := by
    funext j;unfold plus flat;rw [Nat.succ_mul]
  rw [hx,hx] at hh
  have hw := scale_pos
  have u := up_ok (a+b) 2 (by decide)
  rw [Nat.cast_add,Nat.cast_ofNat] at u
  have h2 := div_le_div_of_nonneg_right u hw.le
  unfold midpoint
  simp only [div_eq_mul_inv] at ha hb h2 ⊢
  linarith

set_option maxHeartbeats 1800000 in
theorem Controls.future (h : Controls T F) (hf : Good F) {p : ℕ} (hp : 1<p)
    {i x : ℕ} (hi : (i,x) ∈ nodes) (n : ℕ) :
    mix p (n+8) (child F x) ≤ (T.future p i x:ℚ)/scale := by
  have hs := List.all_eq_true.mp closes (i,x) hi
  simp only [Bool.and_eq_true] at hs
  have p2 := h.lookup _ _ hs.1.1.1.1
  have p3 := h.lookup _ _ hs.1.1.1.2
  have p4 := h.lookup _ _ hs.1.1.2
  have p6 := h.lookup _ _ hs.1.2
  have p8 := h.lookup _ _ hs.2
  have p5 := midpoint_ok (v:=4) hf p4 p6
  have p7 := midpoint_ok (v:=6) hf p6 p8
  unfold Data.future child
  dsimp only
  by_cases hl : p < 170
  · rw [ite_eq_left hl,peel,peel,peel,peel,peel]
    by_cases hh : p<7
    · rw [ite_eq_left hh,peel,peel]
      exact avg hp p2 (avg hp p3 (avg hp p4 (avg hp p5 (avg hp p6
        (avg hp p7 (avg hp p8 (h.rest hp (n+1) x 9)))))))
    · rw [ite_eq_right hh]
      exact avg hp p2 (avg hp p3 (avg hp p4 (avg hp p5 (avg hp p6
        (h.rest hp (n+3) x 7)))))
  · rw [ite_eq_right hl,peel,peel]
    exact avg hp p2 (avg hp p3 (h.rest hp (n+6) x 4))

end Odd45.Wide
