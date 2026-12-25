module

public import Odd45.Unlimited.Middle

@[expose] public section

set_option autoImplicit false
namespace Odd45.Unlimited
open Odd45.Small Odd45.Joint

/- The only explicit multipliers are 2,3,4. Their products form a sparse
   set of 3-smooth integers. At multiplier 5 we use the global moments. -/
def nodes : List (ℕ × ℕ) :=
  ((List.range 8).flatMap fun b =>
    (List.range 13).map fun a => (a+13*b,2^a*3^b)).filter fun u => decide (u.2 ≤ 4096)

def present (i x : ℕ) := decide (4096 < x ∨ (i,x) ∈ nodes)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem closes : nodes.all (fun u =>
    present (u.1+1) (2*u.2) && present (u.1+13) (3*u.2) && present (u.1+2) (4*u.2)) =
    true := by decide +kernel

structure Data where
  A : ℕ
  C : ℕ
  cells : ℕ

def Data.atNode (T : Data) (i : ℕ) := (T.cells >>> (104*i)) % (2^104)

def Data.get (T : Data) (i x : ℕ) :=
  if 4096 < x then T.A*x + T.C*x^3 else T.atNode i

def Data.leftover (T : Data) (p x : ℕ) :=
  let t := p-1
  up (T.A*x*(5*t+1)*t^2 + T.C*x^3*(125*t^3+91*t^2+36*t+6)) (t^3)

def Data.future (T : Data) (p i x : ℕ) :=
  let t := p-1
  let h5 := T.leftover p x
  let h4 := up (t*T.get (i+2) (4*x) + h5) p
  let h3 := up (t*T.get (i+13) (3*x) + h4) p
  up (t*T.get (i+1) (2*x) + h3) p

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

theorem Controls.rest (h : Controls T F) {p : ℕ} (hp : 1<p) (n x : ℕ) :
    mix p n (fun j => F (flat ((j+5)*x))) ≤ (T.leftover p x:ℚ)/scale := by
  have hw := scale_pos
  have hp' : (1:ℚ)<p := by exact_mod_cast hp
  have h1 : (0:ℚ)<p-1 := by linarith
  apply le_trans (mix_poly hp' (by positivity) (by positivity) h.global _ 5 x)
  let t := p-1
  have ht : 0<t := by unfold t;omega
  have hu := up_ok (T.A*x*(5*t+1)*t^2 + T.C*x^3*(125*t^3+91*t^2+36*t+6)) (t^3)
    (by positivity)
  push_cast at hu
  unfold tailCost m3
  rw [Nat.cast_ofNat]
  change _ ≤ (up (T.A*x*(5*t+1)*t^2+T.C*x^3*(125*t^3+91*t^2+36*t+6)) (t^3):ℚ)/scale
  have ht' : (t:ℚ)=(p:ℚ)-1 := by
    unfold t;rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
  rw [ht'] at hu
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

theorem Controls.future (h : Controls T F) {p : ℕ} (hp : 1<p)
    {i x : ℕ} (hi : (i,x) ∈ nodes) (n : ℕ) :
    mix p (n+3) (child F x) ≤ (T.future p i x:ℚ)/scale := by
  have hs := List.all_eq_true.mp closes (i,x) hi
  simp only [Bool.and_eq_true] at hs
  unfold Data.future child
  dsimp only
  rw [peel,peel,peel]
  exact avg hp (h.lookup _ _ hs.1.1) (avg hp (h.lookup _ _ hs.1.2)
    (avg hp (h.lookup _ _ hs.2) (h.rest hp n x)))

end Odd45.Unlimited
