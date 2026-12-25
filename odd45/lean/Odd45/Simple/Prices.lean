module

public import Odd45.Core.Finite
public import Odd45.Core.Order

@[expose] public section
set_option autoImplicit false

namespace Odd45.Small

theorem cast_mono {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ b :=
  Rat.natCast_le_natCast.mpr h

theorem cast_sub {a b : Nat} (h : b ≤ a) :
    ((a-b : Nat):Rat) = (a:Rat) - b := by
  have hx := Rat.natCast_add b (a-b)
  rw [Nat.add_sub_of_le h] at hx
  grind

theorem times {a b c d : Rat} (h1 : 0 ≤ a) (h2 : a ≤ b) (h3 : 0 ≤ c) (h4 : c ≤ d) :
    a*c ≤ b*d := by
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h4 h1)
    (Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_trans h3 h4))

structure Price where
  f : Nat → Rat
  L : Rat
  zero : f 0 = 0
  inc : ∀ {a b}, a ≤ b → f a ≤ f b
  cv : IsConvex f
  cap : ∀ x, slope f x ≤ L
  pos : 0 ≤ L

namespace Price
variable (P : Price)

theorem nonneg (x : Nat) : 0 ≤ P.f x := by
  rw [← P.zero]
  apply P.inc
  omega

theorem lip (x m : Nat) :
    P.f (x+m) ≤ P.f x + m*P.L := by
  have h := before P.cv x m
  have j := Rat.mul_le_mul_of_nonneg_left (P.cap (x+m)) (Rat.natCast_nonneg (a:=m))
  grind

theorem linear (x : Nat) : P.f x ≤ (x:Rat)*P.L := by
  have h := P.lip 0 x
  rw [P.zero,Nat.zero_add] at h
  grind

theorem tangent (m x : Nat) :
    P.f m + ((x:Rat)-m)*slope P.f m ≤ P.f x := by
  rcases Nat.le_total m x with h | h
  · have hx := after P.cv m (x-m)
    rw [Nat.add_sub_of_le h, cast_sub h] at hx
    grind
  · have hx := before P.cv x (m-x)
    rw [Nat.add_sub_of_le h, cast_sub h] at hx
    grind

theorem pair (x y : Nat) :
    2 * P.f (x+y) ≤ P.f (2*x)+P.f (2*y) := by
  have h1 := P.tangent (x+y) (2*x)
  have h2 := P.tangent (x+y) (2*y)
  grind

theorem triple (x y z : Nat) :
    3 * P.f (x+y+z) ≤ P.f (3*x)+P.f (3*y)+P.f (3*z) := by
  have h1 := P.tangent (x+y+z) (3*x)
  have h2 := P.tangent (x+y+z) (3*y)
  have h3 := P.tangent (x+y+z) (3*z)
  grind

def mul (q : Rat) (hq : 0 ≤ q) (n : Nat) : Price where
  f x := q * P.f (n*x)
  L := q*n*P.L
  zero := by simp [P.zero] <;> grind
  inc := by
    intro a b h
    exact Rat.mul_le_mul_of_nonneg_left (P.inc (Nat.mul_le_mul_left n h)) hq
  cv := by
    intro a b h
    have u := shift P.cv (n*a) (n*b) n (Nat.mul_le_mul_left n h)
    have v := Rat.mul_le_mul_of_nonneg_left u hq
    simp only [slope,Nat.mul_succ]
    grind
  cap := by
    intro x
    have h := Rat.mul_le_mul_of_nonneg_left (P.lip (n*x) n) hq
    simp only [slope,Nat.mul_succ]
    grind
  pos := Rat.mul_nonneg (Rat.mul_nonneg hq Rat.natCast_nonneg) P.pos

theorem ramp_slope (k x : Nat) :
    slope (fun t => ((t-k:Nat):Rat)) x = if k ≤ x then 1 else 0 := by
  simp only [slope]
  by_cases h : k ≤ x
  · have h1 : x+1-k = x-k+1 := by omega
    rw [h1,ite_eq_left h,Rat.natCast_add]
    grind
  · have h1 : x+1-k = 0 := by omega
    have h2 : x-k=0 := by omega
    rw [h1,h2,ite_eq_right h]
    grind

def hinge (k : Nat) : Price where
  f x := ((x-k:Nat):Rat)
  L := 1
  zero := by simp
  inc := by intro a b h; apply cast_mono; omega
  cv := by
    intro x y h
    rw [ramp_slope,ramp_slope]
    split <;> split <;> grind
  cap := by intro x;rw [ramp_slope];split <;> grind
  pos := by decide

end Price

abbrev Word := List Nat
abbrev Counts := Word → Nat

structure Ticket where
  key : Word
  rate : Price

abbrev Bill := List Ticket

def pay (Z : Counts) (t : Ticket) : Rat := t.rate.f (Z t.key)
def due (l : Bill) (Z : Counts) := total (pay Z) l
def lips (l : Bill) := total (fun t => t.rate.L) l
def diag (l : Bill) (x : Nat) := due l (fun _ => x)

theorem total_append {ι : Type} (f : ι → Rat) (l r : List ι) :
    total f (l++r)=total f l + total f r := by
  induction l with
  | nil => simp [total] <;> grind
  | cons i l ih => simp only [List.cons_append,total,ih];grind

theorem due_append (l r : Bill) (Z : Counts) :
    due (l++r) Z = due l Z + due r Z := total_append _ _ _
theorem lips_append (l r : Bill) :
    lips (l++r) = lips l + lips r := total_append _ _ _

theorem due_nonneg (l : Bill) (Z : Counts) : 0 ≤ due l Z :=
  total_nonnegative _ _ (by intro t _;exact t.rate.nonneg _)

theorem diag_linear (l : Bill) (x : Nat) : diag l x ≤ x*lips l := by
  unfold diag due lips
  induction l with
  | nil => simp [total] <;> grind
  | cons t l ih =>
    have h := t.rate.linear x
    simp only [total, pay] at *
    grind

end Odd45.Small
