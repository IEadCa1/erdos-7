module

public import Odd45.Simple.Prices

@[expose] public section
set_option autoImplicit false
namespace Odd45.Small

/- p>k+1 in the real applications. The decomposition below makes the
   nonnegative coefficients literal naturals, even for a malformed choice. -/
structure Step where
  p : Nat
  k : Nat
  deriving Repr

namespace Step
def b (s : Step) := s.p - 1
def r (s : Step) := s.b*s.b
def a (s : Step) := s.b+s.r
def m (s : Step) := s.p*s.p*(s.b-s.k)-s.a
def d (s : Step) := s.m+s.a
def mass (s : Step) := s.a+s.b+1
def c (s : Step) := s.d+s.k*s.mass

theorem a_eq (s : Step) : (s.a:Rat)=(s.b:Rat)+s.r := Rat.natCast_add _ _
theorem d_eq (s : Step) : (s.d:Rat)=(s.m:Rat)+s.a := Rat.natCast_add _ _
theorem mass_eq (s : Step) : (s.mass:Rat)=(s.a:Rat)+s.b+1 := by
  unfold mass
  rw [Rat.natCast_add,Rat.natCast_add]
  grind
theorem c_eq (s : Step) : (s.c:Rat)=(s.d:Rat)+(s.k:Rat)*s.mass := by
  unfold c
  rw [Rat.natCast_add,Rat.natCast_mul]
end Step

/- An arbitrary list of labels and coefficients for all depths ≥3.
   The actual weights are (p-1) p^(2-e); their sum is at most 1. -/
structure Atom where
  index : Nat
  wt : Rat
  ok : 0 ≤ wt

structure Deep where
  atoms : List Atom
  cap : total Atom.wt atoms ≤ 1

abbrev Schedule := Step → Deep

def tailLoad (l : List Atom) (X : Counts) (i : Word) :=
  total (fun a => a.wt * (X (a.index::i) : Rat)) l

def bad {Ω : Type} (B : Ω → Bool) (w : Ω) : Rat := if B w then 1 else 0

/- This describes the projected counts of a single future cofactor i.
   The zero column is present on every fibre. Depths 1 and 2 are bounded
   both pointwise and on average. The deeper ones use only their mean. -/
def Column {Ω : Type} (μ : Mean Ω) (s : Step) (l : List Atom)
    (X : Counts) (Y : Ω → Counts) (i : Word) : Prop :=
  ∃ f g h : Ω → Nat,
   (∀ w, Y w i = X (0::i) + f w + g w + h w) ∧
   (∀ w, f w ≤ X (1::i)) ∧ (∀ w, g w ≤ X (2::i)) ∧
   (s.c:Rat) * μ.E (fun w => (f w:Rat)) ≤ (s.a:Rat) * X (1::i) ∧
   (s.c:Rat) * μ.E (fun w => (g w:Rat)) ≤ (s.b:Rat) * X (2::i) ∧
   (s.c:Rat) * μ.E (fun w => (h w:Rat)) ≤ tailLoad l X i

def Pure {Ω : Type} (μ : Mean Ω) (s : Step) (l : List Atom)
    (X : Counts) (B : Ω → Bool) : Prop :=
  (s.c:Rat) * μ.E (bad B) ≤
    (s.a:Rat) * X [1] + (s.b:Rat) * X [2] + tailLoad l X []

/-- A tree of necessary conditions. States need not come from residue
    classes. Any covered product with these budgets gives such a tree. -/
def Tree (τ : Schedule) : List Step → Counts → Prop
  | [], _ => False
  | s::ss, X =>
    ∃ (Ω : Type) (μ : Mean Ω) (B : Ω → Bool) (Y : Ω → Counts),
      Pure μ s (τ s).atoms X B ∧
      (∀ i, Column μ s (τ s).atoms X Y i) ∧
      (∀ w, B w = false → Tree τ ss (Y w))

variable {Ω : Type} {μ : Mean Ω} {s : Step} {l : List Atom}
  {X : Counts} {Y : Ω → Counts}

theorem payment_sign (P : Price) (x k : Nat) :
    0 ≤ (P.f (x+k)-P.f x) / (k:Rat) := by
  by_cases h : k = 0
  · subst k
    rw [Nat.add_zero,show P.f x - P.f x = 0 by grind]
    decide +kernel
  have hp := Rat.natCast_pos.mpr (Nat.zero_lt_of_ne_zero h)
  have hh := Rat.div_mul_cancel (a:=P.f (x+k)-P.f x) (b:=(k:Rat)) (by grind)
  have hmon := P.inc (Nat.le_add_right x k)
  apply Rat.le_of_mul_le_mul_right _ hp
  grind

theorem payment_mul (P : Price) (x k : Nat) :
    (k:Rat)*((P.f (x+k)-P.f x) / (k:Rat)) = P.f (x+k)-P.f x := by
  by_cases h : k = 0
  · subst k; simp <;> grind
  have hp := Rat.natCast_pos.mpr (Nat.zero_lt_of_ne_zero h)
  rw [Rat.mul_comm, Rat.div_mul_cancel (by grind)]

theorem expectation_step (P : Price) (x k : Nat) (f : Ω → Nat)
    (C A : Rat) (hf : C*μ.E (fun w => (f w:Rat)) ≤ A*(k:Rat)) :
    C * (((P.f (x+k)-P.f x)/(k:Rat)) * μ.E (fun w => (f w:Rat))) ≤
      A * (P.f (x+k)-P.f x) := by
  have h := Rat.mul_le_mul_of_nonneg_left hf (payment_sign P x k)
  have he := congrArg (fun y => A*y) (payment_mul P x k)
  grind

theorem column_bound (P : Price) (i : Word) (hc : Column μ s l X Y i) :
    let x := X (0::i)
    let y := X (1::i)
    let z := X (2::i)
    (s.c:Rat) * μ.E (fun w => P.f (Y w i)) ≤
      ((s.c:Rat)-s.a)*P.f x + s.r*P.f (x+y) + s.b*P.f (x+y+z)
        + P.L * tailLoad l X i := by
  intro x y z
  obtain ⟨f,g,h,he,hf,hg,h1,h2,h3⟩ := hc
  let A := (P.f (x+y)-P.f x)/(y:Rat)
  let B := (P.f (x+y+z)-P.f (x+y))/(z:Rat)
  have hs : ∀ w, P.f (Y w i) ≤
      P.f x + A*(f w:Rat) + B*(g w:Rat) + P.L*(h w:Rat) := by
    intro w
    rw [he]
    have u := one_group P.cv x x (f w) y (Nat.le_refl _) (hf w)
    have v := one_group P.cv (x+f w) (x+y) (g w) z (Nat.add_le_add_left (hf w) _) (hg w)
    have b := P.lip (x+f w+g w) (h w)
    change P.f (x+f w+g w+h w) ≤ _
    unfold A B
    grind
  have ht := μ.mono hs
  rw [μ.add,μ.add,μ.add,μ.const,μ.scale,μ.scale,μ.scale] at ht
  have hi := Rat.mul_le_mul_of_nonneg_left ht (Rat.natCast_nonneg (a:=s.c))
  have hA : (s.c:Rat)*(A*μ.E (fun w => (f w:Rat))) ≤
      s.a*(P.f (x+y)-P.f x) := expectation_step P x y f s.c s.a h1
  have hB : (s.c:Rat)*(B*μ.E (fun w => (g w:Rat))) ≤
      s.b*(P.f (x+y+z)-P.f (x+y)) := expectation_step P (x+y) z g s.c s.b h2
  have hT := Rat.mul_le_mul_of_nonneg_left h3 P.pos
  have hex := congrArg (fun v => v*P.f (x+y)) s.a_eq
  grind

end Odd45.Small
