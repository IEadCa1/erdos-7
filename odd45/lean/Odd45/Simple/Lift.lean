module

public import Odd45.Simple.Bill

@[expose] public section
set_option autoImplicit false
namespace Odd45.Small

def copy (t : Ticket) (e n c : Nat) := ticket (e::t.key) t.rate n c Rat.natCast_nonneg

def bundle (s : Step) (l : List Atom) (t : Ticket) : Bill :=
  copy t 0 1 (6*s.m) ::
  copy t 0 2 (3*s.r) :: copy t 1 2 (3*s.r) ::
  copy t 0 3 (2*s.b) :: copy t 1 3 (2*s.b) :: copy t 2 3 (2*s.b) ::
  late l t.key 0 (6*t.rate.L) (Rat.mul_nonneg (by decide) t.rate.pos)

def extend (s : Step) (l : List Atom) : Bill → Bill
  | [] => []
  | t::ts => bundle s l t ++ extend s l ts

def core (X : Counts) : Counts := fun i => X (0::i)

theorem bundle_due (s : Step) (l : List Atom) (t : Ticket) (X : Counts) :
    let x := X (0::t.key)
    let y := X (1::t.key)
    let z := X (2::t.key)
    let f := t.rate.f
    due (bundle s l t) X =
      6*(s.m:Rat)*f x + 3*s.r*(f (2*x)+f (2*y))
      + 2*s.b*(f (3*x)+f (3*y)+f (3*z)) + 6*t.rate.L*tailLoad l X t.key := by
  intro x y z f
  have h := late_due l t.key 0 (6*t.rate.L) (Rat.mul_nonneg (by decide) t.rate.pos) X
  rw [late_linear] at h
  unfold bundle
  simp only [due,total] at h ⊢
  rw [h]
  simp only [pay,copy,ticket,Price.mul,Nat.one_mul]
  unfold x y z f
  grind

theorem bundle_diag (s : Step) (d : Deep) (t : Ticket) (x : Nat) :
    let f := t.rate.f
    diag (bundle s d.atoms t) x ≤
      6*((s.m:Rat)*f x+s.r*f (2*x)+s.b*f (3*x)+(x:Rat)*t.rate.L) := by
  intro f
  unfold diag
  rw [bundle_due]
  have hh := late_diag d.atoms t.key 0 x
  rw [late_linear] at hh
  simp only [Nat.sub_zero] at hh
  rw [hh]
  have h := Rat.mul_le_mul_of_nonneg_right d.cap
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=x)) t.rate.pos)
  unfold f
  grind

theorem bundle_lips (s : Step) (d : Deep) (t : Ticket) :
    lips (bundle s d.atoms t) ≤ 6*((s.d:Rat)+s.mass)*t.rate.L := by
  unfold bundle
  have h := late_lips d.atoms t.key 0 (6*t.rate.L) (Rat.mul_nonneg (by decide) t.rate.pos)
  simp only [lips,total] at h ⊢
  rw [h,s.d_eq,s.mass_eq,s.a_eq]
  simp only [copy,ticket,Price.mul]
  have h2 := Rat.mul_le_mul_of_nonneg_left d.cap t.rate.pos
  grind

theorem extend_diag (s : Step) (d : Deep) (l : Bill) (x : Nat) :
    diag (extend s d.atoms l) x ≤
      6*((s.m:Rat)*diag l x+s.r*diag l (2*x)+s.b*diag l (3*x)+(x:Rat)*lips l) := by
  induction l with
  | nil => simp [extend,diag,due,lips,total] <;> grind
  | cons t ts ih =>
    have h := bundle_diag s d t x
    simp only [diag] at *
    rw [extend,due_append]
    simp only [due,total,lips,pay] at *
    grind

theorem extend_lips (s : Step) (d : Deep) (l : Bill) :
    lips (extend s d.atoms l) ≤ 6*((s.d:Rat)+s.mass)*lips l := by
  induction l with
  | nil => simp [extend,lips,total] <;> grind
  | cons t ts ih =>
    have h := bundle_lips s d t
    rw [extend,lips_append]
    simp only [lips,total] at *
    grind

variable {Ω : Type} {μ : Mean Ω} {s : Step} {l : List Atom}
  {X : Counts} {Y : Ω → Counts}

theorem bundle_floor (s : Step) (l : List Atom) (t : Ticket) (X : Counts) :
    6*(s.d:Rat)*pay (core X) t ≤ due (bundle s l t) X := by
  let x := X (0::t.key)
  let y := X (1::t.key)
  let z := X (2::t.key)
  have h1 := t.rate.inc (show x ≤ x+y by omega)
  have h2 := t.rate.inc (show x ≤ x+y+z by omega)
  have h3 := t.rate.pair x y
  have h4 := t.rate.triple x y z
  have a : 2*t.rate.f x ≤ t.rate.f (2*x)+t.rate.f (2*y) := by grind
  have b : 3*t.rate.f x ≤ t.rate.f (3*x)+t.rate.f (3*y)+t.rate.f (3*z) := by grind
  have ha := Rat.mul_le_mul_of_nonneg_left a (Rat.natCast_nonneg (a:=s.r))
  have hb := Rat.mul_le_mul_of_nonneg_left b (Rat.natCast_nonneg (a:=s.b))
  have hT : 0 ≤ tailLoad l X t.key := by
    apply total_nonnegative
    intro a _
    exact Rat.mul_nonneg a.ok Rat.natCast_nonneg
  have hl := Rat.mul_nonneg t.rate.pos hT
  rw [bundle_due,s.d_eq,s.a_eq]
  change 6*((s.m:Rat)+((s.b:Rat)+s.r))*t.rate.f x ≤
    6*(s.m:Rat)*t.rate.f x + 3*s.r*(t.rate.f (2*x)+t.rate.f (2*y)) +
      2*s.b*(t.rate.f (3*x)+t.rate.f (3*y)+t.rate.f (3*z))+6*t.rate.L*tailLoad l X t.key
  grind

theorem bundle_expect (t : Ticket) (h : Column μ s l X Y t.key) :
    6*(s.c:Rat)*μ.E (fun w => pay (Y w) t) ≤
      due (bundle s l t) X + 6*((s.c:Rat)-s.d)*pay (core X) t := by
  let x := X (0::t.key)
  let y := X (1::t.key)
  let z := X (2::t.key)
  have ha := Rat.mul_le_mul_of_nonneg_left (t.rate.pair x y) (Rat.natCast_nonneg (a:=s.r))
  have hb := Rat.mul_le_mul_of_nonneg_left (t.rate.triple x y z) (Rat.natCast_nonneg (a:=s.b))
  have bh := column_bound t.rate t.key h
  rw [bundle_due,s.d_eq]
  unfold pay core
  unfold x y z at *
  grind

theorem extend_floor (s : Step) (l : List Atom) (b : Bill) (X : Counts) :
    6*(s.d:Rat)*due b (core X) ≤ due (extend s l b) X := by
  induction b with
  | nil => simp [due,extend,total] <;> grind
  | cons t ts ih =>
    have h := bundle_floor s l t X
    rw [extend,due_append]
    simp only [due,total] at *
    grind

theorem extend_expect (b : Bill) (h : ∀ i, Column μ s l X Y i) :
    6*(s.c:Rat)*μ.E (fun w => due b (Y w)) ≤
      due (extend s l b) X + 6*((s.c:Rat)-s.d)*due b (core X) := by
  induction b with
  | nil =>
    simp only [due,total,extend]
    rw [μ.const]
    grind
  | cons t ts ih =>
    have hh := bundle_expect t (h _)
    rw [extend,due_append]
    simp only [due,total] at *
    rw [μ.add]
    grind

theorem core_le (b : Bill) (h : ∀ i, Column μ s l X Y i) (w : Ω) :
    due b (core X) ≤ due b (Y w) := by
  apply total_mono
  intro t _
  apply t.rate.inc
  obtain ⟨_,_,_,he,_⟩ := h t.key
  unfold core
  rw [he]
  omega

end Odd45.Small
