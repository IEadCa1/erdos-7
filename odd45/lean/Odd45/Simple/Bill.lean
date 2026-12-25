module

public import Odd45.Simple.Tree

@[expose] public section
set_option autoImplicit false
namespace Odd45.Small

/- Each deep label has its own nonnegative ticket. Do not take a
   pointwise maximum over labels before averaging across the grid. -/
def ticket (i : Word) (P : Price) (n : Nat) (scalar : Rat) (h : 0 ≤ scalar) : Ticket :=
  ⟨i,P.mul scalar h n⟩

def late (l : List Atom) (i : Word) (k : Nat) (u : Rat) (hu : 0 ≤ u) : Bill :=
  l.map fun a => ticket (a.index::i) (Price.hinge k) 1 (u*a.wt) (Rat.mul_nonneg hu a.ok)

def lateCost (l : List Atom) (i : Word) (k : Nat) (X : Counts) :=
  total (fun a => a.wt* ((X (a.index::i)-k:Nat):Rat)) l

theorem late_due (l : List Atom) (i : Word) (k : Nat) (u : Rat) (hu : 0 ≤ u)
    (X : Counts) : due (late l i k u hu) X = u*lateCost l i k X := by
  induction l with
  | nil => simp [due,late,lateCost,total] <;> grind
  | cons a l ih =>
    change u*a.wt*(((1*X (a.index::i)-k:Nat):Rat)) + due (late l i k u hu) X =
      u * (a.wt*((X (a.index::i)-k:Nat):Rat)+lateCost l i k X)
    rw [Nat.one_mul,ih]
    grind

theorem late_lips (l : List Atom) (i : Word) (k : Nat) (u : Rat) (hu : 0 ≤ u) :
    lips (late l i k u hu) = u * total Atom.wt l := by
  induction l with
  | nil => simp [lips,late,total] <;> grind
  | cons a l ih =>
    change (u*a.wt)*(↑(1:Nat):Rat)*1 + lips (late l i k u hu) =
      u*(a.wt+total Atom.wt l)
    rw [ih]
    grind

theorem late_diag (l : List Atom) (i : Word) (k x : Nat) :
    lateCost l i k (fun _ => x) = total Atom.wt l * ((x-k:Nat):Rat) := by
  unfold lateCost
  induction l with
  | nil => simp [total] <;> grind
  | cons _ _ ih => simp only [total];grind

theorem late_linear (l : List Atom) (i : Word) (X : Counts) :
    lateCost l i 0 X = tailLoad l X i := by
  simp [lateCost,tailLoad]

theorem late_pure (l : List Atom) (i : Word) (k : Nat) (X : Counts) :
    tailLoad l X i ≤ lateCost l i k X + (k:Rat) * total Atom.wt l := by
  induction l with
  | nil => simp [tailLoad,lateCost,total] <;> grind
  | cons a l ih =>
    have h : (X (a.index::i) : Rat) ≤ ((X (a.index::i)-k:Nat):Rat) + k := by
      rw [← Rat.natCast_add]
      apply cast_mono
      omega
    have hh := Rat.mul_le_mul_of_nonneg_left h a.ok
    simp only [tailLoad,lateCost,total] at *
    grind

def purePrice (s : Step) (l : List Atom) (W : Nat) : Bill :=
  ticket [1] (Price.hinge s.k) 1 (6*(W:Rat)*s.a)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg) ::
  ticket [2] (Price.hinge s.k) 1 (6*(W:Rat)*s.b)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg) ::
  late l [] s.k (6*(W:Rat)) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)

def pureCost (s : Step) (l : List Atom) (X : Counts) :=
  (s.a:Rat)*((X [1]-s.k:Nat):Rat) + (s.b:Rat)*((X [2]-s.k:Nat):Rat) + lateCost l [] s.k X

theorem pure_due (s : Step) (l : List Atom) (W : Nat) (X : Counts) :
    due (purePrice s l W) X = 6*(W:Rat) * pureCost s l X := by
  have h := late_due l [] s.k (6*(W:Rat)) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) X
  unfold purePrice pureCost
  simp only [due,total] at h ⊢
  rw [h]
  simp only [pay,ticket,Price.mul,Price.hinge,Nat.one_mul]
  grind

theorem pure_nonneg (s : Step) (l : List Atom) (X : Counts) : 0 ≤ pureCost s l X := by
  have h : 0 ≤ lateCost l [] s.k X := by
    apply total_nonnegative
    intro a _
    exact Rat.mul_nonneg a.ok Rat.natCast_nonneg
  exact Rat.add_nonneg (Rat.add_nonneg
    (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
    (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)) h

theorem pure_diag (s : Step) (l : Deep) (W x : Nat) :
    diag (purePrice s l.atoms W) x ≤ 6*(W:Rat)*s.mass*((x-s.k:Nat):Rat) := by
  unfold diag
  rw [pure_due]
  unfold pureCost
  rw [late_diag,s.mass_eq]
  apply Rat.le_trans _ (Rat.le_refl (a:=6*(W:Rat)*((s.a:Rat)+s.b+1)*((x-s.k:Nat):Rat)))
  rw [Rat.mul_assoc (6*(W:Rat))]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
  have h := Rat.mul_le_mul_of_nonneg_right l.cap (Rat.natCast_nonneg (a:=x-s.k))
  grind

theorem pure_lips (s : Step) (l : Deep) (W : Nat) :
    lips (purePrice s l.atoms W) ≤ 6*(W:Rat)*s.mass := by
  have h := late_lips l.atoms [] s.k (6*(W:Rat)) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
  have hn := Rat.mul_le_mul_of_nonneg_left l.cap (Rat.mul_nonneg (show (0:Rat) ≤ 6 by decide)
    (Rat.natCast_nonneg (a:=W)))
  unfold purePrice
  simp only [lips,total] at h ⊢
  rw [h,s.mass_eq]
  simp only [ticket,Price.mul,Price.hinge]
  grind

theorem pure_loss {Ω : Type} {μ : Mean Ω} {s : Step} {d : Deep} {X : Counts} {B : Ω → Bool}
    (h : Pure μ s d.atoms X B) :
    (s.d : Rat) ≤ (s.c:Rat)*(1-μ.E (bad B)) + pureCost s d.atoms X := by
  have hs (y : Nat) : (y:Rat) ≤ ((y-s.k:Nat):Rat)+s.k := by
    rw [← Rat.natCast_add];apply cast_mono;omega
  have h1 := Rat.mul_le_mul_of_nonneg_left (hs (X [1])) (Rat.natCast_nonneg (a:=s.a))
  have h2 := Rat.mul_le_mul_of_nonneg_left (hs (X [2])) (Rat.natCast_nonneg (a:=s.b))
  have h3 := late_pure d.atoms [] s.k X
  have h4 := Rat.mul_le_mul_of_nonneg_left d.cap (Rat.natCast_nonneg (a:=s.k))
  have h5 := s.c_eq
  rw [s.mass_eq] at h5
  unfold Pure at h
  unfold pureCost
  grind
end Odd45.Small
