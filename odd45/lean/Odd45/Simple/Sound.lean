module

public import Odd45.Simple.Lift

@[expose] public section
set_option autoImplicit false
namespace Odd45.Small

theorem stage_arithmetic (C D W J T E α : Rat) (hd : 0 ≤ D) (hw : 0 ≤ W)
    (hj : 0 ≤ J) (ht : 0 ≤ T)
    (hm : D ≤ C*(1-α)+T)
    (hf : 6*D*J ≤ E)
    (he : 6*C*(W+(J-W)*α) ≤ E+6*(C-D)*J) :
    6*D*W ≤ 6*W*T+E := by
  rcases @Rat.le_total J W with j | j
  · have h := Rat.mul_le_mul_of_nonneg_right hm (show 0 ≤ W-J by grind)
    have s := Rat.mul_nonneg ht hj
    grind
  · have t := Rat.mul_nonneg hw ht
    have h := Rat.mul_le_mul_of_nonneg_left j hd
    grind

def next (s : Step) (d : Deep) (W : Nat) (P : Bill) :=
  purePrice s d.atoms W ++ extend s d.atoms P

theorem pull {Ω : Type} (μ : Mean Ω) (s : Step) (d : Deep) (X : Counts)
    (B : Ω → Bool) (Y : Ω → Counts) (W : Nat) (P : Bill)
    (hp : Pure μ s d.atoms X B) (hs : ∀ i, Column μ s d.atoms X Y i)
    (hg : ∀ w, B w = false → W ≤ due P (Y w)) :
    ((6*s.d*W:Nat):Rat) ≤ due (next s d W P) X := by
  let J := due P (core X)
  have h : ∀ w, (W:Rat)+(J-W)*bad B w ≤ due P (Y w) := by
    intro w
    have hf : J ≤ due P (Y w) := core_le P hs w
    unfold bad
    by_cases e : B w = false
    · have := hg w e
      rw [e];simp <;> grind
    · have a : B w = true := by cases b : B w <;> grind
      rw [a];simp <;> grind
  have h0 := μ.mono h
  rw [μ.add,μ.const,μ.scale] at h0
  have h1 := Rat.mul_le_mul_of_nonneg_left h0
    (Rat.mul_nonneg (show (0:Rat) ≤ 6 by decide) (Rat.natCast_nonneg (a:=s.c)))
  have h2 := extend_expect P hs
  have h3 := Rat.le_trans h1 h2
  have H := stage_arithmetic _ _ _ _ _ _ _ (Rat.natCast_nonneg (a:=s.d))
    (Rat.natCast_nonneg (a:=W)) (due_nonneg P (core X)) (pure_nonneg s d.atoms X)
    (pure_loss (d:=d) hp) (extend_floor s d.atoms P X) h3
  rw [next,due_append,pure_due]
  grind

def denom : List Step → Nat
  | [] => 1
  | s::ss => 6*s.d*denom ss

def price (τ : Schedule) : List Step → Bill
  | [] => []
  | s::ss => next s (τ s) (denom ss) (price τ ss)

def maxSlope : List Step → Nat
  | [] => 0
  | s::ss => 6*(s.mass*denom ss + (s.d+s.mass)*maxSlope ss)

/-- A cover tree forces a large total payment. -/
theorem necessary (τ : Schedule) (ss : List Step) (X : Counts) (h : Tree τ ss X) :
    (denom ss:Rat) ≤ due (price τ ss) X := by
  induction ss generalizing X with
  | nil => rw [Tree] at h; cases h
  | cons s ss ih =>
    rw [Tree] at h
    obtain ⟨Ω,μ,B,Y,hp,hc,hy⟩ := h
    exact pull μ s (τ s) X B Y (denom ss) (price τ ss) hp hc
      (fun w hw => ih _ (hy w hw))

theorem lips_bound (τ : Schedule) (ss : List Step) :
    lips (price τ ss) ≤ maxSlope ss := by
  induction ss with
  | nil => simp [maxSlope,price,lips,total] <;> grind
  | cons s ss ih =>
    rw [price,next,lips_append,maxSlope]
    have hb := pure_lips s (τ s) (denom ss)
    have he := extend_lips s (τ s) (price τ ss)
    have h1 := Rat.mul_le_mul_of_nonneg_left ih (Rat.natCast_nonneg (a:=s.d))
    have h2 := Rat.mul_le_mul_of_nonneg_left ih (Rat.natCast_nonneg (a:=s.mass))
    simp only [Rat.natCast_add,Rat.natCast_mul]
    grind

theorem global (τ : Schedule) (ss : List Step) (x : Nat) :
    diag (price τ ss) x ≤ ((maxSlope ss*x:Nat):Rat) := by
  have h := Rat.mul_le_mul_of_nonneg_left (lips_bound τ ss) (Rat.natCast_nonneg (a:=x))
  have h1 := diag_linear (price τ ss) x
  rw [Rat.natCast_mul]
  grind

/-- One scalar majorization, for arbitrary coefficient schedules. -/
theorem diagonal (τ : Schedule) (s : Step) (ss : List Step) (x : Nat)
    (X Y Z : Nat)
    (hx : diag (price τ ss) x ≤ X)
    (hy : diag (price τ ss) (2*x) ≤ Y)
    (hz : diag (price τ ss) (3*x) ≤ Z) :
    diag (price τ (s::ss)) x ≤
     ((6*(s.mass*denom ss*(x-s.k)+s.m*X+s.r*Y+s.b*Z+x*maxSlope ss):Nat):Rat) := by
  have hmain := pure_diag s (τ s) (denom ss) x
  have htail := extend_diag s (τ s) (price τ ss) x
  have a := Rat.mul_le_mul_of_nonneg_left hx (Rat.natCast_nonneg (a:=s.m))
  have b := Rat.mul_le_mul_of_nonneg_left hy (Rat.natCast_nonneg (a:=s.r))
  have c := Rat.mul_le_mul_of_nonneg_left hz (Rat.natCast_nonneg (a:=s.b))
  have d := Rat.mul_le_mul_of_nonneg_left (lips_bound τ ss) (Rat.natCast_nonneg (a:=x))
  have h : diag (price τ (s::ss)) x =
       diag (purePrice s (τ s).atoms (denom ss)) x +
       diag (extend s (τ s).atoms (price τ ss)) x := by
    unfold diag
    rw [price,next,due_append]
  rw [h]
  simp only [Rat.natCast_mul,Rat.natCast_add]
  grind

end Odd45.Small
