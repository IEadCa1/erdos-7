module

public import Odd45.Simple.Sound

@[expose] public section
set_option autoImplicit false
namespace Odd45.Small

abbrev Grid := List (Nat × Nat)

def mass (g : Grid) := (g.map Prod.snd).sum

def moment (g : Grid) (v : Nat → Nat) (k : Nat) :=
  (g.map fun q => q.2*(v q.1 - k)).sum

def weightedSum (g : Grid) (v : Nat → Rat) := total (fun q => (q.2:Rat) * v q.1) g

theorem mass_cons (a : Nat × Nat) (g : Grid) :
    mass (a::g) = a.2 + mass g := by simp [mass]
theorem moment_cons (a : Nat × Nat) (g : Grid) (v : Nat → Nat) (k : Nat) :
    moment (a::g) v k = a.2*(v a.1-k)+moment g v k := by simp [moment]
theorem sum_cons (a : Nat × Nat) (g : Grid) (v : Nat → Rat) :
    weightedSum (a::g) v = (a.2:Rat)*v a.1 + weightedSum g v := rfl

theorem sum_const (g : Grid) (a : Rat) :
    weightedSum g (fun _ => a) = (mass g:Rat)*a := by
  induction g with
  | nil => simp [weightedSum,total,mass] <;> grind
  | cons x xs ih =>
    rw [sum_cons,mass_cons,ih]
    grind

theorem sum_add (g : Grid) (u v : Nat → Rat) :
    weightedSum g (fun i => u i + v i) = weightedSum g u + weightedSum g v := by
  induction g with
  | nil => simp [weightedSum,total] <;> grind
  | cons x xs ih =>
    rw [sum_cons,sum_cons,sum_cons,ih]
    grind

theorem sum_mono (g : Grid) (u v : Nat → Rat) (h : ∀ p ∈ g, u p.1 ≤ v p.1) :
    weightedSum g u ≤ weightedSum g v :=
  total_mono _ _ _ (fun p hp => Rat.mul_le_mul_of_nonneg_left (h p hp) Rat.natCast_nonneg)

/- Discrete hinge representation. The argument below never needs values
   of a price at nonintegral multiplicities. -/
def beta (P : Price) (j : Nat) :=
  if j=1 then slope P.f 1 else slope P.f j - slope P.f (j-1)

theorem beta_pos (P : Price) (j : Nat) : 0 ≤ beta P j := by
  unfold beta;split
  · have h := P.inc (show 1 ≤ 1+1 by omega)
    unfold slope;grind
  · have h := P.cv (j-1) j (by omega)
    grind

def knots : List Nat := [1,2,3,4,5]

theorem six_expansion (P : Price) (x : Nat) (hx : 1 ≤ x) (ht : x ≤ 6) :
    P.f x = P.f 1 + total (fun j => beta P j * ((x-j:Nat):Rat)) knots := by
  have h : x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [knots,total,beta,slope] <;> grind

theorem sum_distribute (P : Price) (x : Nat) (v : Nat → Nat) (q : Nat × Nat)
    (g : Grid) (js : List Nat) :
    total (fun j => beta P j * (moment ((x,q.2)::g) v j:Rat)) js =
      (q.2:Rat) * total (fun j => beta P j * ((v x-j:Nat):Rat)) js +
      total (fun j => beta P j * (moment g v j:Rat)) js := by
  induction js with
  | nil => simp [total] <;> grind
  | cons j js ih =>
    simp only [total]
    rw [ih,moment_cons,Rat.natCast_add,Rat.natCast_mul]
    grind

theorem sum_expansion (P : Price) (g : Grid) (v : Nat → Nat)
    (hv : ∀ p ∈ g, 1 ≤ v p.1 ∧ v p.1 ≤ 6) :
    weightedSum g (fun i => P.f (v i)) =
      (mass g:Rat) * P.f 1 + total (fun j => beta P j * (moment g v j:Rat)) knots := by
  induction g with
  | nil =>
    simp [mass,total,weightedSum,knots,moment] <;> grind
  | cons q g ih =>
    rw [List.forall_mem_cons] at hv
    have h := six_expansion P (v q.1) hv.1.1 hv.1.2
    rw [sum_cons,mass_cons,ih hv.2, sum_distribute P q.1 v q g knots]
    rw [Rat.natCast_add]
    grind

def matchesGrid (g law : Grid) (v : Nat → Nat) : Prop :=
  mass g = mass law ∧ (∀ p ∈ g, 1 ≤ v p.1 ∧ v p.1 ≤ 6) ∧
  (∀ p ∈ law, 1 ≤ p.1 ∧ p.1 ≤ 6) ∧
  (∀ k ∈ knots, moment g v k ≤ moment law id k)

theorem common_distribution {g law : Grid} (P : Price) (v : Nat → Nat)
    (h : matchesGrid g law v) :
    weightedSum g (fun i => P.f (v i)) ≤ weightedSum law P.f := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  have hm := total_mono (fun j => beta P j * (moment g v j:Rat))
    (fun j => beta P j * (moment law id j:Rat)) knots
    (fun j hj => Rat.mul_le_mul_of_nonneg_left (cast_mono (h3 j hj)) (beta_pos P j))
  rw [sum_expansion P g v h1,h0]
  change _ ≤ weightedSum law (fun i => P.f (id i))
  rw [sum_expansion P law id h2]
  exact Rat.add_le_add_left.mpr hm

def Dom (g law : Grid) (X : Nat → Counts) : Prop :=
  ∀ i : Word, ∃ v, matchesGrid g law v ∧ ∀ p ∈ g, X p.1 i ≤ v p.1

theorem bill_transfer {g law : Grid} (X : Nat → Counts) (hx : Dom g law X) (l : Bill) :
    weightedSum g (fun i => due l (X i)) ≤ weightedSum law (diag l) := by
  induction l with
  | nil =>
    change weightedSum g (fun _ => 0) ≤ weightedSum law (fun _ => 0)
    rw [sum_const,sum_const]
    grind
  | cons t l ih =>
    obtain ⟨v,hv,hd⟩ := hx t.key
    have h1 := common_distribution t.rate v hv
    have h2 := sum_mono g (fun i => pay (X i) t) (fun i => t.rate.f (v i))
      (fun p hp => t.rate.inc (hd p hp))
    change weightedSum g (fun i => pay (X i) t + due l (X i)) ≤
      weightedSum law (fun x => t.rate.f x + diag l x)
    rw [sum_add,sum_add]
    grind

end Odd45.Small
