module

public import Odd45.Simple.Table
public import Odd45.Simple.Pictures

@[expose] public section
set_option autoImplicit false
namespace Odd45.Small

def ceiling : Nat → Nat
  | 1 => 50381
  | 2 => 347563
  | 3 => 1239383
  | 4 => 2548182
  | 5 => 4202640
  | 6 => 5913901
  | _ => 0

def small (g law : Grid) : Bool :=
  decide ((law.map fun t => t.2*ceiling t.1).sum < mass g * 1000000)

theorem strict : (pictures.all fun p => small p.1 p.2) = true := by decide +kernel

theorem capNat (n : Nat) (l : 1 ≤ n) (h : n ≤ 6) :
    1000000 * value tail39 n ≤ ceiling n * denom tail39 := by
  have z := checked39
  simp only [test39,decide_eq_true_eq] at z
  have e : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · exact z.1
  · exact z.2.1
  · exact z.2.2.1
  · exact z.2.2.2.1
  · exact z.2.2.2.2.1
  · exact z.2.2.2.2.2.1

theorem dnpos : 0 < denom tail39 := by
  have z := checked39
  simp only [test39,decide_eq_true_eq] at z
  exact z.2.2.2.2.2.2

theorem capRat (τ : Schedule) (n : Nat) (l : 1 ≤ n) (h : n ≤ 6) :
    (↑(1000000:Nat):Rat)*diag (price τ tail39) n ≤
    (ceiling n:Rat)*(denom tail39:Rat) := by
  have h1 := Rat.mul_le_mul_of_nonneg_left (estimate τ tail39 n)
    (Rat.natCast_nonneg (a:=1000000))
  have h2 := cast_mono (capNat n l h)
  rw [Rat.natCast_mul,Rat.natCast_mul] at h2
  exact Rat.le_trans h1 h2

theorem sum_scale (g : Grid) (a : Rat) (v : Nat → Rat) :
    weightedSum g (fun i => a*v i) = a*weightedSum g v := by
  induction g with
  | nil => simp [weightedSum,total] <;> grind
  | cons t ts ih => rw [sum_cons,sum_cons,ih];grind

theorem sum_int (g : Grid) (C : Nat → Nat) (u : Rat) :
    weightedSum g (fun i => (C i:Rat)*u) =
      ((g.map (fun t => t.2*C t.1)).sum:Rat)*u := by
  induction g with
  | nil => simp [weightedSum,total] <;> grind
  | cons t ts ih =>
    rw [sum_cons,ih,List.map_cons,List.sum_cons,Rat.natCast_add,Rat.natCast_mul]
    grind

theorem impossible (g law : Grid) (D N : Nat) (G : Nat → Rat) (C : Nat → Nat)
    (hpos : 0 < D)
    (hh : ∀ p ∈ law, (N:Rat)*G p.1 ≤ (C p.1:Rat)*D)
    (hg : (mass g:Rat)*D ≤ weightedSum law G)
    (hne : (law.map (fun t => t.2*C t.1)).sum < mass g * N) : False := by
  have h1 := sum_mono law (fun i => (N:Rat)*G i)
    (fun i => (C i:Rat)*D) hh
  rw [sum_scale,sum_int] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_left hg (Rat.natCast_nonneg (a:=N))
  have h3 := Rat.le_trans h2 h1
  have h4 : ((mass g*N:Nat):Rat) ≤ ((law.map (fun t => t.2*C t.1)).sum:Rat) := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hpos)
    rw [Rat.natCast_mul]
    grind
  have := Rat.natCast_le_natCast.mp h4
  omega

/-- No projected cover tree on the 37 displayed prime coordinates survives
    any of the six grids. No function of the depth is bounded here. -/
theorem no_tree_39 (τ : Schedule) (g law : Grid) (h : (g,law) ∈ pictures)
    (X : Nat → Counts) (control : Controlled g X)
    (covers : ∀ site ∈ g, Tree τ tail39 (X site.1)) : False := by
  have hl : legal g law = true := List.all_eq_true.mp picture_bounds (g,law) h
  have hc : small g law = true := List.all_eq_true.mp strict (g,law) h
  have hdom := from_masks hl X control
  have hu := bill_transfer X hdom (price τ tail39)
  have hlower := sum_mono g (fun _ => (denom tail39:Rat))
    (fun i => due (price τ tail39) (X i))
    (fun x hx => necessary τ tail39 (X x.1) (covers x hx))
  rw [sum_const] at hlower
  apply impossible g law (denom tail39) 1000000 (diag (price τ tail39))
    ceiling dnpos _ (Rat.le_trans hlower hu) (of_decide_eq_true hc)
  intro p hp
  obtain ⟨v,hv,_⟩ := hdom []
  have q := hv.2.2.1 p hp
  exact capRat τ p.1 q.1 q.2

end Odd45.Small
