module

public import Odd45.Simple.Sound

@[expose] public section
set_option autoImplicit false

namespace Odd45.Small

def row (s : Step) (ss : List Step) (lower : List Nat) (x : Nat) : Nat :=
  let v := fun i => lower.getD i (maxSlope ss * i)
  6*(s.mass*denom ss*(x-s.k)+s.m*v x+s.r*v (2*x)+s.b*v (3*x)+x*maxSlope ss)

def cache : List Step → List Nat
  | [] => []
  | s::ss => (List.range 385).map (row s ss (cache ss))

def value (ss : List Step) (x : Nat) : Nat := (cache ss).getD x (maxSlope ss*x)

theorem estimate (τ : Schedule) (ss : List Step) (x : Nat) :
    diag (price τ ss) x ≤ (value ss x : Rat) := by
  induction ss generalizing x with
  | nil => exact global τ [] x
  | cons s ss ih =>
    rw [value,cache,List.getD_eq_getElem?_getD,List.getElem?_map]
    by_cases hx : x < 385
    · rw [List.getElem?_range hx]
      exact diagonal τ s ss x (value ss x) (value ss (2*x)) (value ss (3*x))
        (ih _) (ih _) (ih _)
    · have h : (List.range 385).length ≤ x := by rw [List.length_range];omega
      rw [List.getElem?_eq_none h]
      exact global τ (s::ss) x

def tail39 : List Step :=
 [⟨7,2⟩,⟨11,3⟩,⟨13,4⟩,⟨17,6⟩,⟨19,6⟩,⟨23,8⟩,⟨29,9⟩,⟨31,12⟩,⟨37,12⟩,
  ⟨41,16⟩,⟨43,16⟩,⟨47,16⟩,⟨53,24⟩,⟨59,24⟩,⟨61,24⟩,⟨67,24⟩,
  ⟨71,32⟩,⟨73,32⟩,⟨79,32⟩,⟨83,36⟩,⟨89,36⟩,⟨97,48⟩,⟨101,48⟩,⟨103,48⟩,
  ⟨107,48⟩,⟨109,48⟩,⟨113,48⟩,⟨127,64⟩,⟨131,64⟩,⟨137,64⟩,⟨139,72⟩,
  ⟨149,72⟩,⟨151,72⟩,⟨157,96⟩,⟨163,96⟩,⟨167,96⟩,⟨173,96⟩]

def test39 : Bool :=
  let x := value tail39
  let n := denom tail39
  decide (1000000*x 1 ≤ 50381*n ∧ 1000000*x 2 ≤ 347563*n ∧
          1000000*x 3 ≤ 1239383*n ∧ 1000000*x 4 ≤ 2548182*n ∧
          1000000*x 5 ≤ 4202640*n ∧ 1000000*x 6 ≤ 5913901*n ∧ 0<n)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem checked39 : test39 = true := by decide +kernel
end Odd45.Small
