module

public import Odd45.Simple.Pictures

@[expose] public section
set_option autoImplicit false
namespace Odd45.Small

/- Tags 0..5 represent 1,3,9,5,15,45 respectively.
   We use two independent little coordinates rather than a mod-45 number. -/
def activeAt (tag a r c : Nat) : Prop :=
  match tag with
  | 0 => True
  | 1 => r%3 = a%3
  | 2 => r = a%9
  | 3 => c = a%5
  | 4 => r%3 = a%3 ∧ c = a%5
  | 5 => r = a%9 ∧ c = a%5
  | _ => False

structure Layout (mark : Nat → Nat) where
  g : Grid
  law : Grid
  listed : (g,law) ∈ pictures
  row : Nat → Nat
  col : Nat → Nat
  br : Nat → Nat
  lift : Nat → Nat
  slot : Nat → Nat
  smallBr : ∀ x, br x < 2
  smallLift : ∀ x, lift x < 5
  smallSlot : ∀ x, slot x < 4
  axis : ∀ p ∈ g, row p.1 < 9 ∧ col p.1 < 5
  good : ∀ p ∈ g, ∀ j : Nat, 1 ≤ j → j ≤ 5 →
    ¬ activeAt j (mark j) (row p.1) (col p.1)
  invs : ∀ p ∈ g, br (row p.1 % 3) = side p.1 ∧
                    lift (row p.1) = p.1/4 ∧ slot (col p.1) = p.1%4

def del (a b : Nat) := if b%3 = a then (a+1)%3 else b

def rows (a b i : Nat) : Nat :=
  let t := del a b
  if i < 2 then (t+3*(i+1))%9 else (3-a-t%3)+3*(i-2)

def backB (a b r : Nat) := if r = del a b % 3 then 0 else 1

def backR (a b r : Nat) :=
  if r=rows a b 0 then 0 else if r=rows a b 1 then 1 else
  if r=rows a b 2 then 2 else if r=rows a b 3 then 3 else 4

def cols (a i : Nat) := (a+1+i)%5
def backC (a i : Nat) := ((i+4-a)%5)%4

theorem rows_ok (a b i : Nat) (ha : a < 3) (hb : b < 9) (hi : i < 5) :
    let v := rows a b i
    v<9 ∧ v%3 ≠ a ∧ v ≠ b ∧ backB a b (v%3) = (if i<2 then 0 else 1) ∧ backR a b v = i := by
  have h : ((List.range 3).all fun a =>
    (List.range 9).all fun b =>
      (List.range 5).all fun i =>
        let v := rows a b i
        decide (v<9 ∧ v%3 ≠ a ∧ v ≠ b ∧ backB a b (v%3) = (if i<2 then 0 else 1) ∧
          backR a b v = i)) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  exact h a ha b hb i hi

theorem cols_ok (a i : Nat) (ha : a < 5) (hi : i < 4) :
    cols a i ≠ a ∧ backC a (cols a i) = i := by
  have h : ((List.range 5).all fun a =>
    (List.range 4).all fun i =>
       decide (cols a i ≠ a ∧ backC a (cols a i) = i)) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  exact h a ha i hi

def swap (a b x : Nat) := if x=a then b else if x=b then a else x

def swapRow (i r : Nat) := swap i (if i<2 then 0 else 2) r

def other (c j : Nat) := if c=j then 1 else swap 0 c j

def swapCol (c j r : Nat) := swap 0 c (swap 1 (other c j) r)
def revCol (c j r : Nat) := swap 1 (other c j) (swap 0 c r)

def pick (b c i j : Nat) : Grid × Grid :=
  let k := if b=0 then (if i<2 then 0 else if c=j then 1 else 2)
    else if i<2 then (if c=j then 3 else 4) else 5
  pictures.getD k ([],[])

def consistent (b c i j s : Nat) : Prop :=
  let r := swapRow i (s/4)
  let t := swapCol c j (s%4)
  r < 5 ∧ t < 4 ∧
  (if r<2 then 0 else 1) = side s ∧ swapRow i r = s/4 ∧ revCol c j t = s%4 ∧
  ¬ ((if r<2 then 0 else 1) = b ∧ t = c) ∧ ¬ (r=i ∧ t=j)

instance (b c i j s : Nat) : Decidable (consistent b c i j s) := by
  unfold consistent; dsimp only;infer_instance

def layouts_ok : Bool :=
  (List.range 2).all fun b => (List.range 4).all fun c =>
  (List.range 5).all fun i => (List.range 4).all fun j =>
  decide (pick b c i j ∈ pictures) && (pick b c i j).1.all
    (fun p => decide (consistent b c i j p.1))

set_option maxHeartbeats 2000000 in
theorem layouts_ok_proof : layouts_ok = true := by decide +kernel

theorem choose_layout (m : Nat → Nat) : Nonempty (Layout m) := by
  let a := m 1 % 3
  let b := m 2 % 9
  let c := m 3 % 5
  let u := backB a b (m 4%3)
  let v := backC c (m 4%5)
  let i := backR a b (m 5%9)
  let j := backC c (m 5%5)
  let r := fun x => swapRow i (x/4)
  let t := fun x => swapCol v j (x%4)
  let R := fun x => rows a b (r x)
  let C := fun x => cols c (t x)
  have ha : a < 3 := Nat.mod_lt _ (by decide)
  have hb : b < 9 := Nat.mod_lt _ (by decide)
  have hc : c < 5 := Nat.mod_lt _ (by decide)
  have hi : i < 5 := by unfold i backR;grind
  have hj : j < 4 := Nat.mod_lt _ (by decide)
  have hu : u < 2 := by unfold u backB;grind
  have hv : v < 4 := Nat.mod_lt _ (by decide)
  have h := layouts_ok_proof
  simp only [layouts_ok,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hmem,hq⟩ := h u hu v hv i hi j hj
  let Q := pick u v i j
  have hloc (p : Nat × Nat) (hp : p ∈ Q.1) :
      R p.1 % 3 ≠ a ∧ R p.1 ≠ b ∧ C p.1 ≠ c ∧
      backB a b (R p.1%3) = side p.1 ∧ backR a b (R p.1) = r p.1 ∧
      backC c (C p.1) = t p.1 ∧ swapRow i (r p.1)=p.1/4 ∧ revCol v j (t p.1)=p.1%4 ∧
      ¬ (side p.1=u ∧ t p.1=v) ∧ ¬ (r p.1=i ∧ t p.1=j) ∧ p.1/4 < 5 ∧ p.1%4 < 4 := by
    have hs := hq p hp
    unfold consistent at hs
    obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := hs
    obtain ⟨-,h7,h8,h9,h10⟩ := rows_ok a b (r p.1) ha hb h0
    obtain ⟨h11,h12⟩ := cols_ok c (t p.1) hc h1
    have hlast : p.1/4 < 5 := by
      have hh : ∀ x : Nat, x < 5 → swapRow i x < 5 := by
        intro x hx; unfold swapRow swap;repeat' first | omega | split
      rw [← h3]
      exact hh _ h0
    exact ⟨h7,h8,h11, h9.trans h2,h10,h12,h3,h4,
      fun hh => h5 ⟨h2.trans hh.1,hh.2⟩,h6,hlast,Nat.mod_lt _ (by decide)⟩
  refine ⟨⟨Q.1,Q.2,hmem,R,C,backB a b,fun x => swapRow i (backR a b x)%5,
    fun x => revCol v j (backC c x)%4,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x;unfold backB;grind
  · intro x;exact Nat.mod_lt _ (by decide)
  · intro x;exact Nat.mod_lt _ (by decide)
  · intro p hp
    have hs := hq p hp
    unfold consistent at hs
    exact ⟨(rows_ok a b (r p.1) ha hb hs.1).1, Nat.mod_lt _ (by decide)⟩
  · intro p hp k hk ht
    obtain ⟨z0,z1,z2,z3,z4,z5,_,_,z8,z9,_⟩ := hloc p hp
    have hh : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl
    · exact z0
    · exact z1
    · exact z2
    · intro e
      change R p.1 % 3 = m 4 % 3 ∧ C p.1 = m 4 % 5 at e
      apply z8
      exact ⟨z3.symm.trans (congrArg (backB a b) e.1), z5.symm.trans (congrArg (backC c) e.2)⟩
    · intro e
      change R p.1 = m 5 % 9 ∧ C p.1 = m 5 % 5 at e
      apply z9
      exact ⟨z4.symm.trans (congrArg (backR a b) e.1),z5.symm.trans (congrArg (backC c) e.2)⟩
  · intro p hp
    obtain ⟨_,_,_,a1,a2,a3,a4,a5,h1,h2,h3,h4⟩ := hloc p hp
    simp only [a1,a2,a3,a4,a5,Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4]
    simp

end Odd45.Small
