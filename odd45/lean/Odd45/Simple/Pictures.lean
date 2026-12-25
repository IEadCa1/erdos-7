module

public import Odd45.Simple.GridCore

@[expose] public section
set_option autoImplicit false
namespace Odd45.Small

/- Row index is x/4, column is x%4. Branch 0 is rows 0,1.
   The class of modulus 3n picks a branch, 9n a row, 5n a column,
   15n a block, 45n a single position. The contribution of n is 1. -/
def side (x : Nat) := if x<8 then 0 else 1

def baseLoad (b i c g x : Nat) : Nat :=
  1 + (if side x=b then 1 else 0)
    + (if x/4=i then 1 else 0)
    + (if x%4=c then 1 else 0)
    + (if 4*side x+x%4=g then 1 else 0)

def mark (f : Nat → Nat) (s x : Nat) := f x + if x=s then 1 else 0

theorem range_load (b i c g t x : Nat) :
    1 ≤ mark (baseLoad b i c g) t x ∧ mark (baseLoad b i c g) t x ≤ 6 := by
  unfold mark baseLoad
  grind

def pointPrice (v : Nat → Nat) (k : Nat) : Grid → Nat
  | [] => 0
  | a::g => max (if k ≤ v a.1 then a.2 else 0) (pointPrice v k g)

theorem no_point (v : Nat → Nat) (s k : Nat) (g : Grid)
    (h : s ∉ g.map Prod.fst) : moment g (mark v s) k = moment g v k := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    rw [List.map_cons,List.mem_cons,not_or] at h
    have h1 : a.1 ≠ s := Ne.symm h.1
    rw [moment_cons,moment_cons,ih h.2,mark,ite_eq_right h1,Nat.add_zero]

theorem add_point (v : Nat → Nat) (s k : Nat) (g : Grid)
    (h : (g.map Prod.fst).Nodup) :
    moment g (mark v s) k ≤ moment g v k + pointPrice v k g := by
  induction g with
  | nil => exact Nat.le_refl _
  | cons a g ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rw [moment_cons,moment_cons,pointPrice]
    by_cases he : a.1 = s
    · subst s
      rw [no_point _ _ _ _ h.1, mark, ite_eq_left rfl]
      by_cases hk : k ≤ v a.1
      · have e : v a.1+1-k = (v a.1-k)+1 := by omega
        rw [e,Nat.mul_succ,ite_eq_left hk]
        omega
      · have e : v a.1+1-k=0 := by omega
        rw [e,Nat.mul_zero]
        omega
    · have ht := ih h.2
      rw [mark,ite_eq_right he,Nat.add_zero]
      omega

def legal (g law : Grid) : Bool :=
  decide (mass g = mass law) &&
  decide (g.map Prod.fst).Nodup &&
  law.all (fun p => decide (1 ≤ p.1 ∧ p.1 ≤ 6)) &&
  (List.range 2).all fun b =>
    (List.range 5).all fun i =>
      (List.range 4).all fun c =>
        (List.range 8).all fun u =>
          knots.all fun k =>
            let f := baseLoad b i c u
            decide (moment g f k + pointPrice f k g ≤ moment law id k)

theorem legal_majorizes {g law : Grid} (hg : legal g law = true)
    (b i c u t : Nat) (hb : b < 2) (hi : i < 5) (hc : c < 4) (hu : u < 8) :
    matchesGrid g law (mark (baseLoad b i c u) t) := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hg
  obtain ⟨⟨⟨he,hn⟩,hl⟩,hm⟩ := hg
  refine ⟨he,fun _ _ => range_load _ _ _ _ _ _,hl,?_⟩
  intro k hk
  exact Nat.le_trans (add_point _ _ k g hn) (hm b hb i hi c hc u hu k hk)

def Controlled (g : Grid) (X : Nat → Counts) : Prop :=
  ∀ key : Word, ∃ b i c u t : Nat, b < 2 ∧ i < 5 ∧ c < 4 ∧ u < 8 ∧
    ∀ p ∈ g, X p.1 key ≤ mark (baseLoad b i c u) t p.1

theorem from_masks {g law : Grid} (hg : legal g law = true)
    (X : Nat → Counts) (h : Controlled g X) : Dom g law X := by
  intro key
  obtain ⟨b,i,c,u,t,hb,hi,hc,hu,hp⟩ := h key
  exact ⟨_,legal_majorizes hg b i c u t hb hi hc hu,hp⟩

def six (a b c d e f : Nat) : Grid := [(1,a),(2,b),(3,c),(4,d),(5,e),(6,f)]

def pictures : List (Grid × Grid) := [

  ([(2,4),(3,4),(5,4),(6,4),(7,4),(8,3),(9,3),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(17,3),(18,3),(19,3)],
    six 12 26 10 4 0 4),
  ([(1,3),(2,3),(3,3),(5,3),(6,3),(7,3),(9,2),(10,2),(11,2),(12,2),(13,2),(14,2),(15,2),(16,2),(17,2),(18,2),(19,2)],
    six 12 16 6 3 0 3),
  ([(1,3),(2,3),(3,3),(5,3),(6,3),(7,3),(8,2),(10,2),(11,2),(12,2),(13,2),(14,2),(15,2),(16,2),(17,2),(18,2),(19,2)],
    six 12 16 6 3 0 3),
  ([(1,9),(2,9),(3,9),(4,9),(5,6),(6,6),(7,6),(9,7),(10,7),(11,7),(13,7),(14,7),(15,7),(17,7),(18,7),(19,7)],
    six 33 47 20 8 0 9),
  ([(0,5),(2,5),(3,5),(4,5),(5,5),(6,3),(7,3),(9,4),(10,4),(11,4),(13,4),(14,4),(15,4),(17,4),(18,4),(19,4)],
    six 19 27 11 5 0 5),
  ([(0,1),(1,1),(2,1),(3,1),(4,1),(5,1),(6,1),(7,1),(10,1),(11,1),(13,1),(14,1),(15,1),(17,1),(18,1),(19,1)],
    six 5 6 2 2 0 1)]

def testPictures := pictures.all fun p => legal p.1 p.2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem picture_bounds : testPictures = true := by decide +kernel
end Odd45.Small
