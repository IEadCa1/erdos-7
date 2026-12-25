module

public import Std

@[expose] public section
set_option autoImplicit false

/-! A finite, rational version of the ordered group inequality.
Each list entry is an excess above 1. A group of size b gets the same
full-layer average price for each of its active entries. -/
namespace Odd45

def slope (K : Nat → Rat) (i : Nat) : Rat := K (i+1) - K i

def IsConvex (K : Nat → Rat) : Prop := ∀ i j, i ≤ j → slope K i ≤ slope K j

variable {K : Nat → Rat}

theorem shift (cv : IsConvex K) (u v k : Nat) (huv : u ≤ v) :
    K (u+k) - K u ≤ K (v+k) - K v := by
  induction k with
  | zero => simp <;> grind
  | succ k ih =>
    have h := cv (u+k) (v+k) (by omega)
    unfold slope at h
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    grind

theorem before (cv : IsConvex K) (u k : Nat) :
    K (u+k) - K u ≤ (k : Rat) * slope K (u+k) := by
  induction k with
  | zero => simp <;> grind
  | succ k ih =>
    have h := cv (u+k) (u+k+1) (by omega)
    have hh := Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a:=k))
    rw [← Nat.add_assoc]
    unfold slope at *
    grind

theorem after (cv : IsConvex K) (u k : Nat) :
    (k : Rat) * slope K u ≤ K (u+k) - K u := by
  induction k with
  | zero => simp <;> grind
  | succ k ih =>
    have h := cv u (u+k) (by omega)
    rw [← Nat.add_assoc]
    unfold slope at *
    grind

theorem chord (cv : IsConvex K) (v k b : Nat) (hk : k ≤ b) :
    (b : Rat) * (K (v+k)-K v) ≤ (k : Rat) * (K (v+b)-K v) := by
  let n := b-k
  have h : b = k+n := by omega
  have h1 := Rat.mul_le_mul_of_nonneg_left (before cv v k) (Rat.natCast_nonneg (a:=n))
  have h2 := Rat.mul_le_mul_of_nonneg_left (after cv (v+k) n) (Rat.natCast_nonneg (a:=k))
  rw [h, ← Nat.add_assoc, Rat.natCast_add]
  grind

theorem one_group (cv : IsConvex K) (u v k b : Nat) (hu : u ≤ v) (hk : k ≤ b) :
    K (u+k) ≤ K u + (k : Rat) * ((K (v+b)-K v) / (b : Rat)) := by
  by_cases hb : b = 0
  · have : k=0 := by omega
    simp [this] <;> grind
  have pos := Rat.natCast_pos.mpr (Nat.zero_lt_of_ne_zero hb)
  have h := Rat.mul_le_mul_of_nonneg_left (shift cv u v k hu) (Rat.natCast_nonneg (a:=b))
  have h' := chord cv v k b hk
  have hd := Rat.div_mul_cancel (a:=K (v+b)-K v) (b:=(b:Rat)) (by grind)
  have hx := congrArg (fun t : Rat => (k : Rat) * t) hd
  apply Rat.le_of_mul_le_mul_left _ pos
  grind
def clipped (j : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => min j x + clipped j xs

def active (j : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if j < x then 1 else 0) + active j xs

def slots : List (List Nat) → Nat
  | [] => 0
  | g :: gs => g.length + slots gs

def used (j : Nat) : List (List Nat) → Nat
  | [] => 0
  | g :: gs => clipped j g + used j gs

def count (j : Nat) : List (List Nat) → Nat
  | [] => 0
  | g :: gs => active j g + count j gs

def cost (K : Nat → Rat) (j : Nat) (v : Nat) : List (List Nat) → Rat
  | [] => 0
  | g :: gs =>
    (active j g : Rat) * ((K (v+g.length) - K v) / (g.length : Rat))
      + cost K j (v+g.length) gs

theorem active_le (j : Nat) (g : List Nat) : active j g ≤ g.length := by
  induction g with
  | nil => simp [active]
  | cons x xs ih => simp only [active, List.length_cons]; split <;> omega

theorem clipped_le (j : Nat) (g : List Nat) : clipped j g ≤ j*g.length := by
  induction g with
  | nil => simp [clipped]
  | cons x xs ih =>
    simp only [clipped, List.length_cons,Nat.mul_succ]
    omega

theorem clipped_step (j : Nat) (g : List Nat) :
    clipped (j+1) g = clipped j g + active j g := by
  induction g with
  | nil => rfl
  | cons x xs ih =>
    simp only [active, clipped]
    split <;> omega

theorem used_le (j : Nat) (gs : List (List Nat)) : used j gs ≤ j*slots gs := by
  induction gs with
  | nil => simp [used,slots]
  | cons g gs ih =>
    simp only [used, slots, Nat.mul_add]
    have := clipped_le j g
    omega

theorem used_step (j : Nat) (gs : List (List Nat)) :
    used (j+1) gs = used j gs + count j gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [used, count, clipped_step]
    omega

theorem one_layer (cv : IsConvex K) (j u v : Nat) (gs : List (List Nat))
    (hu : u ≤ v) : K (u + count j gs) ≤ K u + cost K j v gs := by
  induction gs generalizing u v with
  | nil => simp [count,cost] <;> grind
  | cons g gs ih =>
    have h := one_group cv u v _ _ hu (active_le j g)
    have hs := ih (u+active j g) (v+g.length) (by have := active_le j g; omega)
    simp only [count, cost, ← Nat.add_assoc]
    grind

def bill (K : Nat → Rat) (gs : List (List Nat)) (k : Nat) : Rat :=
  ((List.range k).map fun j => cost K j ((j+1)*slots gs) gs).sum

theorem ordered_groups (cv : IsConvex K) (gs : List (List Nat)) (k : Nat) :
    K (slots gs + used k gs) ≤ K (slots gs) + bill K gs k := by
  induction k with
  | zero =>
    have h := used_le 0 gs
    have hz : used 0 gs = 0 := by omega
    simp [hz,bill] <;> grind
  | succ k ih =>
    have h := used_le k gs
    have hl := one_layer cv k (slots gs + used k gs) ((k+1)*slots gs) gs
      (by rw [Nat.succ_mul]; omega)
    have hb : bill K gs (k+1) = bill K gs k + cost K k ((k+1)*slots gs) gs := by
      simp [bill,List.range_succ] <;> grind
    rw [used_step,← Nat.add_assoc,hb]
    grind

def excess : List (List Nat) → Nat
  | [] => 0
  | g :: gs => g.sum + excess gs

theorem used_eq (gs : List (List Nat)) (k : Nat)
    (hk : ∀ g ∈ gs, ∀ x ∈ g, x ≤ k) : used k gs = excess gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [used,excess,ih (by intro h hh; exact hk h (by simp [hh]))]
    have hc : ∀ l : List Nat, (∀ x ∈ l, x ≤ k) → clipped k l = l.sum := by
      intro l
      induction l with
      | nil => simp [clipped]
      | cons x xs ih =>
        intro h
        have z := h x (by simp)
        rw [clipped,List.sum_cons,ih (by intro y hy; exact h y (by simp [hy]))]
        omega
    rw [hc g (hk g (by simp))]

/-- Formula (11). Each list entry is x_e - 1. For odd45 take k = 5.
The order and partition into groups are arbitrary. -/
theorem price_bound (cv : IsConvex K) (gs : List (List Nat)) (k : Nat)
    (hk : ∀ g ∈ gs, ∀ x ∈ g, x ≤ k) :
    K (slots gs + excess gs) ≤ K (slots gs) + bill K gs k := by
  rw [← used_eq gs k hk]
  exact ordered_groups cv gs k

end Odd45
