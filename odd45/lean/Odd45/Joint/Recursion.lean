module

public import Odd45.Joint.Rules

@[expose] public section
set_option autoImplicit false
namespace Odd45.Joint
open Odd45.Small

def scaleN : ℕ := 10000000000
abbrev W : ℚ := (scaleN:ℚ)
theorem wpos : 0<W := by norm_num [W,scaleN]
def limit : ℕ := 192

structure Row where
  slope : ℕ
  data : ℕ

def Row.cell (T : Row) (x : ℕ) := (T.data >>> (48*x)) % (2^48)
def Row.read (T : Row) (x : ℕ) :=
  if x≤limit then T.cell x else T.cell limit+T.slope*(x-limit)

structure Bounds (T : Row) (F : Counts → ℚ) : Prop where
  good : Good F
  global : ∀ i : ℕ, F (flat i) ≤ ((T.slope:ℚ)/W)*i
  nodes : ∀ i ≤ limit, F (flat i) ≤ (T.cell i:ℚ)/W

theorem Bounds.lookup {T : Row} {F : Counts → ℚ} (h : Bounds T F) (i : ℕ) :
    F (flat i) ≤ (T.read i:ℚ)/W := by
  unfold Row.read
  split
  · exact h.nodes _ ‹_›
  · have he : limit+(i-limit) = i := by omega
    have h1 := diagonal_line h.good h.global limit (i-limit)
    rw [he] at h1
    have h2 := h.nodes limit le_rfl
    push_cast
    have hw := wpos
    calc
      _ ≤ (T.cell limit:ℚ)/W + (T.slope:ℚ)/W * ((i-limit:ℕ):ℚ) := by linarith
      _ = _ := by ring

def up (a b : ℕ) := a/b+1
theorem up_ok (a b : ℕ) (hb : 0<b) : (a:ℚ) ≤ (b:ℚ)*up a b := by
  rw [← Nat.cast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.lt_mul_div_succ a hb).le

/- The eight explicit terms start at multiplier 2. At multiplier 10 use
   the global linear majorant on all remaining values. -/
def geomCost (p : ℕ) (T : Row) (x : ℕ) : ℕ → ℕ → ℕ
  | 0, j => up (T.slope*x*(j*(p-1)+1)) (p-1)
  | n+1, j => up ((p-1)*T.read (j*x) + geomCost p T x n (j+1)) p

def endCost (r : Rule) (T : Row) (x : ℕ) :=
  if r.short then up ((r.p-1)*T.read (2*x) + T.read (3*x)) r.p
  else geomCost r.p T x 8 2

theorem average {x y : ℚ} {p X Y : ℕ} (hp : 1<p)
    (hx : x ≤ (X:ℚ)/W) (hy : y ≤ (Y:ℚ)/W) :
    (((p:ℚ)-1)*x+y)/p ≤ (up ((p-1)*X+Y) p:ℚ)/W := by
  have hpos : (1:ℚ)<p := by exact_mod_cast hp
  have h0 := wpos
  have h1 : 0<(p:ℚ) := by linarith
  have h2 := up_ok ((p-1)*X+Y) p (by omega)
  have h3 := mul_le_mul_of_nonneg_left hx (show 0 ≤ (p:ℚ)-1 by linarith)
  apply le_trans (div_le_div_of_nonneg_right (add_le_add h3 hy) h1.le)
  apply (div_le_iff₀ h1).mpr
  rw [← mul_div_assoc,← add_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ h0.le
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at h2
  rwa [mul_comm _ (p:ℚ)]

theorem geo_bound {T : Row} {F : Counts → ℚ} (ht : Bounds T F)
    (p h x n j : ℕ) (hp : 1<p) :
    mix p (h+n) (fun i => F (flat ((i+j)*x))) ≤ (geomCost p T x n j:ℚ)/W := by
  have h0 := wpos
  have hp' : 1 < (p:ℚ) := by exact_mod_cast hp
  have ht0 : 0 < (p:ℚ)-1 := by linarith
  induction n generalizing j with
  | zero =>
    rw [geomCost,Nat.add_zero]
    apply le_trans (mix_linear hp' h (T.slope/W*x) (T.slope/W*x*j) (by positivity) (by
      intro i _
      apply le_trans (ht.global _)
      push_cast
      exact le_of_eq (by ring)))
    have he := up_ok (T.slope*x*(j*(p-1)+1)) (p-1) (by omega)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_one] at he
    field_simp
    linarith
  | succ n ih =>
    rw [geomCost,Nat.add_succ,mix]
    apply average hp
    · simpa using ht.lookup (j*x)
    · have eq : (fun i : ℕ => F (flat ((i+1+j)*x))) =
          (fun i : ℕ => F (flat ((i+(j+1))*x))) := by
        funext i
        rw [show i+1+j=i+(j+1) by omega]
      rw [eq]
      exact ih (j+1)

theorem future {T : Row} {F : Counts → ℚ} (ht : Bounds T F)
    {r : Rule} (hr : r.Valid) (N x : ℕ) :
    mix r.p (r.last N) (child F x) ≤ (endCost r T x:ℚ)/W := by
  unfold endCost Rule.last
  split
  · exact average hr.1 (ht.lookup (2*x)) (ht.lookup (3*x))
  · exact geo_bound ht r.p N x 8 2 hr.1

def admissible (r : Rule) (T U : Row) : Prop :=
    r.Valid ∧ T.slope*r.b + r.n*(T.slope+scaleN) ≤ U.slope*r.b ∧
    (List.range (limit+1)).all (fun i =>
      decide (mainCheck r i scaleN (T.cell i) (endCost r T i) (U.cell i))) = true

instance (r : Rule) (T U : Row) : Decidable (admissible r T U) := by
  unfold admissible;infer_instance

def transform (N : ℕ) (r : Rule) := operator r.p r.cap (r.height N)

theorem linear_bound {T U : Row} {F : Counts → ℚ} {r : Rule}
    (h : admissible r T U) (ht : Bounds T F) (N x : ℕ) :
    transform N r F (flat x) ≤ U.slope/W*x := by
  obtain ⟨hr,hsl,_⟩ := h
  have hp := hr.p0
  have hb := hr.b0
  have hd := hr.d0
  have hw := wpos
  let L : ℚ := T.slope/W
  have hL : 0 ≤ L := by unfold L;positivity
  have hz := ht.global x
  have h1 := Rule.child_limit hL ht.global hr N x
  rw [transform,Rule.height,operator_flat hr.hp]
  apply le_trans (effect_mono hp hr.cap0 hr.cap_le (Rule.risk_limit hr N x)
    (child_min ht.good hr.hp _ _) hz h1)
  have hs : 0 ≤ r.sigma := by unfold Rule.sigma;positivity
  have he : (T.slope:ℚ)/W*x ≤ L*x*(1+r.p*r.sigma) := by
    change L*x ≤ _
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  apply le_trans (effect_crude hp hr.cap0 hr.cap1 (by positivity) he)
  have h2 : (T.slope:ℚ)*r.b + (r.n:ℚ)*(T.slope+W) ≤ (U.slope:ℚ)*r.b := by
    unfold W
    exact_mod_cast hsl
  have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℚ) x)
  have h4 := mul_le_mul_of_nonneg_right h3 hp.le
  unfold L Rule.sigma Rule.cap
  field_simp
  linarith

theorem next_bound {T U : Row} {F : Counts → ℚ} {r : Rule}
    (h : admissible r T U) (ht : Bounds T F) (N : ℕ) :
    Bounds U (transform N r F) := by
  have hr := h.1
  refine ⟨good_operator hr.hp hr.cap0 hr.cap_le _ ht.good,linear_bound h ht N,?_⟩
  intro i hi
  rw [transform,Rule.height,operator_flat hr.hp]
  have hm := of_decide_eq_true (List.all_eq_true.mp h.2.2 i (List.mem_range.mpr (by omega)))
  apply le_trans _ (step_bound hr _ _ _ _ _ wpos hm)
  exact effect_mono hr.p0 hr.cap0 hr.cap_le (Rule.risk_limit hr N i)
    (child_min ht.good hr.hp _ _) (ht.nodes i hi) (future ht hr N i)

end Odd45.Joint
