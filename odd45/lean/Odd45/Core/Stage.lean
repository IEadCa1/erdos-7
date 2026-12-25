module

public import Std

@[expose] public section
set_option autoImplicit false

/-! The backward comparison in coordinates y = c(1-a)-1, z = Φ(A₀),
d = c B. In particular z and z+d are the two endpoint functionals.
The argument is entirely over rational numbers. -/
namespace Odd45.Stage

def inv (x : Rat) := 1 / (1 + max 0 x)
def curve (R m x : Rat) := R * max 0 (-x) + m * inv x
def val (R x z d : Rat) := z + d - min d R + curve R (min d R) x

theorem sq (a : Rat) : 0 ≤ a*a := by
  rcases @Rat.le_total 0 a with h | h
  · exact Rat.mul_nonneg h h
  · have h0 : 0 ≤ -a := by grind
    have h1 := Rat.mul_nonneg h0 h0
    grind

theorem inv_eq (x : Rat) : inv x * (1 + max 0 x) = 1 := by
  have h : (1:Rat)+max 0 x ≠ 0 := by rw [Rat.max_def]; split <;> grind
  exact Rat.div_mul_cancel h

theorem inv_bounds (x : Rat) : 0 ≤ inv x ∧ inv x ≤ 1 := by
  have e := inv_eq x
  have h : 0 < 1 + max 0 x := by rw [Rat.max_def]; split <;> grind
  constructor
  · apply Rat.le_of_mul_le_mul_right _ h
    grind
  · apply Rat.le_of_mul_le_mul_right _ h
    have h0 : 0 ≤ max 0 x := by rw [Rat.max_def]; split <;> grind
    grind

theorem inv_anti {x y : Rat} (h : x ≤ y) : inv y ≤ inv x := by
  have ex := inv_eq x
  have ey := inv_eq y
  have h0 : 0 < 1 + max 0 x := by rw [Rat.max_def]; split <;> grind
  have hm : 1 + max 0 x ≤ 1 + max 0 y := by
    rw [Rat.max_def,Rat.max_def]; split <;> split <;> grind
  apply Rat.le_of_mul_le_mul_right _ h0
  have ht := Rat.mul_le_mul_of_nonneg_left hm (inv_bounds y).1
  grind

theorem right_curve {x : Rat} (hx : 0 ≤ x) (R m : Rat) :
    curve R m x * (1+x) = m := by
  have e := inv_eq x
  rw [Rat.max_def,ite_eq_left hx] at e
  have e' := congrArg (fun t => m*t) e
  have h0 : max 0 (-x) = 0 := by rw [Rat.max_def];split <;> grind
  unfold curve;rw [h0]
  grind

theorem left_curve {x : Rat} (hx : x ≤ 0) (R m : Rat) :
    curve R m x = m - R*x := by
  have e := inv_eq x
  have h1 : max 0 x = 0 := by rw [Rat.max_def];split <;> grind
  rw [h1] at e
  have h2 : inv x = 1 := by grind
  unfold curve
  have h3 : max 0 (-x) = -x := by rw [Rat.max_def];split <;> grind
  rw [h2,h3]
  grind

theorem right_line {R m x y a : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (he : a*(1+x)*(1+x)=m) :
    curve R m x - a*(y-x) ≤ curve R m y := by
  have ex := right_curve hx R m
  have ey := right_curve hy R m
  have hpos : 0 < 1+x := by grind
  have hpos' : 0 < 1+y := by grind
  have hc : curve R m x = a*(1+x) := by
    apply Rat.le_antisymm
    · apply Rat.le_of_mul_le_mul_right _ hpos
      grind
    · apply Rat.le_of_mul_le_mul_right _ hpos
      grind
  have hsq := Rat.mul_nonneg ha (sq (y-x))
  apply Rat.le_of_mul_le_mul_right _ hpos'
  rw [hc]
  grind

theorem tangent {R m : Rat} (hm : 0 ≤ m) (hb : m ≤ R) (x : Rat) :
    ∃ a : Rat, 0 ≤ a ∧ ∀ y, curve R m x - a*(y-x) ≤ curve R m y := by
  have ha0 : 0 ≤ R := by grind
  rcases @Rat.le_total x 0 with hx | hx
  · refine ⟨R,ha0,?_⟩
    intro y
    rw [left_curve hx]
    rcases @Rat.le_total y 0 with hy | hy
    · rw [left_curve hy]
      grind
    · have hp : 0 < 1+y := by grind
      have h1 := right_curve hy R m
      have h2 := Rat.mul_le_mul_of_nonneg_right hb hy
      have h3 := Rat.mul_nonneg ha0 (sq y)
      apply Rat.le_of_mul_le_mul_right _ hp
      grind
  · let a := m/((1+x)*(1+x))
    have hp : 0 < (1+x)*(1+x) := Rat.mul_pos (by grind) (by grind)
    have e : a*((1+x)*(1+x))=m := Rat.div_mul_cancel (by grind)
    have e1 : a*(1+x)*(1+x)=m := by rw [Rat.mul_assoc]; exact e
    have ha : 0 ≤ a := by
      apply Rat.le_of_mul_le_mul_right _ hp
      grind
    have h1 : 1 ≤ (1+x)*(1+x) := by have h := sq x;grind
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 ha
    have h3 : a ≤ R := by grind
    refine ⟨a,ha,?_⟩
    intro y
    rcases @Rat.le_total 0 y with hy | hy
    · exact right_line hx hy ha e1
    · have h0 := right_line (R:=R) hx (Rat.le_refl (a:=0)) ha e1
      rw [left_curve (Rat.le_refl : (0:Rat) ≤ 0)] at h0
      rw [left_curve hy]
      have h4 := Rat.mul_le_mul_of_nonneg_right h3 (show 0 ≤ -y by grind)
      grind

theorem curve_dcx {R m : Rat} (hm : 0 ≤ m) (hb : m ≤ R) (x y z t : Rat)
    (hy : y ≤ x) (hz : z ≤ x) (hs : x+t = y+z) :
    curve R m y + curve R m z ≤ curve R m x + curve R m t := by
  obtain ⟨a,_,ha⟩ := tangent hm hb y
  obtain ⟨b,_,hb'⟩ := tangent hm hb z
  rcases @Rat.le_total a b with h | h
  · have h1 := ha x
    have h2 := hb' t
    have h3 := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ x-y by grind)
    have h4 := congrArg (fun q => b*q) hs
    grind
  · have h1 := ha t
    have h2 := hb' x
    have h3 := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ x-z by grind)
    have h4 := congrArg (fun q => a*q) hs
    grind


/-- A cap may have negative mixed difference. Only its upper mixed
    difference needs to be controlled by the two endpoint functions. -/
theorem cap_bound (R p q r s : Rat) (h1 : p ≤ q) (h2 : p ≤ r) (h3 : q ≤ s) (h4 : r ≤ s) :
    min p R + min s R - min q R - min r R ≤ max 0 (p+s-q-r) := by
  simp only [Rat.min_def, Rat.max_def]
  grind

theorem penalty (t h d : Rat) (t0 : 0 ≤ t) (t1 : t ≤ 1) (h0 : h ≤ max 0 d) :
    t*h ≤ max 0 d := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h0 t0
  have h2 : 0 ≤ max 0 d := by rw [Rat.max_def]; split <;> grind
  have h3 := Rat.mul_le_mul_of_nonneg_right t1 h2
  grind

/-- Directional convexity at a common stage load. The two hypotheses h0
    and h1 are directional convexity at the endpoints z and z+d. -/
theorem common_x (R x a b c d p q r s : Rat)
    (hpq : p ≤ q) (hpr : p ≤ r) (hqs : q ≤ s) (hrs : r ≤ s)
    (h0 : b+c ≤ a+d) (h1 : b+q+c+r ≤ a+p+d+s) :
    val R x b q + val R x c r ≤ val R x a p + val R x d s := by
  obtain ⟨u,v⟩ := inv_bounds x
  have h := penalty (1-inv x) _ _ (by grind) (by grind) (cap_bound R p q r s hpq hpr hqs hrs)
  rw [Rat.max_def] at h
  unfold val curve
  split at h <;> grind

theorem cross {x y p q : Rat} (R a b : Rat) (hxy : y ≤ x) (hpq : p ≤ q) :
    val R y a p - val R x a p ≤ val R y b q - val R x b q := by
  have hm : min p R ≤ min q R := by simp only [Rat.min_def];grind
  have h1 := inv_anti hxy
  have h2 := Rat.mul_nonneg (show 0 ≤ inv y - inv x by grind)
    (show 0 ≤ min q R - min p R by grind)
  unfold val curve
  grind

theorem increasing {R x y a b p q : Rat} (hR : 0 ≤ R) (hp : 0 ≤ p)
    (hxy : y ≤ x) (hab : a ≤ b) (hpq : p ≤ q) :
    val R x a p ≤ val R y b q := by
  have mm : min p R ≤ min q R := by simp only [Rat.min_def];grind
  have mw : min q R - min p R ≤ q - p := by simp only [Rat.min_def];grind
  have l : 0 ≤ min p R := by rw [Rat.min_def];split <;> grind
  have hv : max 0 (-x) ≤ max 0 (-y) := by simp only [Rat.max_def];grind
  have h1 := Rat.mul_le_mul_of_nonneg_left hv hR
  have h2 := Rat.mul_le_mul_of_nonneg_left (inv_anti hxy) l
  have h3 := Rat.mul_le_mul_of_nonneg_right mm (inv_bounds y).1
  unfold val curve
  grind

theorem stage_dcx (R x y z t a b c d p q r s : Rat)
    (hR : 0 ≤ R) (hs : 0 ≤ s)
    (hxy : y ≤ x) (hxz : z ≤ x) (he : x+t=y+z)
    (hpq : p ≤ q) (hpr : p ≤ r) (hqs : q ≤ s) (hrs : r ≤ s)
    (h0 : b+c ≤ a+d) (h1 : b+q+c+r ≤ a+p+d+s) :
    val R y b q + val R z c r ≤ val R x a p + val R t d s := by
  have lo : 0 ≤ min s R := by rw [Rat.min_def];split <;> grind
  have hi : min s R ≤ R := by rw [Rat.min_def];split <;> grind
  have hc : val R y d s + val R z d s ≤ val R x d s + val R t d s := by
    have hw := curve_dcx lo hi x y z t hxy hxz he
    unfold val
    grind
  have hm := common_x R x a b c d p q r s hpq hpr hqs hrs h0 h1
  have h2 := cross R b d hxy hqs
  have h3 := cross R c d hxz hrs
  grind

/-- The first-hit inequality in scaled coordinates. Equation (3) implies
    (1+x)(1-z) ≤ d whenever z < 1. -/
theorem necessary {R x z d : Rat} (hR : 0 ≤ R) (hd : 0 ≤ d) (hr : 1-z ≤ R)
    (h : z < 1 → (1+x)*(1-z) ≤ d) : 1 ≤ val R x z d := by
  have hm : 0 ≤ min d R := by rw [Rat.min_def];split <;> grind
  have he : min d R ≤ d := by rw [Rat.min_def];split <;> grind
  have hw := Rat.mul_nonneg hm (inv_bounds x).1
  have hp : 0 ≤ max 0 (-x) := by rw [Rat.max_def];split <;> grind
  have hh := Rat.mul_nonneg hR hp
  by_cases hz : z < 1
  · have h0 := h hz
    rcases @Rat.le_total x 0 with hx | hx
    · have hm0 := Rat.mul_le_mul_of_nonneg_right hr (show 0 ≤ -x by grind)
      unfold val
      rw [left_curve hx]
      grind
    · have h1 := Rat.mul_le_mul_of_nonneg_right h0 (inv_bounds x).1
      have h2 := inv_eq x
      rw [Rat.max_def,ite_eq_left hx] at h2
      have h3 := congrArg (fun y => y*(1-z)) h2
      have h4 := Rat.mul_le_mul_of_nonneg_right he (show 0 ≤ 1-inv x by have := (inv_bounds x).2; grind)
      unfold val curve
      grind
  · unfold val curve;grind

end Odd45.Stage
