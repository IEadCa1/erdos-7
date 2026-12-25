module

public import Odd45.Unlimited.Propagation

@[expose] public section

set_option autoImplicit false
namespace Odd45.Unlimited
open Odd45.Small Odd45.Joint

def gap (a b w : ℕ) := decide (a ≤ b) &&
  (List.range' (a+1) (b-a)).all fun p => factor p ((w >>> (8*(p-(a+1))))%256)

theorem forget {N a b w : ℕ} {l : List Gate} (h : Fits N b l) (he : gap a b w = true) :
    Fits N a l := by
  rw [gap,Bool.and_eq_true,decide_eq_true_eq] at he
  apply skip h he.1
  intro q hq hu
  apply composite (List.all_eq_true.mp he.2 q _)
  simp only [List.mem_range'_1]
  omega

def entry (t : Data) (n p k w : ℕ) (u : Data) :=
  gap p n w && succeeds p k t u

structure Item where
  p : ℕ
  k : ℕ
  w : ℕ
  U : Data

def rows : List Item → ℕ → Data → ℕ → Data → Bool
  | [], n, T, a, Y => gap a n 2 &&
    decide (T.A=Y.A ∧ T.C=Y.C ∧ T.cells=Y.cells)
  | r::l, n, T, a, Y => entry T n r.p r.k r.w r.U && rows l (r.p-1) r.U a Y

def FitsData (N n : ℕ) (T : Data) := Realizes N n (Controls T)

theorem rows_ok {n a : ℕ} {T Y : Data} {l : List Item} (he : rows l n T a Y = true)
    (N : ℕ) (h : FitsData N n T) : FitsData N a Y := by
  induction l generalizing n T with
  | nil =>
    rw [rows,Bool.and_eq_true,decide_eq_true_eq] at he
    have eq : T=Y := by cases T;cases Y; simp only [Data.mk.injEq];exact he.2
    obtain ⟨l,hl,h1⟩ := h
    exact ⟨l,forget hl he.1,eq ▸ h1⟩
  | cons r l ih =>
    rw [rows,entry,Bool.and_eq_true,Bool.and_eq_true] at he
    apply ih he.2
    obtain ⟨u,hu,ht⟩ := h
    have hr := (succeeded he.1.2).2.1
    have h0 := forget hu he.1.1
    have hv : (Gate.mk r.p (rule r.p r.k).cap).Valid :=
      ⟨hr.1,hr.cap0,hr.cap_le⟩
    exact ⟨_,insert_gate h0 _ hv,propagate he.1.2 (charge_good N hu.valid) ht N⟩

def seed (z : ℕ) (T : Data) :=
  decide (T.A=0 ∧ T.C=z) &&
    nodes.all (fun u => decide (z*u.2^3 ≤ T.atNode u.1))

theorem seed_ok {T : Data} {N n z : ℕ} (he : seed z T = true) (h : Cubic N n z) :
    FitsData N n T := by
  rw [seed,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨l,hl,hu⟩ := h
  refine ⟨l,hl,?_,?_⟩
  · intro x
    simpa [he.1.1,he.1.2] using hu x
  · intro i x hi
    have hh : z*x^3 ≤ T.atNode i :=
      of_decide_eq_true (List.all_eq_true.mp he.2 (i,x) hi)
    have hw := scale_pos
    apply le_trans (hu x)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hh) hw.le

def window (b a : ℕ) (T U : Data) := ∀ N : ℕ, FitsData N b T → FitsData N a U

theorem append_window {b a c : ℕ} {T U V : Data} (h : window b a T U)
    (g : window a c U V) : window b c T V := fun N v => g N (h N v)

end Odd45.Unlimited
