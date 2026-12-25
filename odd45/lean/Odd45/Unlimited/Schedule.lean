module

public import Odd45.Joint.IntegerCover

@[expose] public section

set_option autoImplicit false
namespace Odd45.Unlimited
open Odd45.Small Odd45.Joint

/- A finite, arbitrarily long list of coordinates. Auxiliary composite
   coordinates are harmless since their factorization exponent is zero. -/
structure Gate where
  p : ℕ
  c : ℚ

def height (N p : ℕ) := if p = 3 then 2 else if p = 5 then 1 else N+9

def Gate.Valid (s : Gate) : Prop :=
  1 < s.p ∧ 0 ≤ s.c ∧ s.c ≤ s.p

def charge (N : ℕ) : List Gate → Counts → ℚ
  | [] => fun _ => 0
  | g::l => operator g.p g.c (height N g.p) (charge N l)

def Valid (l : List Gate) : Prop := ∀ g ∈ l, g.Valid

theorem charge_good (N : ℕ) {l : List Gate} (h : Valid l) : Good (charge N l) := by
  induction l with
  | nil =>
    refine ⟨⟨fun _ _ _ => le_rfl,?_⟩,fun _ => le_rfl⟩
    intro;intros;simp [charge]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    exact good_operator (by exact_mod_cast ha.1) ha.2.1 ha.2.2 _
      (ih (fun g hg => h g (List.mem_cons_of_mem _ hg)))

structure Fits (N b : ℕ) (l : List Gate) : Prop where
  valid : Valid l
  unique : (l.map Gate.p).Nodup
  above : ∀ p ∈ l.map Gate.p, b < p
  uses : ∀ p ∈ N.primeFactors, b < p → p ∈ l.map Gate.p

variable {N b p : ℕ} {l : List Gate}

theorem insert_gate (h : Fits N p l) (c : ℚ) (hc : (Gate.mk p c).Valid) :
    Fits N (p-1) (⟨p,c⟩::l) := by
  refine ⟨List.forall_mem_cons.mpr ⟨hc,h.valid⟩,?_,?_,?_⟩
  · exact List.nodup_cons.mpr ⟨fun hp => (lt_irrefl p (h.above p hp)),h.unique⟩
  · simp only [List.map_cons,List.forall_mem_cons]
    have := hc.1
    exact ⟨by dsimp at *;omega,fun x hx => by have := h.above x hx;omega⟩
  · intro q hq ht
    simp only [List.map_cons,List.mem_cons]
    rcases eq_or_ne q p with he|he
    · exact .inl he
    · exact .inr (h.uses q hq (by omega))

theorem skip (h : Fits N p l) {a : ℕ} (ha : a ≤ p)
    (gap : ∀ q, a < q → q ≤ p → ¬ q.Prime) : Fits N a l := by
  refine ⟨h.valid,h.unique,fun q hq => ha.trans_lt (h.above q hq),?_⟩
  intro q hq ht
  exact h.uses q hq (by
    by_contra! hu
    exact gap q ht hu (Nat.prime_of_mem_primeFactors hq))

def Realizes (N b : ℕ) (P : (Counts → ℚ) → Prop) : Prop :=
  ∃ l, Fits N b l ∧ P (charge N l)

theorem weaken {P Q : (Counts → ℚ) → Prop} (h : Realizes N b P)
    (he : ∀ F, P F → Q F) : Realizes N b Q := by
  obtain ⟨l,hl,hp⟩ := h
  exact ⟨l,hl,he _ hp⟩

/- A nonnegative linear term and a cubic term suffice at all heights. -/
def Poly (A C : ℚ) (F : Counts → ℚ) :=
  ∀ x : ℕ, F (flat x) ≤ A*x+C*x^3

def Pure (C : ℚ) (F : Counts → ℚ) :=
  ∀ x : ℕ, F (flat x) ≤ C*x^3

theorem pure_mono {C D : ℚ} {F : Counts → ℚ} (h : Pure C F)
    (le : C ≤ D) : Pure D F :=
  fun x => le_trans (h x) (mul_le_mul_of_nonneg_right le (by positivity))

end Odd45.Unlimited
