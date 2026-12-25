module

public import Odd45.Simple.Forty

@[expose] public section
set_option autoImplicit false
namespace Odd45.Small

/- A box records the positive depth of its last coordinate, with zeros
   allowed at earlier coordinates. The event of depth zero is universal. -/
inductive Box (Ω : Type) where
  | last (e : Nat) (p : Ω → Bool)
  | more (e : Nat) (p : Ω → Bool) (rest : Box Ω)

variable {Ω : Type}

namespace Box

def key : Box Ω → Word
  | last e _ => [e]
  | more e _ r => e :: key r

theorem key_ne (q : Box Ω) : key q ≠ [] := by cases q <;> simp [key]

def contains : Box Ω → List Ω → Prop
  | _, [] => False
  | last _ p, w::_ => p w = true
  | more _ p r, w::ws => p w = true ∧ contains r ws

def done : Box Ω → Ω → Bool
  | last _ p => p
  | more .. => fun _ => false

def send : Box Ω → Ω → List (Box Ω)
  | last .. => fun _ => []
  | more _ p r => fun w => if p w then [r] else []

end Box

abbrev Space (Ω : Type) := Step → Mean Ω

def quota (l : List Atom) (e : Nat) :=
  total (fun z => if z.index = e then z.wt else 0) l

def Allowed (μ : Mean Ω) (s : Step) (d : Deep) (e : Nat) (b : Ω → Bool) : Prop :=
  let x := (s.c:Rat)*μ.E (bad b)
  (e = 0 ∧ ∀ w, b w = true) ∨
  (e = 1 ∧ x ≤ s.a) ∨
  (e = 2 ∧ x ≤ s.b) ∨ (2 < e ∧ x ≤ quota d.atoms e)

def Valid (M : Space Ω) (τ : Schedule) : List Step → Box Ω → Prop
  | [], _ => False
  | s::_, .last e p => e ≠ 0 ∧ Allowed (M s) s (τ s) e p
  | s::l, .more e p r => Allowed (M s) s (τ s) e p ∧ Valid M τ l r

def unity (i : Word) : Counts := fun j => if j = i then 1 else 0
def vectorAdd (X Y : Counts) : Counts := fun j => X j + Y j

def content : List (Box Ω) → Counts
  | [] => fun _ => 0
  | q::l => vectorAdd (unity q.key) (content l)

def forward (w : Ω) : List (Box Ω) → List (Box Ω)
  | [] => []
  | q::l => q.send w ++ forward w l

def localHit : List (Box Ω) → Ω → Bool
  | [] => fun _ => false
  | q::l => fun x => q.done x || localHit l x

def Covers (l : List (Box Ω)) (n : Nat) : Prop :=
  ∀ w : List Ω, w.length = n → ∃ b ∈ l, b.contains w

theorem content_append (l r : List (Box Ω)) :
    content (l++r) = vectorAdd (content l) (content r) := by
  funext i
  induction l with
  | nil => simp [content,vectorAdd]
  | cons a l ih => simp only [content,vectorAdd,List.cons_append] at *;omega

theorem content_single (q : Box Ω) : content [q] = unity q.key := by
  funext j
  simp [content,vectorAdd]

theorem tails_add (l : List Atom) (X Y : Counts) (i : Word) :
    tailLoad l (vectorAdd X Y) i = tailLoad l X i + tailLoad l Y i := by
  unfold tailLoad
  induction l with
  | nil => simp [total] <;> grind
  | cons a l ih =>
    simp only [total,vectorAdd,Rat.natCast_add] at *
    grind

theorem tails_nonneg (l : List Atom) (X : Counts) (i : Word) : 0 ≤ tailLoad l X i := by
  apply total_nonnegative
  intro a _
  exact Rat.mul_nonneg a.ok Rat.natCast_nonneg

theorem tails_unity (l : List Atom) (e : Nat) (i : Word) :
    tailLoad l (unity (e::i)) i = quota l e := by
  unfold tailLoad quota
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [total,unity,List.cons.injEq, and_true] at *
    rw [ih]
    split <;> simp <;> grind

variable {μ : Mean Ω} {s : Step} {d : Deep} {X X' : Counts}
  {Y Y' : Ω → Counts} {B B' : Ω → Bool} {l : List Atom} {i : Word}

theorem pure_add (h : Pure μ s l X B) (h' : Pure μ s l X' B') :
    Pure μ s l (vectorAdd X X') (fun w => B w || B' w) := by
  have hb : ∀ w, bad (fun x => B x || B' x) w ≤ bad B w + bad B' w := by
    intro w
    cases hA : B w <;> cases hB : B' w <;> simp [bad,hA,hB] <;> grind
  have ht := μ.mono hb
  rw [μ.add] at ht
  have hw := Rat.mul_le_mul_of_nonneg_left ht (Rat.natCast_nonneg (a:=s.c))
  unfold Pure at *
  rw [tails_add]
  simp only [vectorAdd,Rat.natCast_add]
  grind

theorem column_add (h : Column μ s l X Y i) (h' : Column μ s l X' Y' i) :
    Column μ s l (vectorAdd X X') (fun w => vectorAdd (Y w) (Y' w)) i := by
  obtain ⟨f,g,k,he,hf,hg,h1,h2,h3⟩ := h
  obtain ⟨f',g',k',he',hf',hg',h1',h2',h3'⟩ := h'
  refine ⟨fun w => f w+f' w, fun w => g w+g' w,fun w => k w+k' w,?_,?_,?_,?_,?_,?_⟩
  · intro w;simp only [vectorAdd,he,he'];omega
  · intro w; exact Nat.add_le_add (hf w) (hf' w)
  · intro w; exact Nat.add_le_add (hg w) (hg' w)
  · simp only [vectorAdd,Rat.natCast_add]
    rw [μ.add];grind
  · simp only [vectorAdd,Rat.natCast_add]
    rw [μ.add];grind
  · simp only [Rat.natCast_add]
    rw [μ.add,tails_add];grind

theorem pure_empty (μ : Mean Ω) (s : Step) (l : List Atom) (X : Counts) :
    Pure μ s l X (fun _ => false) := by
  unfold Pure
  have h1 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=s.a)) (Rat.natCast_nonneg (a:=X [1]))
  have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=s.b)) (Rat.natCast_nonneg (a:=X [2]))
  have h3 := tails_nonneg l X []
  rw [show bad (fun _ : Ω => false) = (fun _ => 0) by rfl,μ.const];grind

theorem column_empty (μ : Mean Ω) (s : Step) (l : List Atom) (X : Counts)
    (Y : Ω → Counts) (i : Word) (h : ∀ w, Y w i = X (0::i)) : Column μ s l X Y i := by
  have h1 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=s.a)) (Rat.natCast_nonneg (a:=X (1::i)))
  have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=s.b)) (Rat.natCast_nonneg (a:=X (2::i)))
  have h3 := tails_nonneg l X i
  refine ⟨fun _ => 0,fun _ => 0,fun _ => 0,h,by simp,by simp,?_,?_,?_⟩ <;>
    rw [μ.const] <;> grind

theorem pure_unit (e : Nat) (b : Ω → Bool) (hn : e ≠ 0)
    (h : Allowed μ s d e b) : Pure μ s d.atoms (unity [e]) b := by
  have h0 := tails_nonneg d.atoms (unity [e]) []
  unfold Pure
  rcases h with ⟨h,_⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨hv,h⟩
  · contradiction
  · simp [unity] at *
    grind
  · simp [unity] at *
    grind
  · rw [tails_unity]
    have hs : 1 ≠ e := by omega
    have hs2 : 2 ≠ e := by omega
    simp [unity,hs,hs2] <;> grind
end Odd45.Small
