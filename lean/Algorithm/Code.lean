module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic

/-!
# A small language of functions, with costs

Not needed to read the final theorem.  The algorithm is written as ordinary Lean functions on numbers,
pairs and lists.  `Poly f` says that `f` is the value of a `Code` whose cost, whose largest number and
whose result are bounded by a power of the size of the argument.  `Algorithm/Compile.lean` turns a
`Code` into a program of the machine of `Algorithm/Machine.lean`.
-/

@[expose] public section

namespace Algorithm

/-- The types of the language. -/
inductive Ty
  | nat
  | prod (σ τ : Ty)
  | list (σ : Ty)

/-- The values of a type. -/
@[reducible] def Ty.Val : Ty → Type
  | nat => ℕ
  | prod σ τ => σ.Val × τ.Val
  | list σ => List σ.Val

/-- The size of a value; a number counts as large as it is. -/
def Ty.size : (σ : Ty) → σ.Val → ℕ
  | nat, n => n + 1
  | prod σ τ, x => σ.size x.1 + τ.size x.2 + 1
  | list σ, l => (l.map fun a => σ.size a + 1).sum + 1

/-- The largest number in a value. -/
def Ty.top : (σ : Ty) → σ.Val → ℕ
  | nat, n => n
  | prod σ τ, x => max (σ.top x.1) (τ.top x.2)
  | list σ, l => (l.map σ.top).foldr max 0

/-- Functions from values of `σ` to values of `τ`. -/
inductive Code : Ty → Ty → Type
  | id {σ} : Code σ σ
  | comp {σ τ ρ} (g : Code τ ρ) (f : Code σ τ) : Code σ ρ
  | num {σ} (n : ℕ) : Code σ .nat
  | fst {σ τ} : Code (.prod σ τ) σ
  | snd {σ τ} : Code (.prod σ τ) τ
  | pair {σ τ ρ} (f : Code σ τ) (g : Code σ ρ) : Code σ (.prod τ ρ)
  | add : Code (.prod .nat .nat) .nat
  | sub : Code (.prod .nat .nat) .nat
  /-- if `(c x).1 < (c x).2` then `f x` else `g x` -/
  | ifLess {σ τ} (c : Code σ (.prod .nat .nat)) (f g : Code σ τ) : Code σ τ
  | nil {σ τ} : Code σ (.list τ)
  | cons {σ} : Code (.prod σ (.list σ)) (.list σ)
  /-- `([], x) ↦ f x`, `(a :: l, x) ↦ g ((a, l), x)` -/
  | case {α σ τ} (f : Code σ τ) (g : Code (.prod (.prod α (.list α)) σ) τ) :
      Code (.prod (.list α) σ) τ
  /-- `(n, x) ↦ f (f (… x))`, `n` times -/
  | iter {τ} (f : Code τ τ) : Code (.prod .nat τ) τ
  /-- `(l, x) ↦ l.foldl f x` -/
  | fold {σ τ} (f : Code (.prod τ σ) τ) : Code (.prod (.list σ) τ) τ

namespace Code

/-- The value. -/
def eval : {σ τ : Ty} → Code σ τ → σ.Val → τ.Val
  | _, _, id, x => x
  | _, _, comp g f, x => g.eval (f.eval x)
  | _, _, num n, _ => n
  | _, _, fst, x => x.1
  | _, _, snd, x => x.2
  | _, _, pair f g, x => (f.eval x, g.eval x)
  | _, _, add, x => x.1 + x.2
  | _, _, sub, x => x.1 - x.2
  | _, _, ifLess c f g, x => if (c.eval x).1 < (c.eval x).2 then f.eval x else g.eval x
  | _, _, nil, _ => []
  | _, _, cons, x => x.1 :: x.2
  | _, _, case f g, x => match x.1 with
      | [] => f.eval x.2
      | a :: l => g.eval ((a, l), x.2)
  | _, _, iter f, x => f.eval^[x.1] x.2
  | _, _, fold f, x => x.1.foldl (fun s a => f.eval (s, a)) x.2

/-- The number of steps. -/
def cost : {σ τ : Ty} → Code σ τ → σ.Val → ℕ
  | _, _, comp g f, x => f.cost x + g.cost (f.eval x) + 1
  | _, _, pair f g, x => f.cost x + g.cost x + 1
  | _, _, ifLess c f g, x => c.cost x +
      (if (c.eval x).1 < (c.eval x).2 then f.cost x else g.cost x) + 1
  | _, _, case f g, x => (match x.1 with
      | [] => f.cost x.2
      | a :: l => g.cost ((a, l), x.2)) + 1
  | _, _, iter f, x => ((List.range x.1).map fun i => f.cost (f.eval^[i] x.2) + 1).sum + 1
  | _, _, fold f, x => (x.1.foldl (fun (s : _ × ℕ) a =>
      (f.eval (s.1, a), s.2 + f.cost (s.1, a) + 1)) (x.2, 0)).2 + 1
  | _, _, _, _ => 1

/-- The largest number that is computed on the way. -/
def peak : {σ τ : Ty} → Code σ τ → σ.Val → ℕ
  | _, _, comp g f, x => max (f.peak x) (g.peak (f.eval x))
  | _, _, num n, _ => n
  | _, _, pair f g, x => max (f.peak x) (g.peak x)
  | _, _, add, x => x.1 + x.2
  | _, _, ifLess c f g, x => max (c.peak x)
      (if (c.eval x).1 < (c.eval x).2 then f.peak x else g.peak x)
  | _, _, case f g, x => match x.1 with
      | [] => f.peak x.2
      | a :: l => g.peak ((a, l), x.2)
  | _, _, iter f, x => ((List.range x.1).map fun i => f.peak (f.eval^[i] x.2)).foldr max 0
  | _, _, fold f, x => (x.1.foldl (fun (s : _ × ℕ) a =>
      (f.eval (s.1, a), max s.2 (f.peak (s.1, a)))) (x.2, 0)).2
  | _, _, _, _ => 0

end Code

/-- How a Lean type is written in the language. -/
class Enc (α : Type) where
  ty : Ty
  enc : α → ty.Val
  inj : Function.Injective enc

export Enc (enc)

/-- The size of `a`, as it is written in the language. -/
def size {α : Type} [Enc α] (a : α) : ℕ := (Enc.ty α).size (enc a)

instance : Enc ℕ := ⟨.nat, fun n => n, fun _ _ h => h⟩
instance {α β : Type} [Enc α] [Enc β] : Enc (α × β) :=
  ⟨.prod (Enc.ty α) (Enc.ty β), fun x => (enc x.1, enc x.2), fun x y h =>
    Prod.ext (Enc.inj (congrArg Prod.fst h)) (Enc.inj (congrArg Prod.snd h))⟩
instance {α : Type} [Enc α] : Enc (List α) :=
  ⟨.list (Enc.ty α), fun l => l.map enc, List.map_injective_iff.2 Enc.inj⟩
instance : Enc Bool := ⟨.nat, fun b => if b then 1 else 0, by intro a b; cases a <;> cases b <;> simp⟩
instance {α : Type} [Enc α] : Enc (Option α) :=
  ⟨.list (Enc.ty α), fun o => o.toList.map enc, fun a b h => by
    have := List.map_injective_iff.2 (Enc.inj (α := α)) h
    cases a <;> cases b <;> simp_all⟩
instance {n : ℕ} : Enc (Fin n) := ⟨.nat, fun i => i.1, fun _ _ h => Fin.ext h⟩

/-- `f` has a code whose cost, whose numbers and whose result are bounded by a power of the size. -/
def Poly {α β : Type} [Enc α] [Enc β] (f : α → β) : Prop :=
  ∃ (c : Code (Enc.ty α) (Enc.ty β)) (k : ℕ), ∀ a : α,
    c.eval (enc a) = enc (f a) ∧ c.cost (enc a) ≤ (size a + 2) ^ k ∧
      c.peak (enc a) ≤ (size a + 2) ^ k ∧ size (f a) ≤ (size a + 2) ^ k

end Algorithm
