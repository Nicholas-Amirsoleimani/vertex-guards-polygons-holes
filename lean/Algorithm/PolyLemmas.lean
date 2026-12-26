module

public import Algorithm.PolyLemmas4
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Delta
public meta import Lean.Meta.Match.MatcherInfo

/-!
# Tools for `Poly`: the tactic `poly`

Not needed to read the final theorem.  `poly` proves goals `Poly fun a => …` and `PBdd fun a => …`
from the lemmas tagged `@[fun_prop]`; `Algorithm/PolyExamples.lean` explains its use.  At the end the
loops of parts 1 to 3 once more, in the form for users: only the bound for the size is left to show.
-/

public meta section

namespace Algorithm

open Lean Meta Elab Tactic

/-- Writes every `match` of the goal as `casesOn`, for which there are lemmas. -/
elab "unfold_matches" : tactic => liftMetaTactic fun g => do
  let env ← getEnv
  let t ← instantiateMVars (← g.getType)
  let t' ← Core.betaReduce (← deltaExpand t fun n => isMatcherCore env n)
  return [← g.replaceTargetDefEq t']

/-- Proves `Poly fun a => …` and `PBdd fun a => …`; `poly [f, g]` first unfolds `f` and `g`. -/
syntax "poly" (" [" ident,* "]")? : tactic

macro_rules
  | `(tactic| poly) => `(tactic| (try refine Poly.pbdd ?_); unfold_matches; fun_prop)
  | `(tactic| poly [$fs,*]) => do
    let fs := fs.getElems
    `(tactic| (unfold $fs*; poly))

end Algorithm

end

@[expose] public section

namespace Algorithm

variable {α β σ : Type} [Enc α] [Enc β] [Enc σ]

section Iterate

variable {n : α → ℕ} {x : α → σ} {g : α → σ → σ}

/-- `Poly.iterate`: `B a` bounds the size of all states on the way. -/
theorem Poly.iterate' (B : α → ℕ) (h : ∀ a i, i ≤ n a → size ((g a)^[i] (x a)) ≤ B a)
    (hn : Poly n := by poly) (hx : Poly x := by poly)
    (hg : Poly fun p : α × σ => g p.1 p.2 := by poly) (hB : PBdd B := by poly) :
    Poly fun a => (g a)^[n a] (x a) := .iterate hn hx hg hB h

/-- `Poly.iterate_inv`: `I a i s` holds for the state `s` after `i` steps, and bounds its size. -/
theorem Poly.iterate_inv' (I : α → ℕ → σ → Prop) (B : α → ℕ) (h0 : ∀ a, I a 0 (x a))
    (h1 : ∀ a i s, i < n a → I a i s → I a (i + 1) (g a s))
    (h2 : ∀ a i s, i ≤ n a → I a i s → size s ≤ B a)
    (hn : Poly n := by poly) (hx : Poly x := by poly)
    (hg : Poly fun p : α × σ => g p.1 p.2 := by poly) (hB : PBdd B := by poly) :
    Poly fun a => (g a)^[n a] (x a) := .iterate_inv I hn hx hg hB h0 h1 h2

/-- `Poly.iterate_grow`: a step adds at most `C a` to the size of the state. -/
theorem Poly.iterate_grow' (C : α → ℕ) (h : ∀ a s, size (g a s) ≤ size s + C a)
    (hn : Poly n := by poly) (hx : Poly x := by poly)
    (hg : Poly fun p : α × σ => g p.1 p.2 := by poly) (hC : PBdd C := by poly) :
    Poly fun a => (g a)^[n a] (x a) := .iterate_grow hn hx hg hC h

end Iterate

section Fold

variable {l : α → List β} {x : α → σ} {g : α → σ → β → σ} {g' : α → β → σ → σ}

/-- `Poly.foldl`: `B a` bounds the size of all states on the way. -/
theorem Poly.foldl' (B : α → ℕ) (h : ∀ a l', l' <+: l a → size (l'.foldl (g a) (x a)) ≤ B a)
    (hl : Poly l := by poly) (hx : Poly x := by poly)
    (hg : Poly fun p : α × σ × β => g p.1 p.2.1 p.2.2 := by poly) (hB : PBdd B := by poly) :
    Poly fun a => (l a).foldl (g a) (x a) := .foldl hl hx hg hB h

/-- `Poly.foldl_inv`: `I a s` holds for all states `s` on the way, and bounds the size. -/
theorem Poly.foldl_inv' (I : α → σ → Prop) (B : α → ℕ) (h0 : ∀ a, I a (x a))
    (h1 : ∀ a s b, b ∈ l a → I a s → I a (g a s b)) (h2 : ∀ a s, I a s → size s ≤ B a)
    (hl : Poly l := by poly) (hx : Poly x := by poly)
    (hg : Poly fun p : α × σ × β => g p.1 p.2.1 p.2.2 := by poly) (hB : PBdd B := by poly) :
    Poly fun a => (l a).foldl (g a) (x a) := .foldl_inv I hl hx hg hB h0 h1 h2

/-- `Poly.foldl_grow`: the step with `b` adds at most `C a b` to the size of the state. -/
theorem Poly.foldl_grow' (C : α → β → ℕ)
    (h : ∀ a s b, b ∈ l a → size (g a s b) ≤ size s + C a b)
    (hl : Poly l := by poly) (hx : Poly x := by poly)
    (hg : Poly fun p : α × σ × β => g p.1 p.2.1 p.2.2 := by poly)
    (hC : PBdd fun p : α × β => C p.1 p.2 := by poly) :
    Poly fun a => (l a).foldl (g a) (x a) := .foldl_grow hl hx hg hC h

/-- `Poly.foldr`: `B a` bounds the size of all states on the way. -/
theorem Poly.foldr' (B : α → ℕ) (h : ∀ a l', l' <:+ l a → size (l'.foldr (g' a) (x a)) ≤ B a)
    (hl : Poly l := by poly) (hx : Poly x := by poly)
    (hg : Poly fun p : α × β × σ => g' p.1 p.2.1 p.2.2 := by poly) (hB : PBdd B := by poly) :
    Poly fun a => (l a).foldr (g' a) (x a) := .foldr hl hx hg hB h

/-- `Poly.foldr_inv`: `I a s` holds for all states `s` on the way, and bounds the size. -/
theorem Poly.foldr_inv' (I : α → σ → Prop) (B : α → ℕ) (h0 : ∀ a, I a (x a))
    (h1 : ∀ a s b, b ∈ l a → I a s → I a (g' a b s)) (h2 : ∀ a s, I a s → size s ≤ B a)
    (hl : Poly l := by poly) (hx : Poly x := by poly)
    (hg : Poly fun p : α × β × σ => g' p.1 p.2.1 p.2.2 := by poly) (hB : PBdd B := by poly) :
    Poly fun a => (l a).foldr (g' a) (x a) := .foldr_inv I hl hx hg hB h0 h1 h2

/-- `Poly.foldr_grow`: the step with `b` adds at most `C a b` to the size of the state. -/
theorem Poly.foldr_grow' (C : α → β → ℕ)
    (h : ∀ a s b, b ∈ l a → size (g' a b s) ≤ size s + C a b)
    (hl : Poly l := by poly) (hx : Poly x := by poly)
    (hg : Poly fun p : α × β × σ => g' p.1 p.2.1 p.2.2 := by poly)
    (hC : PBdd fun p : α × β => C p.1 p.2 := by poly) :
    Poly fun a => (l a).foldr (g' a) (x a) := .foldr_grow hl hx hg hC h

end Fold

/-- `Poly.nat_rec`: `B a` bounds the size of all states on the way. -/
theorem Poly.nat_rec' {n : α → ℕ} {x : α → σ} {g : α → ℕ → σ → σ} (B : α → ℕ)
    (h : ∀ a i, i ≤ n a → size (Nat.rec (x a) (g a) i : σ) ≤ B a)
    (hn : Poly n := by poly) (hx : Poly x := by poly)
    (hg : Poly fun p : α × ℕ × σ => g p.1 p.2.1 p.2.2 := by poly) (hB : PBdd B := by poly) :
    Poly fun a => (Nat.rec (x a) (g a) (n a) : σ) := .nat_rec hn hx hg hB h

end Algorithm
