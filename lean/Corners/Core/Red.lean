module

public import Corners.Core.Ans

/-! # The reductions

`Red S d k` says that one of three steps leads from `S`, with the root `d` and the number `k`, to smaller
complexes. The files after this one show: if no reduction applies to any complex that can be reached by allowed
flips, there is a fragment that can be replaced. `Sound.lean` shows that each step is right: good answers for the
smaller complexes give a good answer for `S`.

1. `S` is one triangle.
2. At most one link leads from a part to the rest.
3. **The cut step** `(Q, A)`: the triangles `Q` are taken out, the vertices `A` become guards. The rest falls into
  components; each of them gets a demand at every copy of a vertex of `A`. In a part a vertex can have several
  copies; the fan of a copy begins at a wall, so the copies of `v` are the walls that start at `v`.
  `CutOK` says that the step is right, `Cheap` that it needs at most `k` guards: the copies of a vertex become one
  vertex again. All terms of `Cheap` are natural numbers and nothing is subtracted.

Only few pairs `(Q, A)` are tried (`Tries`): `A` has at most two vertices, and `Q` is one triangle, or all triangles
that count for a vertex `z` (`full z`), or two neighbors and `full v` for the vertex `v` of the second one that
does not lie on the common side. -/

@[expose] public section

noncomputable section

namespace Corners

/-! ## The number of flips -/

/-- at most `n` allowed flips lead from `S` to `T` -/
inductive ReachN {D V : Type} [DecidableEq D] (r : Rule V) (d : D) (S : Reg D V) : ℕ → Reg D V → Prop
  | refl (n : ℕ) : ReachN r d S n S
  | step {n : ℕ} {T : Reg D V} {x : D} (h : ReachN r d S n T) (hf : T.Flp x) (hx : T.Free d x) :
      ReachN r d S (n + 1) (T.flip r x)

section ReachN
variable {D V : Type} [DecidableEq D] {S T U : Reg D V} {r : Rule V} {d : D} {m n o : ℕ} {ln : V → ℕ}

theorem ReachN.reach (h : ReachN r d S n T) : Reach r d S T := by
  induction h with
  | refl n => exact .refl
  | step _ hf hx ih => exact .step ih hf hx

theorem ReachN.mono (h : ReachN r d S m T) (hn : m ≤ n) : ReachN r d S n T := by
  induction h generalizing n with
  | refl m => exact .refl n
  | step _ hf hx ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact .step (ih (by omega)) hf hx

theorem ReachN.trans (h : ReachN r d S m U) (k : ReachN r d U n T) : ReachN r d S (m + n) T := by
  induction k with
  | refl n => exact h.mono (Nat.le_add_right m n)
  | step _ hf hx ih => exact .step ih hf hx

/-- first one flip, then at most `n` -/
theorem ReachN.cons (h : ReachN r d S 1 U) (k : ReachN r d U n T) : ReachN r d S (n + 1) T :=
  (Nat.add_comm 1 n) ▸ h.trans k

theorem Reach.reachN (h : Reach r d S T) : ∃ n, ReachN r d S n T := by
  induction h with
  | refl => exact ⟨0, .refl 0⟩
  | step _ hf hx ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .step hn hf hx⟩

theorem reachN_zero : ReachN r d S 0 T ↔ T = S :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .refl 0⟩

theorem reachN_succ : ReachN r d S (n + 1) T ↔
    ReachN r d S n T ∨ ∃ U x, ReachN r d S n U ∧ U.Flp x ∧ U.Free d x ∧ T = U.flip r x := by
  constructor
  · intro h
    cases h with
    | refl _ => exact Or.inl (.refl n)
    | step h hf hx => exact Or.inr ⟨_, _, h, hf, hx, rfl⟩
  · rintro (h | ⟨U, x, h, hf, hx, rfl⟩)
    · exact h.mono (Nat.le_succ n)
    · exact .step h hf hx

/-- without demands at vertices, allowed flips are allowed flips in the mirror -/
theorem ReachN.mir (h : S.Piece ln o) (ha : ∀ x ∈ S.A, S.am x = 0) (R : ReachN r d S n T) :
    ReachN r.mir d S.mir n T.mir := by
  induction R with
  | refl n => exact .refl n
  | @step n U z hU hf hx ih =>
    obtain ⟨pU, eA, eam, -⟩ := Reach.mir_all h ha hU.reach
    have e : (U.flip r z).mir = U.mir.flip r.mir z := Reg.mir_flip pU hf fun x hx => by
      rw [eA] at hx
      rw [eam]
      exact ha x hx
    rw [e]
    exact .step ih ((Reg.mir_flp pU.toGlued hf.1.1).2 hf) (Reg.Free.mir pU.toGlued hf.1 hx)

/-- back from the mirror -/
theorem ReachN.of_mir (h : S.Piece ln o) (ha : ∀ x ∈ S.A, S.am x = 0) (R : ReachN r.mir d S.mir n T) :
    ReachN r d S n T.mir := by
  have h1 := R.mir (h.mir ha) (Reg.mir_am_zero h.toGlued ha)
  rwa [Rule.mir_mir, Reg.mir_mir] at h1

end ReachN

namespace Reg

section Defs
variable {D V : Type} [DecidableEq D] (S : Reg D V)

/-- the components of the part `Y` -/
def comps (Y : Finset D) : Finset (Finset D) := Y.image fun x => (S.res Y).cmp x

open Classical in
/-- one demand at every copy of a vertex of `A` in the component `C`; it stands on the wall of `C` where the fan
of the copy begins -/
def dem (C : Finset D) (A : Finset V) (x : D) : ℕ := if (S.res C).Wall x ∧ S.org x ∈ A then 1 else 0

/-- the number of copies of the vertices of `A` in the component `C` -/
def cops (C : Finset D) (A : Finset V) : ℕ := ∑ x ∈ C, S.dem C A x

/-- `⌊w / 3⌋` for the weight `w` of the component `C` with these demands -/
def share (C : Finset D) (A : Finset V) : ℕ := ((S.res C).val6 + 12 * S.cops C A + 6) / 18

/-- the cut step `(Q, A)` needs at most `k` guards -/
def Cheap (k : ℕ) (Q : Finset D) (A : Finset V) : Prop :=
  ∑ C ∈ S.comps (S.A \ Q), S.share C A + A.card ≤ k + ∑ C ∈ S.comps (S.A \ Q), S.cops C A

/-- whatever the answers for the components are, the triangle of `y` will be hit: it is taken out and has a vertex
in `A`, or it is the root or a leaf of the rest -/
def Sure (d : D) (Q : Finset D) (A : Finset V) (y : D) : Prop :=
  (y ∈ Q ∧ S.Hit A y) ∨ (y ∈ S.A \ Q ∧ (d ∈ S.tri y ∨ (S.res (S.A \ Q)).Leaf y))

/-- The cut step `(Q, A)` is right: every triangle of `Q` has a vertex in `A`, or it is neither the root nor a leaf
and is supported by triangles that will be hit; and `A` satisfies the demands on the sides of `Q` -/
structure CutOK (d : D) (Q : Finset D) (A : Finset V) : Prop where
  ts : S.TSet Q
  hit : ∀ x ∈ Q, S.Hit A x ∨ (d ∉ S.tri x ∧ ¬ S.Leaf x ∧
    ((∃ y ∈ S.tri x, S.Flp y ∧ S.Sure d Q A (S.lk y)) ∨
      ∃ y ∈ S.tri x, S.Mk y ∧ S.Mk (S.rot y) ∧ S.Sure d Q A (S.lk y) ∧ S.Sure d Q A (S.rot y)))
  dm : ∀ x ∈ Q, 0 < S.dm x → S.org x ∈ A ∨ S.dst x ∈ A
  am : ∀ x ∈ Q, 0 < S.am x → S.org x ∈ A

open Classical in
/-- the triangles that count for the vertex `z`: the plain ones with the apex `z`, and those with a loaded wall
that ends or begins at `z` -/
def full (z : V) : Finset D :=
  S.A.filter fun x => ∃ y ∈ S.tri x, S.org y = z ∧
    ((S.Wall (S.nx y) ∧ S.dm (S.nx y) = 0) ∨ 0 < S.dm y ∨ 0 < S.dm (S.pv y))

/-- the sets of triangles that are taken out in a cut step; `full z` can be empty, and then nothing gets smaller -/
def Tries (Q : Finset D) : Prop :=
  Q.Nonempty ∧ ∃ c ∈ S.A, Q = S.tri c ∨ Q = S.full (S.org c) ∨
    (S.Link c ∧ Q = S.tri c ∪ S.tri (S.lk c) ∪ S.full (S.org (S.pv (S.lk c))))

/-- one of the three steps applies to `S` itself, with the root `d` and the number `k` -/
def Red0 (d : D) (k : ℕ) : Prop :=
  S.tri d = S.A ∨
  (∃ B, S.TSet B ∧ B.Nonempty ∧ B ≠ S.A ∧ (S.exits B).card ≤ 1) ∨
  ∃ (Q : Finset D) (A : Finset V), S.Tries Q ∧ A.card ≤ 2 ∧ (∀ a ∈ A, ∃ x ∈ S.A, S.org x = a) ∧
    S.CutOK d Q A ∧ S.Cheap k Q A

/-- **A reduction applies** to `S` or to its mirror image, with the root `d` and the number `k` -/
def Red (d : D) (k : ℕ) : Prop := S.Red0 d k ∨ S.mir.Red0 d k

end Defs

end Reg
end Corners
