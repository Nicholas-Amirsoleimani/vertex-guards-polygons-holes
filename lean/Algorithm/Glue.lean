module

public import Algorithm.Ears
public import Algorithm.CpxPoly

/-!
# The triangles, glued along their sides

Not needed to read the final theorem.  From the list of the triangles to the complexes for the recursion.
Side `3 i + j` starts at corner `j` of the triangle `i`; two sides are glued if one is the other turned round.
Every connected part gets a complex and a root, the smallest number of a side in it (`starts`).  All
complexes use the same tables; only the list `A` of the sides in use is different.
-/

@[expose] public section

namespace Algorithm

open Corners

/-- The sides of the triangles, as pairs of corners. -/
def dU (T : List Tri) : List (ℕ × ℕ) := T.flatMap sd

/-- The next side of the same triangle, for `m` triangles. -/
def dN (m : ℕ) : List ℕ := (List.range m).flatMap fun i => [3 * i + 1, 3 * i + 2, 3 * i]

/-- The side to which a side is glued; the side itself if there is none. -/
def dL (U : List (ℕ × ℕ)) : List ℕ :=
  (List.range U.length).map fun z => ((List.range U.length).find? fun y =>
    decide (U.getD y (0, 0) = ((U.getD z (0, 0)).2, (U.getD z (0, 0)).1))).getD z

/-- One round: `M` is a table with 1 for the sides that are reached. -/
def grow (nx lk M : List ℕ) : List ℕ :=
  (List.range nx.length).map fun b => if gt M b = 1 ∨ ((List.range nx.length).any fun a =>
    decide (gt M a = 1) && (decide (gi nx a = b) || decide (gi lk a = b))) = true then 1 else 0

/-- The table of the sides that are joined to `d`. -/
def reached (nx lk : List ℕ) (d : ℕ) : List ℕ :=
  (grow nx lk)^[nx.length] ((List.range nx.length).map fun b => if b = d then 1 else 0)

/-- The sides that are joined to `d`, in increasing order. -/
def part (nx lk : List ℕ) (d : ℕ) : List ℕ :=
  (List.range nx.length).filter fun b => decide (gt (reached nx lk d) b = 1)

/-- The smallest side of every connected part. -/
def roots (nx lk : List ℕ) : List ℕ :=
  (List.range nx.length).filter fun d => (part nx lk d).all fun e => decide (d ≤ e)

/-- The complex of the part of `d`: a row for EVERY side, and the list of the sides in use.  The name of a
vertex is the number of its corner, and the direction of a side goes from its start to its end. -/
def mkCpx (nx lk : List ℕ) (U : List (ℕ × ℕ)) (d : ℕ) : Cpx where
  A := part nx lk d
  T := (List.range nx.length).map fun z =>
    (gi nx z, gi lk z, (U.getD z (0, 0)).1, U.getD z (0, 0), 0, 0)
  o := false

/-- One complex and one root for every connected part of the triangles `T`. -/
def startsOf (T : List Tri) : List (Cpx × ℕ) :=
  (roots (dN T.length) (dL (dU T))).map fun d => (mkCpx (dN T.length) (dL (dU T)) (dU T) d, d)

/-- **One complex and one root for every connected part of the region.** -/
def starts (I : Input) : List (Cpx × ℕ) := startsOf (triang I)

/-! ## They are polynomial -/

@[fun_prop] theorem poly_dU : Poly dU := by poly [dU, sd]
@[fun_prop] theorem poly_dN : Poly dN := by poly [dN]
@[fun_prop] theorem poly_dL : Poly dL := by poly [dL]
@[fun_prop] theorem poly_grow : Poly fun p : List ℕ × List ℕ × List ℕ => grow p.1 p.2.1 p.2.2 := by
  poly [grow]

@[fun_prop] theorem poly_reached : Poly fun p : List ℕ × List ℕ × ℕ => reached p.1 p.2.1 p.2.2 := by
  unfold reached
  refine .iterate_inv' (fun p _ M => (∀ a ∈ M, a ≤ 1) ∧ M.length ≤ p.1.length)
    (fun p => (1 + 2) * p.1.length + 1) (fun p => ⟨fun a ha => ?_, by simp⟩)
    (fun p i M _ _ => ⟨fun a ha => ?_, by simp [grow]⟩) fun p i M _ h => size_nat_list_le h.1 h.2
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    split_ifs <;> simp
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    split_ifs <;> simp

@[fun_prop] theorem poly_part : Poly fun p : List ℕ × List ℕ × ℕ => part p.1 p.2.1 p.2.2 := by
  poly [part]
@[fun_prop] theorem poly_roots : Poly fun p : List ℕ × List ℕ => roots p.1 p.2 := by poly [roots]
@[fun_prop] theorem poly_mkCpx : Poly fun p : List ℕ × List ℕ × List (ℕ × ℕ) × ℕ =>
    mkCpx p.1 p.2.1 p.2.2.1 p.2.2.2 := by poly [mkCpx]
@[fun_prop] theorem poly_startsOf : Poly startsOf := by poly [startsOf]
@[fun_prop] theorem poly_starts : Poly starts := by poly [starts]

end Algorithm
