module

public import Algorithm.Ways

/-!
# Cutting off ears with the three questions

Not needed to read the final theorem.  A list of directed edges, the region on their left, is what is left of
the region.  `picks` lists the choices of `Pick` (`Plane/Peel.lean`), said with the three questions; the first
one is cut off (`cutW`).  `triang I` is the list of the triangles `(v, w, z)`, counterclockwise.
-/

@[expose] public section

namespace Algorithm

open Corners

/-- A triangle: the numbers of its corners, counterclockwise. -/
abbrev Tri := ℕ × ℕ × ℕ

/-- The three sides of a triangle. -/
def sd {α : Type} (t : α × α × α) : List (α × α) := [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

/-- An edge starts at `c`. -/
def onW (W : List (ℕ × ℕ)) (c : ℕ) : Bool := W.any fun e => decide (e.1 = c)

/-- Corner `c` lies in the closed triangle `a b d`. -/
def inT (I : Input) (a b d c : ℕ) : Bool := !tn I a c a b && !tn I b c b d && !tn I d c d a

/-- `v` is the first corner from the left with an edge. -/
def isV (I : Input) (W : List (ℕ × ℕ)) (v : ℕ) : Bool :=
  onW W v && W.all fun e => lX I v e.1 || (!lX I e.1 v && !lY I e.1 v)

/-- `u` lies to the left of `v w`, and no edge at `v` lies between `v w` and `v u`. -/
def isU (I : Input) (W : List (ℕ × ℕ)) (v w u : ℕ) : Bool :=
  tn I v w v u && W.all fun e =>
    (!decide (e.1 = v) || !tn I v w v e.2 || !tn I v e.2 v u) &&
    (!decide (e.2 = v) || !tn I v w v e.1 || !tn I v e.1 v u)

/-- `z` lies in the triangle `v w u`; no corner there is seen from `w` at a smaller angle, and none lies in
the triangle `v w z`. -/
def isZ (I : Input) (W : List (ℕ × ℕ)) (v w u z : ℕ) : Bool :=
  !decide (z = v) && !decide (z = w) && inT I v w u z && W.all fun e =>
    decide (e.1 = v) || decide (e.1 = w) || !inT I v w u e.1 ||
      (!tn I w z w e.1 && (decide (e.1 = z) || !inT I v w z e.1))

/-- The choices for `u` and `z` with the edge `v w`. -/
def picks2 (I : Input) (n : ℕ) (W : List (ℕ × ℕ)) (v w : ℕ) : List Tri :=
  ((List.range n).filter fun u => decide ((u, v) ∈ W) && isU I W v w u).flatMap fun u =>
    ((List.range n).filter fun z => onW W z && isZ I W v w u z).map fun z => (v, w, z)

/-- All choices. -/
def picks (I : Input) (n : ℕ) (W : List (ℕ × ℕ)) : List Tri :=
  ((List.range n).filter fun v => isV I W v).flatMap fun v =>
    ((List.range n).filter fun w => decide ((v, w) ∈ W)).flatMap fun w => picks2 I n W v w

/-- The edges after the triangle is cut off (`peelW`, `Plane/Step.lean`). -/
def cutW (W : List (ℕ × ℕ)) (t : Tri) : List (ℕ × ℕ) :=
  (W.filter fun e =>
      !(decide (e = (t.1, t.2.1)) || decide (e = (t.2.1, t.2.2)) || decide (e = (t.2.2, t.1)))) ++
    [(t.2.2, t.2.1), (t.1, t.2.2)].filter fun e => decide ((e.2, e.1) ∉ W)

/-- One step: the edges that are left, and the triangles so far. -/
def peel1 (I : Input) (n : ℕ) (s : List (ℕ × ℕ) × List Tri) : List (ℕ × ℕ) × List Tri :=
  match picks I n s.1 with
  | [] => s
  | t :: _ => (cutW s.1 t, s.2 ++ [t])

/-- The directed edges of the polygons. -/
def edgL (I : Input) : List (ℕ × ℕ) := (List.range I.1.sum).map fun k => (k, gt (sgL I) k)

/-- **The triangles.** -/
def triang (I : Input) : List Tri :=
  ((peel1 I I.1.sum)^[I.1.sum + 2 * I.1.length] (edgL I, [])).2

/-! ## They are polynomial -/

@[fun_prop] theorem poly_onW : Poly fun p : List (ℕ × ℕ) × ℕ => onW p.1 p.2 := by poly [onW]
@[fun_prop] theorem poly_inT : Poly fun p : Input × ℕ × ℕ × ℕ × ℕ =>
    inT p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by poly [inT]
@[fun_prop] theorem poly_isV : Poly fun p : Input × List (ℕ × ℕ) × ℕ => isV p.1 p.2.1 p.2.2 := by
  poly [isV]
@[fun_prop] theorem poly_isU : Poly fun p : Input × List (ℕ × ℕ) × ℕ × ℕ × ℕ =>
    isU p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by poly [isU]
@[fun_prop] theorem poly_isZ : Poly fun p : Input × List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ =>
    isZ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by poly [isZ]
@[fun_prop] theorem poly_picks2 : Poly fun p : Input × ℕ × List (ℕ × ℕ) × ℕ × ℕ =>
    picks2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by poly [picks2]
@[fun_prop] theorem poly_picks : Poly fun p : Input × ℕ × List (ℕ × ℕ) => picks p.1 p.2.1 p.2.2 := by
  poly [picks]
@[fun_prop] theorem poly_cutW : Poly fun p : List (ℕ × ℕ) × Tri => cutW p.1 p.2 := by poly [cutW]
@[fun_prop] theorem poly_edgL : Poly edgL := by poly [edgL]

@[fun_prop] theorem poly_peel1 : Poly fun p : Input × ℕ × List (ℕ × ℕ) × List Tri =>
    peel1 p.1 p.2.1 p.2.2 := by poly [peel1]

theorem mem_picks {I : Input} {n : ℕ} {W : List (ℕ × ℕ)} {t : Tri} : t ∈ picks I n W ↔
    ∃ v < n, ∃ w < n, ∃ u < n, ∃ z < n, t = (v, w, z) ∧ isV I W v = true ∧ (v, w) ∈ W ∧ (u, v) ∈ W ∧
      isU I W v w u = true ∧ onW W z = true ∧ isZ I W v w u z = true := by
  simp only [picks, picks2, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨v, ⟨h1, h2⟩, w, ⟨h3, h4⟩, u, ⟨h5, h6, h7⟩, z, ⟨h8, h9, h10⟩, rfl⟩
    exact ⟨v, h1, w, h3, u, h5, z, h8, rfl, h2, h4, h6, h7, h9, h10⟩
  · rintro ⟨v, h1, w, h3, u, h5, z, h8, rfl, h2, h4, h6, h7, h9, h10⟩
    exact ⟨v, ⟨h1, h2⟩, w, ⟨h3, h4⟩, u, ⟨h5, h6, h7⟩, z, ⟨h8, h9, h10⟩, rfl⟩

/-- A step makes the state longer by at most a constant times `n`. -/
theorem size_peel1 (I : Input) (n : ℕ) (s : List (ℕ × ℕ) × List Tri) :
    size (peel1 I n s) ≤ size s + (7 * n + 7) := by
  unfold peel1
  split
  · omega
  · rename_i t l h
    obtain ⟨v, hv, w, hw, u, -, z, hz, rfl, -⟩ := mem_picks.1 (show t ∈ picks I n s.1 by
      rw [h]; exact List.mem_cons_self)
    have h1 := size_filter_le
      (fun e => !(decide (e = (v, w)) || decide (e = (w, z)) || decide (e = (z, v)))) s.1
    have h2 := size_filter_le (fun e : ℕ × ℕ => decide ((e.2, e.1) ∉ s.1)) [(z, w), (v, z)]
    have h3 := size_append
      (s.1.filter fun e => !(decide (e = (v, w)) || decide (e = (w, z)) || decide (e = (z, v))))
      ([(z, w), (v, z)].filter fun e : ℕ × ℕ => decide ((e.2, e.1) ∉ s.1))
    have h4 := size_append s.2 [(v, w, z)]
    have h5 : size (cutW s.1 (v, w, z)) + 1 ≤ size s.1 + size [(z, w), (v, z)] := by
      change size
        ((s.1.filter fun e => !(decide (e = (v, w)) || decide (e = (w, z)) || decide (e = (z, v)))) ++
          [(z, w), (v, z)].filter fun e : ℕ × ℕ => decide ((e.2, e.1) ∉ s.1)) + 1 ≤ _
      omega
    simp only [size_cons, size_nil, size_pair, size_nat, size_prod s] at h4 h5 ⊢
    omega

@[fun_prop] theorem poly_triang : Poly triang := by
  unfold triang
  exact Poly.snd (.iterate_grow' (fun I => 7 * I.1.sum + 7) fun I s => size_peel1 I _ s)

end Algorithm
