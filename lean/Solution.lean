module

public import Corners.Main
public import Algorithm.Final

/-!
# The proved statements

`Challenge.lean` states the two theorems with nothing but Mathlib and the definitions they need.  Here the
same statements are derived from the full proofs (`Corners/Main.lean` and `Algorithm/Final.lean`).
-/

@[expose] public section

theorem vertex_guards_polygon_with_holes
    (h : ℕ) (C : Fin (h + 1) → Corners.Polygon) (P : Set (ℝ × ℝ)) (hP : Corners.IsRegion C P) :
    ∃ G : Finset (ℝ × ℝ),
      (∀ g ∈ G, ∃ i j, g = (C i).corner j) ∧
      G.card ≤ ((∑ i, (C i).N) + h) / 3 ∧
      ∀ x ∈ P, ∃ g ∈ G, segment ℝ g x ⊆ P :=
  Corners.art_gallery_corner_guards h C P hP

theorem vertex_guards_in_polynomial_time :
    ∃ (p : Algorithm.Prog) (c d : ℕ),
      ∀ (h : ℕ) (C : Fin (h + 1) → Corners.Polygon) (P : Set (ℝ × ℝ)), Corners.IsRegion C P →
        ∃ (s : Algorithm.State) (t : ℕ),
          Algorithm.Run (Algorithm.corners C) (c * (∑ i, (C i).N) ^ d) p (Algorithm.start C) s t ∧
          t ≤ c * (∑ i, (C i).N) ^ d ∧ Algorithm.GoodOutput C P s :=
  Algorithm.polynomial
