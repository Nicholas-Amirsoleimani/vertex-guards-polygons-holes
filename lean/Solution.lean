module

public import Corners.Main

/-!
# The proved statement

`Challenge.lean` states the theorem with nothing but Mathlib and the definitions it needs.  Here the
same statement is derived from the full proof (`Corners/Main.lean`).
-/

@[expose] public section

theorem vertex_guards_polygon_with_holes
    (h : ℕ) (C : Fin (h + 1) → Corners.Polygon) (P : Set (ℝ × ℝ)) (hP : Corners.IsRegion C P) :
    ∃ G : Finset (ℝ × ℝ),
      (∀ g ∈ G, ∃ i j, g = (C i).corner j) ∧
      G.card ≤ ((∑ i, (C i).N) + h) / 3 ∧
      ∀ x ∈ P, ∃ g ∈ G, segment ℝ g x ⊆ P :=
  Corners.art_gallery_corner_guards h C P hP
