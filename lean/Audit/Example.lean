module

public import Plane.Statement
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# First tests of the definitions in `Plane/Statement.lean`

* `Polygon.three_le`, `Polygon.corner_injective`: a polygon has at least three corners, all different.
* `IsRegion.nonempty`: a region is never empty, so a set of guards that sees all of it is never empty.
* `square_isRegion`: a square is a region with `h = 0`, `n = 4`.
* `ring_isRegion`: a square with a square hole is a region with `h = 1`, `n = 8`.

This file uses only the definitions, not the proof of the theorem. More tests are in `Audit/Tests.lean`.
-/

@[expose] public section

namespace Corners

open Set

/-! ### Small facts about every polygon -/

theorem Polygon.N_ne_one (C : Polygon) : C.N ≠ 1 := by
  obtain ⟨N, c, h1, h2, h3⟩ := C
  rintro rfl
  exact h1 0 (congrArg c (Subsingleton.elim _ _))

theorem Polygon.N_ne_two (C : Polygon) : C.N ≠ 2 := by
  obtain ⟨N, c, h1, h2, h3⟩ := C
  rintro rfl
  have e : (0 : ZMod 2) + 1 + 1 = 0 := by decide
  have h := h2 0
  rw [e] at h
  have : c 0 ∈ ({c (0 + 1)} : Set Pt) := by
    rw [← h]; exact ⟨left_mem_segment _ _ _, right_mem_segment _ _ _⟩
  exact h1 0 (by simpa using this)

/-- A polygon with one or two corners does not exist. -/
theorem Polygon.three_le (C : Polygon) : 3 ≤ C.N := by
  have h0 := C.pos.out
  have h1 := C.N_ne_one
  have h2 := C.N_ne_two
  omega

/-- The `N` corners are `N` different points. -/
theorem Polygon.corner_injective (C : Polygon) : Function.Injective C.corner := by
  intro i j hij
  by_contra hne
  by_cases h1 : i + 1 = j
  · exact C.ne_next i (by rw [h1, hij])
  by_cases h2 : j + 1 = i
  · exact C.ne_next j (by rw [h2, hij])
  refine Set.disjoint_left.1 (C.simple i j hne h1 h2) (left_mem_segment _ _ _) ?_
  rw [hij]; exact left_mem_segment _ _ _

theorem Polygon.corner_mem (C : Polygon) (i : ZMod C.N) : C.corner i ∈ C.carrier :=
  mem_iUnion.2 ⟨i, left_mem_segment _ _ _⟩

/-- Corners of different polygons of a region are different points. With `Polygon.corner_injective`: the sum
`n` of the numbers of corners is a number of points. -/
theorem IsRegion.corner_ne {h : ℕ} {C : Fin (h + 1) → Polygon} {P : Set Pt} (H : IsRegion C P)
    {i i' : Fin (h + 1)} (hi : i ≠ i') (j : ZMod (C i).N) (j' : ZMod (C i').N) :
    (C i).corner j ≠ (C i').corner j' := fun e =>
  Set.disjoint_left.1 (H.disjoint i i' hi) ((C i).corner_mem j) (e ▸ (C i').corner_mem j')

theorem IsRegion.nonempty {h : ℕ} {C : Fin (h + 1) → Polygon} {P : Set Pt} (H : IsRegion C P) :
    P.Nonempty := by
  have h1 : (C 0).corner 0 ∈ frontier P := by
    rw [H.boundary]; exact mem_iUnion.2 ⟨0, (C 0).corner_mem 0⟩
  exact ⟨_, H.compact.isClosed.frontier_subset h1⟩

/-- A set of guards that sees all of a region is never empty. -/
theorem IsRegion.guards_nonempty {h : ℕ} {C : Fin (h + 1) → Polygon} {P : Set Pt}
    (H : IsRegion C P) (G : Finset Pt) (hG : ∀ x ∈ P, ∃ g ∈ G, segment ℝ g x ⊆ P) :
    G.Nonempty := by
  obtain ⟨x, hx⟩ := H.nonempty
  obtain ⟨g, hg, -⟩ := hG x hx
  exact ⟨g, hg⟩

/-! ### Axis-parallel squares -/

theorem mem_seg_hor {u v y : ℝ} (h : u ≤ v) (p : Pt) :
    p ∈ segment ℝ ((u, y) : Pt) (v, y) ↔ (u ≤ p.1 ∧ p.1 ≤ v) ∧ p.2 = y := by
  rw [← Prod.image_mk_segment_left, segment_eq_Icc h]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨ht, rfl⟩
  · rintro ⟨ht, hy⟩; exact ⟨p.1, ht, by rw [← hy]⟩

theorem mem_seg_ver {u v x : ℝ} (h : u ≤ v) (p : Pt) :
    p ∈ segment ℝ ((x, u) : Pt) (x, v) ↔ p.1 = x ∧ (u ≤ p.2 ∧ p.2 ≤ v) := by
  rw [← Prod.image_mk_segment_right, segment_eq_Icc h]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨rfl, ht⟩
  · rintro ⟨hx, ht⟩; exact ⟨p.2, ht, by rw [← hx]⟩

/-- The corners of the square `[a, b] × [a, b]`, counterclockwise. -/
def sqCorner (a b : ℝ) : ZMod 4 → Pt := fun i =>
  if i = 0 then (a, a) else if i = 1 then (b, a) else if i = 2 then (b, b) else (a, b)

theorem sq0 (a b : ℝ) : sqCorner a b 0 = (a, a) := rfl
theorem sq1 (a b : ℝ) : sqCorner a b 1 = (b, a) := rfl
theorem sq2 (a b : ℝ) : sqCorner a b 2 = (b, b) := rfl
theorem sq3 (a b : ℝ) : sqCorner a b 3 = (a, b) := rfl

theorem all4 {q : ZMod 4 → Prop} (h0 : q 0) (h1 : q 1) (h2 : q 2) (h3 : q 3) : ∀ i, q i := by
  intro i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases this with rfl | rfl | rfl | rfl <;> assumption

theorem a01 : (0 : ZMod 4) + 1 = 1 := by decide
theorem a11 : (1 : ZMod 4) + 1 = 2 := by decide
theorem a21 : (2 : ZMod 4) + 1 = 3 := by decide
theorem a31 : (3 : ZMod 4) + 1 = 0 := by decide

section
variable {a b : ℝ} (hab : a < b)
include hab

theorem mem_e0 (p : Pt) : p ∈ segment ℝ (sqCorner a b 0) (sqCorner a b 1) ↔
    (a ≤ p.1 ∧ p.1 ≤ b) ∧ p.2 = a := by rw [sq0, sq1]; exact mem_seg_hor hab.le p

theorem mem_e1 (p : Pt) : p ∈ segment ℝ (sqCorner a b 1) (sqCorner a b 2) ↔
    p.1 = b ∧ (a ≤ p.2 ∧ p.2 ≤ b) := by rw [sq1, sq2]; exact mem_seg_ver hab.le p

theorem mem_e2 (p : Pt) : p ∈ segment ℝ (sqCorner a b 2) (sqCorner a b 3) ↔
    (a ≤ p.1 ∧ p.1 ≤ b) ∧ p.2 = b := by
  rw [sq2, sq3, segment_symm]; exact mem_seg_hor hab.le p

theorem mem_e3 (p : Pt) : p ∈ segment ℝ (sqCorner a b 3) (sqCorner a b 0) ↔
    p.1 = a ∧ (a ≤ p.2 ∧ p.2 ≤ b) := by
  rw [sq3, sq0, segment_symm]; exact mem_seg_ver hab.le p

end

/-- The square `[a, b] × [a, b]` as a polygon with four corners. -/
def sq (a b : ℝ) (hab : a < b) : Polygon where
  N := 4
  corner := sqCorner a b
  ne_next := by
    refine all4 ?_ ?_ ?_ ?_ <;>
      simp only [a01, a11, a21, a31, sq0, sq1, sq2, sq3, ne_eq, Prod.mk.injEq] <;>
      intro h <;> linarith [h.1, h.2]
  consecutive := by
    refine all4 ?_ ?_ ?_ ?_ <;> ext ⟨x, y⟩ <;>
      simp only [a01, a11, a21, a31, mem_inter_iff, mem_e0 hab, mem_e1 hab, mem_e2 hab,
        mem_e3 hab, mem_singleton_iff] <;>
      simp only [sq0, sq1, sq2, sq3, Prod.mk.injEq] <;>
      constructor <;> intro h
    · exact ⟨h.2.1, h.1.2⟩
    · obtain ⟨rfl, rfl⟩ := h; exact ⟨⟨⟨hab.le, le_rfl⟩, rfl⟩, rfl, le_rfl, hab.le⟩
    · exact ⟨h.1.1, h.2.2⟩
    · obtain ⟨rfl, rfl⟩ := h; exact ⟨⟨rfl, hab.le, le_rfl⟩, ⟨hab.le, le_rfl⟩, rfl⟩
    · exact ⟨h.2.1, h.1.2⟩
    · obtain ⟨rfl, rfl⟩ := h; exact ⟨⟨⟨le_rfl, hab.le⟩, rfl⟩, rfl, hab.le, le_rfl⟩
    · exact ⟨h.1.1, h.2.2⟩
    · obtain ⟨rfl, rfl⟩ := h; exact ⟨⟨rfl, le_rfl, hab.le⟩, ⟨le_rfl, hab.le⟩, rfl⟩
  simple := by
    refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> intro h1 h2 h3 <;>
      first
      | exact absurd rfl h1
      | exact absurd (by decide) h2
      | exact absurd (by decide) h3
      | (simp only [a01, a11, a21, a31]
         rw [Set.disjoint_left]
         intro p hp hq
         simp only [mem_e0 hab, mem_e1 hab, mem_e2 hab, mem_e3 hab] at hp hq
         linarith [hp.1, hp.2, hq.1, hq.2])

theorem mem_sq {a b : ℝ} (hab : a < b) (p : Pt) : p ∈ (sq a b hab).carrier ↔
    ((a ≤ p.1 ∧ p.1 ≤ b) ∧ p.2 = a) ∨ (p.1 = b ∧ (a ≤ p.2 ∧ p.2 ≤ b)) ∨
    ((a ≤ p.1 ∧ p.1 ≤ b) ∧ p.2 = b) ∨ (p.1 = a ∧ (a ≤ p.2 ∧ p.2 ≤ b)) := by
  rw [← mem_e0 hab, ← mem_e1 hab, ← mem_e2 hab, ← mem_e3 hab]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    revert hi
    refine all4 (q := fun i => p ∈ segment ℝ (sqCorner a b i) (sqCorner a b (i + 1)) → _)
      ?_ ?_ ?_ ?_ i <;> simp only [a01, a11, a21, a31] <;> tauto
  · rintro (h | h | h | h)
    · exact mem_iUnion.2 ⟨(0 : ZMod 4), h⟩
    · exact mem_iUnion.2 ⟨(1 : ZMod 4), h⟩
    · exact mem_iUnion.2 ⟨(2 : ZMod 4), h⟩
    · exact mem_iUnion.2 ⟨(3 : ZMod 4), h⟩

/-- The closed rectangle `[a, b] × [c, d]`. -/
def box (a b c d : ℝ) : Set Pt := Icc a b ×ˢ Icc c d

theorem interior_box (a b c d : ℝ) : interior (box a b c d) = Ioo a b ×ˢ Ioo c d := by
  rw [box, interior_prod_eq, interior_Icc, interior_Icc]

theorem regular_box {a b c d : ℝ} (h : a < b) (h' : c < d) :
    closure (interior (box a b c d)) = box a b c d := by
  rw [interior_box, closure_prod_eq, closure_Ioo h.ne, closure_Ioo h'.ne, box]

theorem isClosed_box (a b c d : ℝ) : IsClosed (box a b c d) := isClosed_Icc.prod isClosed_Icc

/-! ### (a) a square: `h = 0`, `n = 4` -/

theorem square_isRegion : IsRegion (h := 0) (fun _ => sq 0 1 one_pos) (box 0 1 0 1) where
  disjoint i j hij := absurd (Fin.ext (by omega)) hij
  compact := isCompact_Icc.prod isCompact_Icc
  regular := regular_box one_pos one_pos
  boundary := by
    rw [(isClosed_box 0 1 0 1).frontier_eq, interior_box]
    ext ⟨x, y⟩
    simp only [mem_iUnion, exists_const, mem_sq, box, mem_sdiff, mem_prod, mem_Icc, mem_Ioo]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      rcases h1.eq_or_lt with h | h1'
      · exact .inr (.inr (.inr ⟨h.symm, h3, h4⟩))
      rcases h2.eq_or_lt with h | h2'
      · exact .inr (.inl ⟨h, h3, h4⟩)
      rcases h3.eq_or_lt with h | h3'
      · exact .inl ⟨⟨h1, h2⟩, h.symm⟩
      rcases h4.eq_or_lt with h | h4'
      · exact .inr (.inr (.inl ⟨⟨h1, h2⟩, h⟩))
      exact absurd ⟨⟨h1', h2'⟩, h3', h4'⟩ h5
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h3, h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨h3, h1, h2⟩) <;>
        refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun h => ?_⟩ <;>
        first | linarith | linarith [h.1.1, h.1.2, h.2.1, h.2.2]

/-! ### (b) a square with a square hole: `h = 1`, `n = 8` -/

/-- `[0,3] × [0,3]` without the open square `(1,2) × (1,2)`. -/
def ring : Set Pt := box 0 3 0 3 \ (Ioo 1 2 ×ˢ Ioo 1 2)

theorem ring_eq : ring = box 0 1 0 3 ∪ box 2 3 0 3 ∪ box 0 3 0 1 ∪ box 0 3 2 3 := by
  ext ⟨x, y⟩
  simp only [ring, box, mem_sdiff, mem_union, mem_prod, mem_Icc, mem_Ioo]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
    by_cases a1 : x ≤ 1
    · exact .inl (.inl (.inl ⟨⟨h1, a1⟩, h3, h4⟩))
    by_cases a2 : 2 ≤ x
    · exact .inl (.inl (.inr ⟨⟨a2, h2⟩, h3, h4⟩))
    by_cases a3 : y ≤ 1
    · exact .inl (.inr ⟨⟨h1, h2⟩, h3, a3⟩)
    by_cases a4 : 2 ≤ y
    · exact .inr ⟨⟨h1, h2⟩, a4, h4⟩
    exact absurd ⟨⟨not_le.1 a1, not_le.1 a2⟩, not_le.1 a3, not_le.1 a4⟩ h5
  · rintro (((h | h) | h) | h) <;> obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h <;>
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun h => ?_⟩ <;>
      first | linarith | linarith [h.1.1, h.1.2, h.2.1, h.2.2]

theorem ring_closed : IsClosed ring :=
  (isClosed_Icc.prod isClosed_Icc).sdiff (isOpen_Ioo.prod isOpen_Ioo)

theorem interior_ring : interior ring = (Ioo 0 3 ×ˢ Ioo 0 3) \ box 1 2 1 2 := by
  have hc : closure (Ioo (1 : ℝ) 2 ×ˢ Ioo (1 : ℝ) 2) = box 1 2 1 2 := by
    rw [closure_prod_eq, closure_Ioo (by norm_num), box]
  rw [ring, sdiff_eq, interior_inter, interior_compl, hc, interior_box, ← sdiff_eq]

/-- The two polygons: the outer square and the hole. -/
def ringWalls : Fin 2 → Polygon :=
  ![sq 0 3 (by norm_num), sq 1 2 (by norm_num)]

theorem ring_isRegion : IsRegion (h := 1) ringWalls ring where
  disjoint := by
    have key : Disjoint (sq 0 3 (by norm_num)).carrier (sq 1 2 (by norm_num)).carrier := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ hp hq
      rw [mem_sq] at hp hq
      rcases hp with ⟨⟨h1, h2⟩, h3⟩ | ⟨h3, h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨h3, h1, h2⟩ <;>
      rcases hq with ⟨⟨k1, k2⟩, k3⟩ | ⟨k3, k1, k2⟩ | ⟨⟨k1, k2⟩, k3⟩ | ⟨k3, k1, k2⟩ <;>
      simp only at h1 h2 h3 k1 k2 k3 <;> linarith
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact key
    · exact key.symm
    · exact absurd rfl hij
  compact := (isCompact_Icc.prod isCompact_Icc).diff (isOpen_Ioo.prod isOpen_Ioo)
  regular := by
    refine Subset.antisymm (closure_minimal interior_subset ring_closed) ?_
    have key : ∀ a b c d : ℝ, a < b → c < d → box a b c d ⊆ ring →
        box a b c d ⊆ closure (interior ring) := fun a b c d h h' hs => by
      conv_lhs => rw [← regular_box h h']
      exact closure_mono (interior_mono hs)
    conv_lhs => rw [ring_eq]
    refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
    · exact key _ _ _ _ (by norm_num) (by norm_num) (by rw [ring_eq]; intro p hp; simp [hp])
    · exact key _ _ _ _ (by norm_num) (by norm_num) (by rw [ring_eq]; intro p hp; simp [hp])
    · exact key _ _ _ _ (by norm_num) (by norm_num) (by rw [ring_eq]; intro p hp; simp [hp])
    · exact key _ _ _ _ (by norm_num) (by norm_num) (by rw [ring_eq]; intro p hp; simp [hp])
  boundary := by
    rw [ring_closed.frontier_eq, interior_ring]
    ext ⟨x, y⟩
    have hU : ((x, y) ∈ ⋃ i, (ringWalls i).carrier) ↔
        (x, y) ∈ (sq 0 3 (by norm_num)).carrier ∨ (x, y) ∈ (sq 1 2 (by norm_num)).carrier := by
      rw [mem_iUnion]; exact Fin.exists_fin_two
    rw [hU, mem_sq, mem_sq]
    simp only [ring, box, mem_sdiff, mem_prod, mem_Icc, mem_Ioo]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩
      rcases h1.eq_or_lt with h | h1'
      · exact .inl (.inr (.inr (.inr ⟨h.symm, h3, h4⟩)))
      rcases h2.eq_or_lt with h | h2'
      · exact .inl (.inr (.inl ⟨h, h3, h4⟩))
      rcases h3.eq_or_lt with h | h3'
      · exact .inl (.inl ⟨⟨h1, h2⟩, h.symm⟩)
      rcases h4.eq_or_lt with h | h4'
      · exact .inl (.inr (.inr (.inl ⟨⟨h1, h2⟩, h⟩)))
      have h7 : (1 ≤ x ∧ x ≤ 2) ∧ 1 ≤ y ∧ y ≤ 2 := by
        by_contra h8; exact h6 ⟨⟨⟨h1', h2'⟩, h3', h4'⟩, h8⟩
      obtain ⟨⟨k1, k2⟩, k3, k4⟩ := h7
      rcases k1.eq_or_lt with h | k1'
      · exact .inr (.inr (.inr (.inr ⟨h.symm, k3, k4⟩)))
      rcases k2.eq_or_lt with h | k2'
      · exact .inr (.inr (.inl ⟨h, k3, k4⟩))
      rcases k3.eq_or_lt with h | k3'
      · exact .inr (.inl ⟨⟨k1, k2⟩, h.symm⟩)
      rcases k4.eq_or_lt with h | k4'
      · exact .inr (.inr (.inr (.inl ⟨⟨k1, k2⟩, h⟩)))
      exact absurd ⟨⟨k1', k2'⟩, k3', k4'⟩ h5
    · rintro ((⟨⟨h1, h2⟩, h3⟩ | ⟨h3, h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨h3, h1, h2⟩) |
        (⟨⟨h1, h2⟩, h3⟩ | ⟨h3, h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨h3, h1, h2⟩)) <;>
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun h => ?_⟩, fun h => ?_⟩ <;>
        first
        | linarith
        | linarith [h.1.1, h.1.2, h.2.1, h.2.2]
        | linarith [h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2]
        | exact h.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- What `MainStatement` says about the two examples: at most one guard for the square, and in `ring_bound` at
most three for the square with the hole. -/
theorem square_bound (H : MainStatement) : ∃ G : Finset Pt, G.card ≤ 1 ∧
    ∀ x ∈ box 0 1 0 1, ∃ g ∈ G, segment ℝ g x ⊆ box 0 1 0 1 := by
  obtain ⟨G, -, h2, h3⟩ := H 0 _ _ square_isRegion
  exact ⟨G, h2, h3⟩

theorem ring_bound (H : MainStatement) : ∃ G : Finset Pt, G.card ≤ 3 ∧
    ∀ x ∈ ring, ∃ g ∈ G, segment ℝ g x ⊆ ring := by
  obtain ⟨G, -, h2, h3⟩ := H 1 _ _ ring_isRegion
  refine ⟨G, h2.trans (le_of_eq ?_), h3⟩
  rw [Fin.sum_univ_two]; rfl

end Corners
