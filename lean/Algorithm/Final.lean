module

public import Algorithm.GlueOK
public import Algorithm.SolveCpx
public import Plane.Final

/-!
# The theorem

Not needed to read the final theorem.  `guards` puts everything together: the corners are numbered, ears are
cut off, the triangles are glued, every connected part is solved, and the answers are joined.  `guards_ok`: it
finds at most `(n + h) / 3` corners that guard the region.  So the final theorem `polynomial` follows with
`polynomial_of`.
-/

@[expose] public section

namespace Algorithm

open Corners

/-- **The guards**, as numbers of corners. -/
def guards (I : Input) : List ℕ := (starts I).flatMap fun i => solveCpx I i.1 i.2

@[fun_prop] theorem guards_poly : Poly guards := by poly [guards]

section
variable {V : Type} [Fintype V] [DecidableEq V] {O : Loops V} {J : Finset V} {T : Tiling O.p (O.W J)}
  {c : V → ℕ} {φ : ℕ → V × V} {N : ℕ} {U : List (ℕ × ℕ)} {nx lk : List ℕ} {d : ℕ} {K : List Pt}
  {z : List ℕ} {ln : V → ℕ}

/-- **One part of the region**: with `n` corners and `L` polygons it gets at most `(n + L - 1) / 3` guards,
and they see all of it. -/
theorem solve_ok (hN : Num K O.p c) (H : Tab T c φ N U nx lk) (hI : ∀ v, O.σ v ∈ J ↔ v ∈ J)
    (hr : Rim O.p (O.W J)) (hf : ∀ v, ln (O.σ v) = ln v) (hf' : O.Same fun u v => ln u = ln v)
    (hd : d < N) :
    3 * (solveCpx (inputOf z K) (mkCpx nx lk U d) d).length + 1 ≤
        (Tiling.crn (T.comp (φ d))).card + ((Tiling.crn (T.comp (φ d))).image ln).card ∧
      (∀ i ∈ solveCpx (inputOf z K) (mkCpx nx lk U d) d, i < K.length) ∧
      ∀ x ∈ T.fill (T.comp (φ d)), ∃ i ∈ solveCpx (inputOf z K) (mkCpx nx lk U d) d,
        segment ℝ (K.getD i (0, 0)) x ⊆ T.fill (T.comp (φ d)) := by
  have hC := carry_ok H hN.inj hd
  have hB : T.comp (φ d) ∈ T.pieces := Tiling.mem_pieces.2 ⟨_, H.mem d hd, rfl⟩
  obtain ⟨o, hP⟩ := Tiling.piece_ok hI hr ln hf hf' hB
  obtain ⟨s1, s2, s3⟩ := solveCpx_spec (z := z) (fresh_ok hN H hI hr hf hf' hd)
  -- the number
  have h1 := Tiling.reg_val6 hI hr ln hf hf' hB
  rw [← hC.val6] at h1
  have h2 : 0 < (Tiling.crn (T.comp (φ d))).card :=
    Finset.card_pos.2 ⟨_, Tiling.mem_crn.2 ⟨_, Tiling.self_comp (H.mem d hd), rfl⟩⟩
  have h3 := s3.card_le (k := ((Tiling.crn (T.comp (φ d))).card +
    ((Tiling.crn (T.comp (φ d))).image ln).card - 1) / 3) (by omega)
  rw [List.toFinset_card_of_nodup s1] at h3
  -- the light
  have hQ := hC.placed (pt := O.p) (pt' := fun v => K.getD v (0, 0)) hN.get
    (Room.placed_piece (Tiling.piece_part hB))
  obtain ⟨T', hR, hG⟩ := s3.2
  obtain ⟨k1, k2, k3⟩ := Room.reach_placed hQ (hC.glued hP.toGlued) (hC.tot_lt hP.lt2) hR
  refine ⟨by omega, s2, fun x hx => ?_⟩
  obtain ⟨g, hg, hs⟩ := k1.sees k2 k3 hG hx
  exact ⟨g, List.mem_toFinset.1 hg, hs⟩

/-- **All parts together.** -/
theorem solve_all (hN : Num K O.p c) (H : Tab T c φ N U nx lk) (hI : ∀ v, O.σ v ∈ J ↔ v ∈ J)
    (hr : Rim O.p (O.W J)) (hf : ∀ v, ln (O.σ v) = ln v) (hf' : O.Same fun u v => ln u = ln v)
    {G : List ℕ}
    (hG : G = (roots nx lk).flatMap fun d => solveCpx (inputOf z K) (mkCpx nx lk U d) d) :
    3 * G.length + T.pieces.card ≤ J.card + (J.image ln).card ∧ (∀ i ∈ G, i < K.length) ∧
      ∀ x ∈ T.fill T.D, ∃ i ∈ G, segment ℝ (K.getD i (0, 0)) x ⊆ T.fill T.D := by
  have hroot : ∀ d ∈ roots nx lk, d < N := fun d hd => ((mem_roots H).1 hd).1
  have key := fun d hd => solve_ok (z := z) hN H hI hr hf hf' (hroot d hd)
  subst hG
  refine ⟨?_, fun i hi => ?_, fun x hx => ?_⟩
  · have s0 : ((roots nx lk).map fun d =>
        3 * (solveCpx (inputOf z K) (mkCpx nx lk U d) d).length + 1).sum ≤
        ((roots nx lk).map fun d => (Tiling.crn (T.comp (φ d))).card +
          ((Tiling.crn (T.comp (φ d))).image ln).card).sum :=
      List.sum_le_sum fun d hd => (key d hd).1
    have s1 : ((roots nx lk).map fun _ => 1).sum = T.pieces.card :=
      (roots_sum H fun _ => 1).trans (by simp)
    rw [roots_sum H fun B => (Tiling.crn B).card + ((Tiling.crn B).image ln).card,
      Finset.sum_add_distrib, ← T.sum_corners hI hr, ← T.sum_polygons hI hr ln hf',
      List.sum_map_add, List.sum_map_mul_left, s1] at s0
    rw [List.length_flatMap]
    exact s0
  · obtain ⟨d, hd, hi⟩ := List.mem_flatMap.1 hi
    exact (key d hd).2.1 i hi
  · obtain ⟨e, he, hx⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨d, hd, hc⟩ := exists_root H he
    obtain ⟨i, hi, hs⟩ := (key d hd).2.2 x
      (Set.mem_iUnion₂.2 ⟨e, by rw [hc]; exact Tiling.self_comp he, hx⟩)
    refine ⟨i, List.mem_flatMap.2 ⟨d, hd, hi⟩, hs.trans (Set.iUnion₂_subset fun e he => ?_)⟩
    exact Set.subset_iUnion₂ (s := fun d _ => T.cl d) e ((Tiling.part_comp T _).sub he)

end

/-- **`guards` finds at most `(n + h) / 3` corners that guard the region.** -/
theorem guards_ok (h : ℕ) (C : Fin (h + 1) → Polygon) (P : Set Pt) (hP : IsRegion C P) :
    (guards (input C)).length ≤ ((∑ i, (C i).N) + h) / 3 ∧
      (∀ i ∈ guards (input C), i < ∑ i, (C i).N) ∧
      ∀ x ∈ P, ∃ i ∈ guards (input C), ∃ g, (corners C)[i]? = some g ∧ segment ℝ g x ⊆ P := by
  obtain ⟨O, hp, h1, h2, hw, hr, T, L, hT, hL⟩ := triang_ok hP
  have hN : Num (corners C) O.p num := by rw [hp]; exact num_ok
  have hI : ∀ v, O.σ v ∈ (Finset.univ : Finset (Cor C)) ↔ v ∈ (Finset.univ : Finset (Cor C)) := by simp
  let ln : Cor C → ℕ := fun v => v.1.val
  have hf : ∀ v, ln (O.σ v) = ln v := fun v => congrArg Fin.val (h1 v)
  have hf' : O.Same fun u v => ln u = ln v := fun g hg u v e => h2 g hg u v (Fin.ext e)
  obtain ⟨s1, s2, s3⟩ := solve_all (z := (List.finRange (h + 1)).map fun i => (C i).N) hN
    (tab_ok hT hN.inj (⟨0, 0⟩, ⟨0, 0⟩)) hI hr hf hf' (G := guards (input C))
    (by rw [guards, starts, hL, startsOf, List.flatMap_map]; rfl)
  have hcov : T.fill T.D = P := T.cover hP.regular hw
  have hn : (corners C).length = ∑ i, (C i).N := length_corners C
  have h3 : (Finset.univ.image ln).card ≤ h + 1 := by
    have h4 : Finset.univ.image ln ⊆ Finset.range (h + 1) := fun i hi => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hi
      exact Finset.mem_range.2 v.1.2
    exact (Finset.card_le_card h4).trans_eq (Finset.card_range _)
  have h5 : 0 < T.pieces.card := by
    obtain ⟨B, hB, -⟩ := Tiling.exists_piece (T := T) hr (Finset.mem_univ (⟨0, 0⟩ : Cor C))
    exact Finset.card_pos.2 ⟨B, hB⟩
  rw [Finset.card_univ, card_cor] at s1
  rw [hcov] at s3
  refine ⟨by omega, fun i hi => hn ▸ s2 i hi, fun x hx => ?_⟩
  obtain ⟨i, hi, hs⟩ := s3 x hx
  refine ⟨i, hi, (corners C).getD i (0, 0), ?_, hs⟩
  rw [List.getD_eq_getElem _ _ (s2 i hi), List.getElem?_eq_getElem (s2 i hi)]

/-- **The final theorem**: there is one program that finds, for every region bounded by `h + 1` disjoint
polygons with `n` corners, at most `(n + h) / 3` corners that guard it, in polynomial time, and that sees the
coordinates only through the three questions. -/
theorem polynomial : PolynomialStatement := polynomial_of guards guards_poly guards_ok

end Algorithm
