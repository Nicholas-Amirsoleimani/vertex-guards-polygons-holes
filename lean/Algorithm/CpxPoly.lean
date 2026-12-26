module

public import Algorithm.Cpx

/-!
# The recursion on tables is `Poly`

Not needed to read the final theorem.  One lemma for each function of `Algorithm/Cpx.lean`, in the same
order.  Only `home` and `comp` contain a loop; the recursion itself is `Poly.solve`.
-/

@[expose] public section

namespace Algorithm

open Corners
open Corners.Dir (rev)

@[fun_prop] theorem poly_rev : Poly fun q : ℕ × ℕ => rev q := by poly [Corners.Dir.rev]
@[fun_prop] theorem poly_blank : Poly blank := by poly [blank]

namespace Cpx

/-! ### 1. The data -/

theorem size_eq (S : Cpx) : size S = size S.A + (size S.T + size S.o + 1) + 1 := rfl

@[fun_prop] theorem poly_toTuple : Poly toTuple := .enc_of _ toTuple_injective
@[fun_prop] theorem poly_A : Poly A := (by poly : Poly fun S : Cpx => S.toTuple.1)
@[fun_prop] theorem poly_T : Poly T := (by poly : Poly fun S : Cpx => S.toTuple.2.1)
@[fun_prop] theorem poly_o : Poly o := (by poly : Poly fun S : Cpx => S.toTuple.2.2)
@[fun_prop] theorem poly_mk : Poly fun p : List ℕ × List Row × Bool => Cpx.mk p.1 p.2.1 p.2.2 :=
  .of_enc_of _ toTuple_injective (by simp only [toTuple]; poly)

@[fun_prop] theorem poly_row : Poly fun q : Cpx × ℕ => q.1.row q.2 := by poly [row]
@[fun_prop] theorem poly_n : Poly fun q : Cpx × ℕ => q.1.n q.2 := by poly [n]
@[fun_prop] theorem poly_l : Poly fun q : Cpx × ℕ => q.1.l q.2 := by poly [l]
@[fun_prop] theorem poly_v : Poly fun q : Cpx × ℕ => q.1.v q.2 := by poly [v]
@[fun_prop] theorem poly_u : Poly fun q : Cpx × ℕ => q.1.u q.2 := by poly [u]
@[fun_prop] theorem poly_e : Poly fun q : Cpx × ℕ => q.1.e q.2 := by poly [e]
@[fun_prop] theorem poly_a : Poly fun q : Cpx × ℕ => q.1.a q.2 := by poly [a]
@[fun_prop] theorem poly_p : Poly fun q : Cpx × ℕ => q.1.p q.2 := by poly [p]
@[fun_prop] theorem poly_w : Poly fun q : Cpx × ℕ => q.1.w q.2 := by poly [w]

/-! ### 2. Reading -/

@[fun_prop] theorem poly_link : Poly fun q : Cpx × ℕ => q.1.link q.2 := by poly [link]
@[fun_prop] theorem poly_wall : Poly fun q : Cpx × ℕ => q.1.wall q.2 := by poly [wall]
@[fun_prop] theorem poly_tri : Poly fun q : Cpx × ℕ => q.1.tri q.2 := by poly [tri]
@[fun_prop] theorem poly_val : Poly val := by poly [val]
@[fun_prop] theorem poly_k : Poly k := by poly [k]
@[fun_prop] theorem poly_left : Poly fun q : Input × Cpx × (ℕ × ℕ) × ℕ × ℕ =>
    q.2.1.left q.1 q.2.2.1 q.2.2.2 := by poly [left]
@[fun_prop] theorem poly_angle : Poly fun q : Input × Cpx × ℕ × ℕ =>
    q.2.1.angle q.1 q.2.2.1 q.2.2.2 := by poly [angle]
@[fun_prop] theorem poly_isMk : Poly fun q : Input × Cpx × ℕ => q.2.1.isMk q.1 q.2.2 := by poly [isMk]
@[fun_prop] theorem poly_flp : Poly fun q : Input × Cpx × ℕ => q.2.1.flp q.1 q.2.2 := by poly [flp]
@[fun_prop] theorem poly_leaf : Poly fun q : Cpx × ℕ => q.1.leaf q.2 := by poly [leaf]
@[fun_prop] theorem poly_front : Poly fun q : Cpx × ℕ => q.1.front q.2 := by poly [front]
@[fun_prop] theorem poly_may : Poly fun q : Input × Cpx × ℕ × ℕ =>
    q.2.1.may q.1 q.2.2.1 q.2.2.2 := by poly [may]

/-! ### 3. New complexes -/

@[fun_prop] theorem poly_res : Poly fun q : Cpx × List ℕ => q.1.res q.2 := by poly [res]
@[fun_prop] theorem poly_out : Poly fun q : Cpx × List ℕ => q.1.out q.2 := by poly [out]
@[fun_prop] theorem poly_s1 : Poly fun q : Cpx × ℕ => q.1.s1 q.2 := by poly [s1]
@[fun_prop] theorem poly_s2 : Poly fun q : Cpx × ℕ => q.1.s2 q.2 := by poly [s2]
@[fun_prop] theorem poly_flip : Poly fun q : Cpx × ℕ => q.1.flip q.2 := by poly [flip, put]
@[fun_prop] theorem poly_cyc : Poly fun q : Cpx × ℕ => q.1.cyc q.2 := by poly [cyc]
@[fun_prop] theorem poly_mir : Poly mir := by poly [mir]
@[fun_prop] theorem poly_ask : Poly fun q : Cpx × List ℕ × List ℕ × List ℕ =>
    q.1.ask q.2.1 q.2.2.1 q.2.2.2 := by poly [ask, put]

theorem row_cases (S : Cpx) (x : ℕ) : S.row x ∈ S.T ∨ S.row x = blank x := by
  by_cases h : x < S.T.length
  · refine Or.inl ?_
    unfold row
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  · exact Or.inr (List.getD_eq_default _ _ (not_lt.1 h))

/-- an entry of the table, or the number itself -/
theorem size_n_le (S : Cpx) (x : ℕ) : size (S.n x) ≤ max (size S) (size x) := by
  rcases S.row_cases x with h | h
  · have h1 := size_le_of_mem h
    have h2 := size_eq S
    have h3 : size (S.row x) = size (S.n x) + size (S.row x).2 + 1 := size_prod _
    exact le_max_of_le_left (by omega)
  · exact le_max_of_le_right (by unfold n; rw [h]; exact le_rfl)

theorem size_l_le (S : Cpx) (x : ℕ) : size (S.l x) ≤ max (size S) (size x) := by
  rcases S.row_cases x with h | h
  · have h1 := size_le_of_mem h
    have h2 := size_eq S
    have h3 : size (S.row x) = size (S.n x) + size (S.row x).2 + 1 := size_prod _
    have h4 : size (S.row x).2 = size (S.l x) + size (S.row x).2.2 + 1 := size_prod _
    exact le_max_of_le_left (by omega)
  · exact le_max_of_le_right (by unfold l; rw [h]; exact le_rfl)

@[fun_prop] theorem poly_home : Poly fun q : Cpx × ℕ => q.1.home q.2 := by
  unfold home
  refine .iterate_inv' (fun q _ y => size y ≤ max (size q.1) (size q.2)) (fun q => size q.1 + size q.2)
    (fun q => le_max_right _ _) (fun q i y _ hy => ?_) fun q i y _ hy => hy.trans (max_le_add_of_nonneg
      (Nat.zero_le _) (Nat.zero_le _))
  have h1 := size_n_le q.1 (q.1.l y)
  have h2 := size_l_le q.1 y
  split_ifs
  · exact h1.trans (max_le (le_max_left _ _) (h2.trans (max_le (le_max_left _ _) hy)))
  · exact hy

@[fun_prop] theorem poly_renew : Poly renew := by poly [renew, put]
@[fun_prop] theorem poly_fill : Poly fill := by poly [fill]
@[fun_prop] theorem poly_new : Poly new := by poly [new]
@[fun_prop] theorem poly_sub : Poly fun q : Cpx × List ℕ × List ℕ × List ℕ =>
    q.1.sub q.2.1 q.2.2.1 q.2.2.2 := by poly [sub]

/-! ### 4. Components -/

@[fun_prop] theorem poly_unlink : Poly fun q : Cpx × ℕ => q.1.unlink q.2 := by poly [unlink, put]
@[fun_prop] theorem poly_grow : Poly fun q : Cpx × List ℕ => q.1.grow q.2 := by poly [grow]
@[fun_prop] theorem poly_comp : Poly fun q : Cpx × ℕ => q.1.comp q.2 := by
  unfold comp
  refine .iterate_inv' (fun q _ L => size L ≤ size q.1 + size q.2 + 2) (fun q => size q.1 + size q.2 + 2)
    (fun q => ?_) (fun q i L _ _ => ?_) fun q i L _ hL => hL
  · simp only [size_cons, size_nil]; omega
  · have h1 := size_filter_le (fun y => decide (∃ z ∈ L, y = z ∨ y = q.1.n z ∨ y = q.1.l z)) q.1.A
    have h2 := size_eq q.1
    unfold grow; omega
@[fun_prop] theorem poly_comps : Poly comps := by poly [comps]

/-! ### 5. The reductions -/

@[fun_prop] theorem poly_hit : Poly fun q : Cpx × List ℕ × ℕ => q.1.hit q.2.1 q.2.2 := by poly [hit]
@[fun_prop] theorem poly_sure : Poly fun q : Cpx × ℕ × List ℕ × List ℕ × ℕ =>
    q.1.sure q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by poly [sure]
@[fun_prop] theorem poly_cutOK : Poly fun q : Input × Cpx × ℕ × List ℕ × List ℕ =>
    q.2.1.cutOK q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by poly [cutOK]
@[fun_prop] theorem poly_cops : Poly fun q : Cpx × List ℕ × List ℕ => q.1.cops q.2.1 q.2.2 := by poly [cops]
@[fun_prop] theorem poly_share : Poly fun q : Cpx × List ℕ × List ℕ => q.1.share q.2.1 q.2.2 := by poly [share]
@[fun_prop] theorem poly_cheap : Poly fun q : Cpx × List ℕ × List ℕ => q.1.cheap q.2.1 q.2.2 := by poly [cheap]
@[fun_prop] theorem poly_full : Poly fun q : Cpx × ℕ => q.1.full q.2 := by poly [full]
@[fun_prop] theorem poly_ones : Poly ones := by poly [ones]
@[fun_prop] theorem poly_tries : Poly tries := by poly [tries]
@[fun_prop] theorem poly_pairs : Poly pairs := by poly [pairs]
@[fun_prop] theorem poly_cuts : Poly cuts := by poly [cuts]
@[fun_prop] theorem poly_cut : Poly fun q : Input × Cpx × ℕ => q.2.1.cut q.1 q.2.2 := by poly [cut]
@[fun_prop] theorem poly_half : Poly fun q : Cpx × ℕ => q.1.half q.2 := by poly [half]
@[fun_prop] theorem poly_bridge : Poly bridge := by poly [bridge]
@[fun_prop] theorem poly_red : Poly fun q : Input × Cpx × ℕ => q.2.1.red q.1 q.2.2 := by poly [red]

/-! ### 6. Fragments -/

@[fun_prop] theorem poly_wt : Poly fun q : Cpx × ℕ => q.1.wt q.2 := by poly [wt]
@[fun_prop] theorem poly_jn : Poly fun q : Cpx × ℕ => q.1.jn q.2 := by poly [jn]
@[fun_prop] theorem poly_dflag : Poly fun q : Input × Cpx × ℕ × ℕ =>
    q.2.1.dflag q.1 q.2.2.1 q.2.2.2 := by poly [dflag]
@[fun_prop] theorem poly_inn : Poly fun q : Cpx × List ℕ × ℕ => q.1.inn q.2.1 q.2.2 := by poly [inn]
@[fun_prop] theorem poly_behind : Poly fun q : Input × Cpx × ℕ × List ℕ × ℕ × ℕ × ℕ =>
    q.2.1.behind q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by poly [behind]
@[fun_prop] theorem poly_isSide : Poly fun q : Input × Cpx × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ =>
    q.2.1.isSide q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2 := by poly [isSide]
@[fun_prop] theorem poly_part : Poly fun q : Cpx × ℕ × ℕ => q.1.part q.2.1 q.2.2 := by poly [part]
@[fun_prop] theorem poly_kinds : Poly kinds := by poly [kinds]
@[fun_prop] theorem poly_sides : Poly fun q : Input × Cpx × ℕ => q.2.1.sides q.1 q.2.2 := by poly [sides]

/-! ### 7. The replacement -/

@[fun_prop] theorem poly_fst : Poly fun q : Cpx × ℕ => q.1.fst q.2 := by poly [fst]
@[fun_prop] theorem poly_lst : Poly fun q : Cpx × ℕ => q.1.lst q.2 := by poly [lst]
@[fun_prop] theorem poly_conv : Poly fun q : Input × Cpx × ℕ => q.2.1.conv q.1 q.2.2 := by poly [conv]
@[fun_prop] theorem poly_convs : Poly fun q : Input × Cpx × List ℕ => q.2.1.convs q.1 q.2.2 := by poly [convs]
@[fun_prop] theorem poly_rigid : Poly fun q : Input × Cpx × List ℕ × ℕ × ℕ =>
    q.2.1.rigid q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by poly [rigid]
@[fun_prop] theorem poly_swaps : Poly fun q : Input × Cpx × ℕ => q.2.1.swaps q.1 q.2.2 := by poly [swaps]
@[fun_prop] theorem poly_capDir : Poly fun q : Input × Cpx × List ℕ × ℕ × ℕ =>
    q.2.1.capDir q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by poly [capDir]
@[fun_prop] theorem poly_cap : Poly fun q : Input × Cpx × List ℕ × ℕ × ℕ =>
    q.2.1.cap q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by poly [cap, put]
@[fun_prop] theorem poly_capE : Poly fun q : Cpx × ℕ × ℕ => q.1.capE q.2.1 q.2.2 := by poly [capE]

/-! ### 8. The moves and the rank -/

@[fun_prop] theorem poly_more : Poly fun q : Input × ℕ × List Cpx => more q.1 q.2.1 q.2.2 := by poly [more]
@[fun_prop] theorem poly_flips : Poly fun q : Input × Cpx × ℕ => q.2.1.flips q.1 q.2.2 := by poly [flips]
@[fun_prop] theorem poly_moves : Poly fun q : Input × Cpx × ℕ => q.2.1.moves q.1 q.2.2 := by poly [moves]
@[fun_prop] theorem poly_least : Poly fun q : Input × Cpx × ℕ => q.2.1.least q.1 q.2.2 := by poly [least]
@[fun_prop] theorem poly_rank : Poly fun q : Input × Cpx × ℕ => q.2.1.rank q.1 q.2.2 := by poly [rank]

/-! ### 9. One step -/

@[fun_prop] theorem poly_root : Poly fun q : ℕ × List ℕ => root q.1 q.2 := by poly [root]
@[fun_prop] theorem poly_old : Poly fun q : Cpx × List (List ℕ) × ℕ => q.1.old q.2.1 q.2.2 := by poly [old]
@[fun_prop] theorem poly_go : Poly fun q : List (Cpx × ℕ) × List (List ℕ) × List ℕ =>
    go q.1 q.2.1 q.2.2 := by poly [go]
@[fun_prop] theorem poly_linkM : Poly fun q : Cpx × ℕ => q.1.linkM q.2 := by poly [linkM]
@[fun_prop] theorem poly_linkW : Poly fun q : Cpx × ℕ × List ℕ => q.1.linkW q.2.1 q.2.2 := by poly [linkW]
@[fun_prop] theorem poly_linkStep : Poly fun q : Cpx × ℕ × ℕ × List (List ℕ) =>
    q.1.linkStep q.2.1 q.2.2.1 q.2.2.2 := by poly [linkStep]
@[fun_prop] theorem poly_cutStep : Poly fun q : Cpx × ℕ × List ℕ × List ℕ × List (List ℕ) =>
    q.1.cutStep q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by poly [cutStep]
@[fun_prop] theorem poly_rests : Poly fun q : Cpx × ℕ × List ℕ × ℕ × ℕ =>
    q.1.rests q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by poly [rests]
@[fun_prop] theorem poly_swapStep : Poly fun q : Input × Cpx × ℕ × List ℕ × ℕ × ℕ × List (List ℕ) =>
    q.2.1.swapStep q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2 := by poly [swapStep]
@[fun_prop] theorem poly_step : Poly fun q : Input × (Cpx × ℕ) × List (List ℕ) => step q.1 q.2.1 q.2.2 := by
  poly [step]

end Cpx

/-- **The recursion is `Poly`** -/
@[fun_prop] theorem solveCpx_poly : Poly fun q : Input × Cpx × ℕ => solveCpx q.1 q.2.1 q.2.2 := by
  poly [solveCpx]

end Algorithm
