module

public import Algorithm.CpxCost
public import Algorithm.CpxRed
public import Algorithm.CpxSwap
public import Corners.Core.Steps

/-!
# The moves and the replacement

Not needed to read the final theorem.  If no reduction applies to `S`, the program goes to another complex on
the same darts: at most two allowed flips (`flips`), and perhaps the mirror image (`moves`).  `rank` gets smaller
with every move (`exists_move`), because by the structure theorem (`Corners.Reg.round`) one of three things is
true: a reduction applies after the move, or there is a smaller fragment after it, or a fragment can be replaced.
An answer for the new complex is an answer for `S` (`move_ends`).

If the rank is 2, a fragment is replaced (`swap_ends`); the questions and the answers for it stand in
`CpxSwap.lean`.  `ends` puts the four kinds of steps together.
-/

@[expose] public section

namespace Algorithm

open Corners Corners.Dir

namespace Cpx

variable {S T U : Cpx} {I : Input} {K : List Pt} {z : List ℕ} {g g' : ℕ → ℝ} {pt : ℕ → Pt} {d M m x y : ℕ}

/-! ### 1. At most two flips -/

theorem mem_more {L : List Cpx} :
    T ∈ more I d L ↔ T ∈ L ∨ ∃ U ∈ L, ∃ x ∈ U.A, U.may I d x = true ∧ T = U.flip x := by
  unfold more
  rw [List.mem_append, List.mem_flatMap]
  refine or_congr_right (exists_congr fun U => and_congr_right fun _ => ?_)
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
    exact ⟨x, h1, h2, rfl⟩
  · rintro ⟨x, h1, h2, rfl⟩
    exact ⟨x, List.mem_filter.2 ⟨h1, h2⟩, rfl⟩

/-- `T`, with the angles `g'`, is the complex `S` after at most `m` allowed flips -/
structure Far (S : Cpx) (K : List Pt) (g : ℕ → ℝ) (pt : ℕ → Pt) (d m : ℕ) (T : Cpx) (g' : ℕ → ℝ) : Prop where
  fine : T.Fine K g' pt
  far : ReachN (S.rule pt) d (S.reg g) m (T.reg g')
  o : T.o = S.o
  A : T.A = S.A
  names : ∀ x ∈ T.A, ∃ y ∈ S.A, S.v y = T.v x
  small : ∀ M, S.Small M → T.Small M

theorem rule_eq (h : T.o = S.o) : T.rule pt = S.rule pt := by
  unfold rule
  rw [h]

theorem Far.refl (h : S.Fine K g pt) (m : ℕ) : S.Far K g pt d m S g :=
  ⟨h, .refl m, rfl, rfl, fun x hx => ⟨x, hx, rfl⟩, fun _ h => h⟩

theorem Far.mono (h : S.Far K g pt d m T g') {n : ℕ} (hn : m ≤ n) : S.Far K g pt d n T g' :=
  ⟨h.fine, h.far.mono hn, h.o, h.A, h.names, h.small⟩

/-- the flip of the table is the flip of the core -/
theorem Far.reg_flip (h : S.Far K g pt d m T g') (hx : (T.reg g').Flp x) :
    (T.flip x).reg ((T.reg g').flip (S.rule pt) x).ang = (T.reg g').flip (S.rule pt) x := by
  rw [← rule_eq h.o]
  exact (Cpx.reg_flip h.fine.toTab h.fine.ok.glued (link_iff.2 hx.1) swb_rule).1

/-- one more flip -/
theorem Far.flip (h : S.Far K g pt d m T g') (h1 : (T.reg g').Flp x) (h2 : (T.reg g').Free d x) :
    S.Far K g pt d (m + 1) (T.flip x) ((T.reg g').flip (S.rule pt) x).ang where
  fine := by
    have := h.fine.flip h1 h2
    rwa [rule_eq h.o] at this
  far := by
    rw [h.reg_flip h1]
    exact h.far.step h1 h2
  o := h.o
  A := h.A
  names y hy := by
    have hG := h.fine.ok.glued
    have hy : y ∈ T.A := hy
    have e : (T.flip x).v = ((T.reg g').flip (S.rule pt) x).org := congrArg Reg.org (h.reg_flip h1)
    have k : ∀ c, c ∈ (T.reg g').A → ∃ y ∈ S.A, S.v y = (T.reg g').org c := fun c hc => h.names c (mem_A.1 hc)
    rw [e]
    show ∃ y' ∈ S.A, S.v y' = if y = (T.reg g').s1 (S.rule pt) x then _ else
      if y = (T.reg g').s2 (S.rule pt) x then _ else (T.reg g').org y
    split_ifs
    · exact k _ (hG.pvA h1.1.2.1)
    · exact k _ (hG.pvA h1.1.1)
    · exact k _ (mem_A.2 hy)
  small M hs := by
    have h3 := h.small M hs
    exact flip_small h3 (le_trans (h.fine.lt x (mem_A.1 h1.1.1)).le h3.len)

/-- one more flip: everything in the list is reached -/
theorem more_far {L : List Cpx} (hL : ∀ T ∈ L, ∃ g', S.Far K g pt d m T g') :
    ∀ T ∈ more (inputOf z K) d L, ∃ g', S.Far K g pt d (m + 1) T g' := by
  intro T hT
  rcases mem_more.1 hT with h | ⟨U, hU, x, -, h1, rfl⟩
  · obtain ⟨g', h⟩ := hL T h
    exact ⟨g', h.mono (Nat.le_succ m)⟩
  · obtain ⟨g', h⟩ := hL U hU
    obtain ⟨h2, h3⟩ := (may_iff h.fine).1 h1
    exact ⟨_, h.flip h2 h3⟩

/-- **`flips` are complexes after at most two allowed flips** -/
theorem flips_sound (h : S.Fine K g pt) (hT : T ∈ S.flips (inputOf z K) d) : ∃ g', S.Far K g pt d 2 T g' := by
  refine more_far (m := 1) (more_far (m := 0) fun T hT => ?_) T hT
  rw [List.mem_singleton.1 hT]
  exact ⟨g, .refl h 0⟩

/-- one more flip: nothing is forgotten -/
theorem more_all {L : List Cpx}
    (hL : ∀ R, ReachN (S.rule pt) d (S.reg g) m R → ∃ T ∈ L, ∃ g', T.reg g' = R ∧ S.Far K g pt d m T g') :
    ∀ R, ReachN (S.rule pt) d (S.reg g) (m + 1) R →
      ∃ T ∈ more (inputOf z K) d L, ∃ g', T.reg g' = R ∧ S.Far K g pt d (m + 1) T g' := by
  intro R hR
  rcases reachN_succ.1 hR with hR | ⟨U', x, hU, h1, h2, rfl⟩
  · obtain ⟨T, hT, g', e, h⟩ := hL R hR
    exact ⟨T, mem_more.2 (Or.inl hT), g', e, h.mono (Nat.le_succ m)⟩
  · obtain ⟨U, hUL, g', rfl, h⟩ := hL U' hU
    exact ⟨U.flip x, mem_more.2 (Or.inr ⟨U, hUL, x, mem_A.1 h1.1.1, (may_iff h.fine).2 ⟨h1, h2⟩, rfl⟩), _,
      h.reg_flip h1, h.flip h1 h2⟩

/-- **all complexes after at most two allowed flips are in `flips`** -/
theorem flips_all (h : S.Fine K g pt) {R : Reg ℕ ℕ} (hR : ReachN (S.rule pt) d (S.reg g) 2 R) :
    ∃ T ∈ S.flips (inputOf z K) d, ∃ g', T.reg g' = R ∧ S.Far K g pt d 2 T g' := by
  refine more_all (m := 1) (more_all (m := 0) fun R hR => ?_) R hR
  rw [reachN_zero.1 hR]
  exact ⟨S, List.mem_singleton_self S, g, rfl, .refl h 0⟩

theorem mem_moves : T ∈ S.moves I d ↔ ∃ U ∈ S.flips I d, T = U ∨ T = U.mir := by
  unfold moves
  rw [List.mem_flatMap]
  refine exists_congr fun U => and_congr_right fun _ => ?_
  rw [List.mem_cons, List.mem_singleton]

theorem self_mem_flips : S ∈ S.flips I d :=
  mem_more.2 (Or.inl (mem_more.2 (Or.inl (List.mem_singleton_self S))))

/-! ### 2. The moves are questions, and their answers are answers -/

/-- the flips lead to questions -/
theorem Far.ok (h : Ok K M (S, d)) (hf : S.Fine K g pt) (hT : S.Far K g pt d m T g') : Ok K M (T, d) := by
  have hr := hT.far.reach
  refine ⟨⟨g', pt, hT.fine⟩, exact_iff.1 (hr.exact hf.ok (exact_iff.1 h.exact)), ?_, ?_, hT.small M h.small⟩
  · show d ∈ T.A
    rw [hT.A]
    exact h.root
  · show T.val % 18 = 6
    rw [val_eq hT.fine.nodup, hr.val6, ← val_eq hf.nodup]
    exact h.mod

theorem Far.k_eq (hf : S.Fine K g pt) (hT : S.Far K g pt d m T g') : T.k = S.k := by
  unfold k
  rw [val_eq hT.fine.nodup, hT.far.reach.val6, ← val_eq hf.nodup]

/-- no demands at vertices, before and after the flips -/
theorem Far.a_zero (hT : S.Far K g pt d m T g') (ha : ∀ x ∈ S.A, S.a x = 0) : ∀ x ∈ T.A, T.a x = 0 := by
  intro x hx
  have e : T.a = S.a := hT.far.reach.am
  rw [e]
  exact ha x (hT.A ▸ hx)

/-- the mirror image of a question is a question -/
theorem Ok.mir (h : Ok K M (S, d)) (ha : ∀ x ∈ S.A, S.a x = 0) : Ok K M (S.mir, d) := by
  obtain ⟨g, pt, hf⟩ := h.fine
  have hf : S.Fine K g pt := hf
  have hm := hf.mir ha
  obtain ⟨ln, o, hP⟩ := hf.ok
  have hE : (S.reg g).mir.Exact := (exact_iff.1 h.exact : (S.reg g).Exact).mir hP
  rw [← reg_mir] at hE
  refine ⟨⟨_, _, hm⟩, exact_iff.1 hE, h.root, ?_, mir_small h.small fun x hx => ?_⟩
  · show S.mir.val % 18 = 6
    rw [val_eq hm.nodup, reg_mir, Reg.val6_mir hP.toGlued, ← val_eq hf.nodup]
    exact h.mod
  · exact mem_A.1 (hP.toGlued.nxA x ((mem_A (g := g)).2 hx))

theorem mir_k (hf : S.Fine K g pt) (ha : ∀ x ∈ S.A, S.a x = 0) : S.mir.k = S.k := by
  unfold k
  rw [val_eq (hf.mir ha).nodup, reg_mir, Reg.val6_mir hf.ok.glued, ← val_eq hf.nodup]

theorem base_a (h : (S.reg g).Base d m) : ∀ x ∈ S.A, S.a x = 0 := fun x hx =>
  h.no_am x (mem_A.2 hx)

/-- **All moves are questions** -/
theorem ok_move (h : Ok K M (S, d)) (h0 : S.red (inputOf z K) d = false) (hT : T ∈ S.moves (inputOf z K) d) :
    Ok K M (T, d) := by
  obtain ⟨g, pt, hf⟩ := h.fine
  have ha := base_a (base h hf h0)
  obtain ⟨U, hU, e⟩ := mem_moves.1 hT
  obtain ⟨g', h1⟩ := flips_sound hf hU
  rcases e with rfl | rfl
  · exact h1.ok h hf
  · exact (h1.ok h hf).mir (h1.a_zero ha)

/-- the moves have the same darts -/
theorem move_A (hf : S.Fine K g pt) (hT : T ∈ S.moves (inputOf z K) d) : T.A = S.A := by
  obtain ⟨U, hU, e⟩ := mem_moves.1 hT
  obtain ⟨g', h1⟩ := flips_sound hf hU
  rcases e with rfl | rfl
  · exact h1.A
  · exact h1.A

/-- an answer after flips is an answer -/
theorem Far.ans (h : Ok K M (S, d)) (hf : S.Fine K g pt) (hT : S.Far K g pt d m T g') {G : Finset ℕ}
    (hG : (T.reg g').Ans (T.rule pt) d G) : (S.reg g).Ans (S.rule pt) d G := by
  rw [rule_eq hT.o] at hG
  exact hG.of_reach hf.ok (exact_iff.1 h.exact) hT.far.reach

/-- **The answer for a move is an answer** -/
theorem move_spec (h : Ok K M (S, d)) (h0 : S.red (inputOf z K) d = false) (hT : T ∈ S.moves (inputOf z K) d)
    {G : List ℕ} (hG : Spec K (T, d) G) : Spec K (S, d) G := by
  obtain ⟨U, hU, e⟩ := mem_moves.1 hT
  refine ⟨hG.nodup, fun c hc => ?_, fun g pt hf => ?_⟩
  · obtain ⟨g, pt, hf⟩ := h.fine
    obtain ⟨g', h1⟩ := flips_sound hf hU
    obtain ⟨x, hx, rfl⟩ := hG.names c hc
    rcases e with rfl | rfl
    · exact h1.names x hx
    · have hx : x ∈ U.A := hx
      have e : U.mir.v x = if U.cyc x then U.v (U.n x) else U.v x := by
        have e1 : U.mir.v = (U.reg g').mir.org := congrArg Reg.org reg_mir
        have h3 : U.n (U.n (U.n x)) = x := h1.fine.ok.glued.nx3 x (mem_A.2 hx)
        rw [e1, Reg.mir_org h1.fine.ok.glued (mem_A.2 hx), cyc, decide_eq_true h3]
        rfl
      show ∃ y ∈ S.A, S.v y = U.mir.v x
      rw [e]
      split_ifs
      · exact h1.names _ (mem_A.1 (h1.fine.ok.glued.nxA x (mem_A.2 hx)))
      · exact h1.names x hx
  · have hf : S.Fine K g pt := hf
    have ha := base_a (base h hf h0)
    obtain ⟨g', h1⟩ := flips_sound hf hU
    rcases e with rfl | rfl
    · exact h1.ans h hf (hG.ans g' pt h1.fine)
    · have ha' := h1.a_zero ha
      have h2 := hG.ans _ _ (h1.fine.mir ha')
      have h2 : (U.mir.reg (U.reg g').mir.ang).Ans (U.mir.rule (mirP ∘ pt)) d G.toFinset := h2
      rw [reg_mir, rule_mir] at h2
      have hU' := h1.ok h hf
      exact h1.ans h hf (h2.of_mir h1.fine.ok (exact_iff.1 hU'.exact) (fun x hx => ha' x (mem_A.1 hx))
        (mem_A.2 hU'.root))

/-! ### 3. The rank -/

/-- `least` is at most the number of darts of every fragment that is not a single triangle -/
theorem least_le {X' : Finset ℕ} {κ : Gate ℕ} (hB : (S.reg g).Base d m) (hf : S.Fine K g pt)
    (h1 : (S.reg g).Side d X' x y κ) (h3 : X'.card ≠ 3) : S.least (inputOf z K) d ≤ X'.card := by
  obtain ⟨q, h4, h5, rfl⟩ := (mem_sides (z := z) hB hf).1 ⟨x, y, κ, h1⟩
  rw [List.toFinset_card_of_nodup h5] at h3 ⊢
  have h6 : q.1.length ∈ ((S.sides (inputOf z K) d).filter fun q => decide (q.1.length ≠ 3)).map
      fun q => q.1.length := List.mem_map.2 ⟨q, List.mem_filter.2 ⟨h4, decide_eq_true h3⟩, rfl⟩
  unfold least
  cases h : (((S.sides (inputOf z K) d).filter fun q => decide (q.1.length ≠ 3)).map
      fun q => q.1.length).min? with
  | none =>
    rw [List.min?_eq_none_iff.1 h] at h6
    exact absurd h6 List.not_mem_nil
  | some a => exact (List.min?_eq_some_iff.1 h).2 _ h6

/-- `least` is the number of darts of such a fragment, or there is none -/
theorem least_eq (hB : (S.reg g).Base d m) (hf : S.Fine K g pt) : S.least (inputOf z K) d = S.A.length + 1 ∨
    ∃ X' x y κ, (S.reg g).Side d X' x y κ ∧ X'.card ≠ 3 ∧ X'.card = S.least (inputOf z K) d := by
  unfold least
  cases h : (((S.sides (inputOf z K) d).filter fun q => decide (q.1.length ≠ 3)).map
      fun q => q.1.length).min? with
  | none => exact Or.inl rfl
  | some a =>
    obtain ⟨q, h1, rfl⟩ := List.mem_map.1 (List.min?_mem h)
    obtain ⟨h2, h3⟩ := List.mem_filter.1 h1
    obtain ⟨h4, -, h5⟩ := sides_sound hf (base_a hB) h2
    refine Or.inr ⟨_, _, _, _, h5, ?_, List.toFinset_card_of_nodup h4⟩
    rw [List.toFinset_card_of_nodup h4]
    exact of_decide_eq_true h3

theorem red_false (h : S.red I d = false) : S.bridge = none ∧ S.cut I d = none := by
  unfold red at h
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.1 h
  exact ⟨Option.isSome_eq_false_iff.1 h1 |> Option.isNone_iff_eq_none.1,
    Option.isSome_eq_false_iff.1 h2 |> Option.isNone_iff_eq_none.1⟩

/-- the rank is 0 if a reduction applies -/
theorem rank_zero (h : S.red I d = true) : S.rank I d = 0 := by
  unfold rank
  rw [h]
  exact ite_eq_left rfl

/-- the rank is at least 2: no reduction applies, neither now nor after a move -/
theorem no_red (h : 1 < S.rank I d) : S.red I d = false ∧ ∀ T ∈ S.moves I d, T.red I d = false := by
  unfold rank at h
  split_ifs at h with h1 h2 <;> try omega
  all_goals
    refine ⟨Bool.eq_false_iff.2 h1, fun T hT => Bool.eq_false_iff.2 fun h3 => h2 ?_⟩
    exact List.any_eq_true.2 ⟨T, hT, h3⟩

/-- a fragment that can be replaced gives the rank 2, if no reduction applies -/
theorem rank_le_two (h : S.swaps I d ≠ []) : S.rank I d ≤ 2 := by
  unfold rank
  split_ifs <;> omega

/-- a rank larger than 2 is given by the smallest fragment -/
theorem rank_big (h : 2 < S.rank I d) : S.swaps I d = [] ∧ S.rank I d = 3 + S.least I d := by
  have h' := h
  unfold rank at h' ⊢
  split_ifs at h' ⊢ with h1 h2 h3 <;> try omega
  exact ⟨not_not.1 h3, rfl⟩

theorem rank_two (h : S.rank I d = 2) : S.swaps I d ≠ [] := by
  intro h3
  unfold rank at h
  rw [ite_eq_right (not_not.2 h3)] at h
  split_ifs at h <;> omega

/-- the rank 1 promises a reduction after a move -/
theorem rank_one (h : S.rank I d = 1) : ∃ T ∈ S.moves I d, T.red I d = true := by
  unfold rank at h
  split_ifs at h with h1 h2 h3 <;> try omega
  exact List.any_eq_true.1 h2

/-- **If the rank is at least 2, no reduction applies after at most two flips** -/
theorem min_of_rank (h : Ok K M (S, d)) (hf : S.Fine K g pt) (hr : 1 < S.rank (inputOf z K) d) :
    Reg.Min 2 (S.rule pt) (S.reg g) d S.k := by
  obtain ⟨h0, h1⟩ := no_red hr
  have ha := base_a (base h hf h0)
  refine Reg.Min.of_far hf.ok (exact_iff.1 h.exact) (mem_A.2 h.root) (h.val6 hf) fun R hR hred => ?_
  obtain ⟨T, hT, g', rfl, hT'⟩ := flips_all (z := z) hf hR
  have hO := hT'.ok h hf
  have ha' := hT'.a_zero ha
  rw [← hT'.k_eq hf] at hred
  rcases hred with hred | hred
  · have h2 := h1 T (mem_moves.2 ⟨T, hT, Or.inl rfl⟩)
    rw [red_of hO hT'.fine hred] at h2
    exact Bool.noConfusion h2
  · have h2 := h1 T.mir (mem_moves.2 ⟨T, hT, Or.inr rfl⟩)
    rw [← reg_mir, ← mir_k hT'.fine ha'] at hred
    rw [red_of (hO.mir ha') (hT'.fine.mir ha') hred] at h2
    exact Bool.noConfusion h2

/-- a fragment that is smaller than all fragments of `S` gives a smaller rank -/
theorem rank_lt {X' : Finset ℕ} {κ : Gate ℕ} {pt' : ℕ → Pt} (hr : 2 < S.rank (inputOf z K) d)
    (hB : (S.reg g).Base d m) (hf : S.Fine K g pt) (hT : Ok K M (T, d)) (hf' : T.Fine K g' pt') (hA : T.A = S.A)
    (h1 : (T.reg g').Side d X' x y κ) (h3 : X'.card ≠ 3)
    (h : ∀ Y, (S.reg g).Big d Y → X'.card < Y.card) : T.rank (inputOf z K) d < S.rank (inputOf z K) d := by
  by_cases hT2 : T.rank (inputOf z K) d ≤ 2
  · omega
  rw [not_le] at hT2
  rw [(rank_big hT2).2, (rank_big hr).2]
  have h4 := base hT hf' (no_red (I := inputOf z K) (by omega)).1
  have h5 := least_le (z := z) h4 hf' h1 h3
  have h6 : X'.card ≤ S.A.length := by
    rw [← hA, ← List.toFinset_card_of_nodup hf'.nodup]
    exact Finset.card_le_card h1.ts.1
  rcases least_eq (z := z) hB hf with e | ⟨Y, x', y', κ', k1, k2, k3⟩
  · omega
  · have := h Y ⟨k2, x', y', κ', Or.inl k1⟩
    omega

/-- **There is always a move that makes the rank smaller**, if no reduction applies and no fragment can be
replaced -/
theorem exists_move (h : Ok K M (S, d)) (h0 : S.red (inputOf z K) d = false) (h2 : S.rank (inputOf z K) d ≠ 2) :
    ∃ T ∈ S.moves (inputOf z K) d, T.rank (inputOf z K) d < S.rank (inputOf z K) d := by
  have h00 : S.rank (inputOf z K) d ≠ 0 := by
    unfold rank
    rw [h0]
    simp only [Bool.false_eq_true, ite_false]
    split_ifs <;> omega
  by_cases h1 : S.rank (inputOf z K) d = 1
  · obtain ⟨T, h3, h4⟩ := rank_one h1
    exact ⟨T, h3, by rw [rank_zero h4]; omega⟩
  have hr : 2 < S.rank (inputOf z K) d := by omega
  obtain ⟨g, pt, hf⟩ := h.fine
  have hf : S.Fine K g pt := hf
  have hM := min_of_rank (z := z) h hf (by omega)
  have ha := base_a hM.toBase
  rcases hM.round with ⟨R, X, k1, ⟨k2, x, y, κ, k3⟩, k4⟩ | ⟨X, x, y, k1, -⟩
  · obtain ⟨T, hT, g', rfl, hT'⟩ := flips_all (z := z) hf k1
    have hO := hT'.ok h hf
    rcases k3 with k3 | k3
    · exact ⟨T, mem_moves.2 ⟨T, hT, Or.inl rfl⟩, rank_lt hr hM.toBase hf hO hT'.fine hT'.A k3 k2 k4⟩
    · have ha' := hT'.a_zero ha
      rw [← reg_mir] at k3
      exact ⟨T.mir, mem_moves.2 ⟨T, hT, Or.inr rfl⟩,
        rank_lt hr hM.toBase hf (hO.mir ha') (hT'.fine.mir ha') hT'.A k3 k2 k4⟩
  · rcases k1 with k1 | k1
    · exact absurd (rank_big hr).1 (swaps_ne hM hf k1)
    · have hM' := hM.mir
      rw [← reg_mir] at k1 hM'
      refine ⟨S.mir, mem_moves.2 ⟨S, self_mem_flips, Or.inr rfl⟩, ?_⟩
      have := rank_le_two (swaps_ne (z := z) hM' (hf.mir ha) k1)
      omega

/-! ### 4. The step with a move -/

/-- a question has at least three darts -/
theorem Ok.three {q : Cpx × ℕ} (h : Ok K M q) : 3 ≤ q.1.A.length := by
  obtain ⟨g, pt, hf⟩ := h.fine
  have h1 := hf.ok.glued.tset_A.three_dvd hf.ok.glued
  have h2 : (q.1.reg g).A.card = q.1.A.length := List.toFinset_card_of_nodup hf.nodup
  have h3 : 0 < q.1.A.length := List.length_pos_of_mem h.root
  omega

/-- **The cost of a question that is asked** -/
theorem Ok.cost_le {q : Cpx × ℕ} (h : Ok K M q) : cost I q ≤ q.1.A.length ^ 3 + 3 * q.1.A.length :=
  cost_child h.three

/-- **The step with a move**: one question on the same darts with a smaller rank; its answer is handed on -/
theorem move_ends (h : Ok K M (S, d)) (h0 : S.red (inputOf z K) d = false) (h2 : S.rank (inputOf z K) d ≠ 2) :
    Ends (step (inputOf z K)) (Ok K M) (Spec K) (cost (inputOf z K)) (S, d)
      (cost (inputOf z K) (S, d) - 1) [] := by
  obtain ⟨b1, b2⟩ := red_false h0
  obtain ⟨T, hT⟩ : ∃ T, ((S.moves (inputOf z K) d).find? fun T =>
      decide (T.rank (inputOf z K) d < S.rank (inputOf z K) d)) = some T := by
    refine Option.isSome_iff_exists.1 (List.find?_isSome.2 ?_)
    obtain ⟨T, h3, h4⟩ := exists_move h h0 h2
    exact ⟨T, h3, decide_eq_true h4⟩
  have hm := List.mem_of_find?_eq_some hT
  have hr := List.find?_some hT
  have hr : T.rank (inputOf z K) d < S.rank (inputOf z K) d := of_decide_eq_true hr
  have hs : ∀ as, step (inputOf z K) (S, d) as = go [(T, d)] as (as.getD 0 []) := by
    intro as
    unfold step
    simp only [b1, b2, h2, ite_false, hT]
  have hA : T.A = S.A := by
    obtain ⟨g, pt, hf⟩ := h.fine
    exact move_A hf hm
  refine .ask (T, d) 0 (by rw [hs]; rfl) (ok_move h h0 hm) ?_ fun s hs' => ?_
  · have e : cost (inputOf z K) (T, d) = S.A.length ^ 3 + T.rank (inputOf z K) d := by
      unfold cost
      rw [hA]
    have e' : cost (inputOf z K) (S, d) = S.A.length ^ 3 + S.rank (inputOf z K) d := rfl
    omega
  · exact .done (s := s) (by rw [hs]; rfl) (move_spec h h0 hm hs')

/-! ### 5. The step with a replacement -/

theorem old_nil (i : ℕ) : S.old [] i = [] := by
  unfold old
  rw [List.getD_nil]
  rfl
theorem old_zero (a : List ℕ) (as : List (List ℕ)) : S.old (a :: as) 0 = a.map fun c => S.v c := rfl
theorem old_succ (a : List ℕ) (as : List (List ℕ)) (i : ℕ) : S.old (a :: as) (i + 1) = S.old as i := rfl

section Swap
variable {X : List ℕ}

/-- **The end without the replacement**: the answer `a` for the fragment contains `S.v x`, and only the rest is
asked -/
theorem swap_rest_ends {j : ℕ × ℕ} (h : Ok K M (S, d))
    (hm : ∀ g pt, S.Fine K g pt → Reg.Min 0 (S.rule pt) (S.reg g) d S.k)
    (ht : (X, x, y, j) ∈ S.swaps (inputOf z K) d) {q e : ℕ} (hq : q = x ∧ e = y ∨ q = y ∧ e = x) {a : List ℕ}
    (ha : Spec K (S.sub X [q] [], e) a) (hp : S.v x ∈ a.map fun c => S.v c) {as : List (List ℕ)} {c : ℕ}
    (hc : (S.out (X ++ S.capE x y)).length ≤ c)
    (hs : ∀ as', step (inputOf z K) (S, d) (as ++ as') =
      ((S.rests d X x y)[as'.length]?, (a.map (fun c => S.v c) ++ S.old as' 0).dedup)) :
    Ends (step (inputOf z K)) (Ok K M) (Spec K) (cost (inputOf z K)) (S, d) (c ^ 3 + 3 * c) as := by
  have hO := swap_ok_rest h hm ht
  have end_p : ∀ {b : List ℕ}, (S.rests d X x y = [] ∧ b = []) ∨ (∃ j, S.rests d X x y = [j] ∧ Spec K j b) →
      Spec K (S, d) (a.map (fun c => S.v c) ++ b.map fun c => S.v c).dedup := fun hb =>
    swap_end_p h hm ht hq ha hp hb fun c => List.mem_append
  by_cases hR : S.out (X ++ S.capE x y) = []
  · have e : S.rests d X x y = [] := by unfold rests; rw [ite_eq_left hR]
    have h1 := hs []
    rw [e, old_nil, List.append_nil] at h1
    exact .done h1 (end_p (b := []) (Or.inl ⟨e, rfl⟩))
  · obtain ⟨j, e, hj⟩ : ∃ j : Cpx × ℕ, S.rests d X x y = [j] ∧ j.1.A.length ≤ c :=
      ⟨_, by unfold rests; rw [ite_eq_right hR], hc⟩
    have hj' := hO j (by rw [e]; exact List.mem_singleton_self j)
    have h1 := hs []
    rw [e, List.append_nil] at h1
    refine .ask j 0 (by rw [h1]; rfl) hj' ?_ fun b hb => ?_
    · have h2 := hj'.cost_le (I := inputOf z K)
      have h3 := Nat.pow_le_pow_left hj 3
      omega
    · have h1 := hs [b]
      rw [e] at h1
      exact .done h1 (end_p (Or.inr ⟨j, e, hb⟩))

/-- **The step with a replacement**: a small fragment is asked first and at most twice, a big one only once,
after the complex with the new triangle -/
theorem swap_ends {t : List ℕ × ℕ × ℕ × ℕ × ℕ} (h : Ok K M (S, d)) (hr : S.rank (inputOf z K) d = 2)
    (hs : (S.swaps (inputOf z K) d).head? = some t) :
    Ends (step (inputOf z K)) (Ok K M) (Spec K) (cost (inputOf z K)) (S, d)
      (cost (inputOf z K) (S, d) - 1) [] := by
  obtain ⟨b1, b2⟩ := red_false (no_red (by omega : 1 < S.rank (inputOf z K) d)).1
  have hstep : ∀ as, step (inputOf z K) (S, d) as = S.swapStep (inputOf z K) d t.1 t.2.1 t.2.2.1 as := by
    intro as
    unfold step
    simp only [b1, b2, hr, ite_true, hs]
  have ht := List.mem_of_mem_head? hs
  have hm : ∀ g pt, S.Fine K g pt → Reg.Min 0 (S.rule pt) (S.reg g) d S.k := fun g pt hf =>
    (min_of_rank (z := z) h hf (by omega)).mono (Nat.zero_le 2)
  obtain ⟨X, x, y, j⟩ := t
  have hstep : ∀ as, step (inputOf z K) (S, d) as = S.swapStep (inputOf z K) d X x y as := hstep
  obtain ⟨g, pt, hf⟩ := h.fine
  have hf : S.Fine K g pt := hf
  obtain ⟨hsw, hX⟩ : (S.reg g).Swap d X.toFinset x y ∧ X.Nodup := mem_swaps (hm g pt hf) hf ht
  obtain ⟨n1, n2, n3, n4⟩ := swap_card (z := z) (hm g pt hf) hf hsw hX
  have hx : Ok K M (S.sub X [x] [], y) := swap_ok_x h hm ht
  have hy : Ok K M (S.sub X [y] [], x) := swap_ok_y h hm ht
  have h0 : Ok K M ((S.cap (inputOf z K) X x y).new, d) := swap_ok_cap h hm ht
  have cx := hx.cost_le (I := inputOf z K)
  have cy := hy.cost_le (I := inputOf z K)
  have c0 := h0.cost_le (I := inputOf z K)
  have cx : cost (inputOf z K) (S.sub X [x] [], y) ≤ X.length ^ 3 + 3 * X.length := cx
  have cy : cost (inputOf z K) (S.sub X [y] [], x) ≤ X.length ^ 3 + 3 * X.length := cy
  have c0 : cost (inputOf z K) ((S.cap (inputOf z K) X x y).new, d) ≤
    (S.cap (inputOf z K) X x y).A.length ^ 3 + 3 * (S.cap (inputOf z K) X x y).A.length := c0
  have cS : cost (inputOf z K) (S, d) = S.A.length ^ 3 + 2 := by unfold cost; rw [hr]
  obtain ⟨r, hr'⟩ : ∃ r, S.A.length = X.length + r := Nat.exists_eq_add_of_le (by omega)
  have eA : (S.cap (inputOf z K) X x y).A.length = r + 3 := by omega
  rw [eA] at c0
  by_cases hsmall : 2 * X.length ≤ S.A.length
  · -- a small fragment: first `X`, at most twice
    have c1 := cost_small n1 (by omega : X.length ≤ r)
    rw [← hr'] at c1
    have cR : (S.out (X ++ S.capE x y)).length ≤ r + 3 := by omega
    have hstep : ∀ as, step (inputOf z K) (S, d) as =
        if S.v x ∈ S.old as 0 then
          go ((S.sub X [x] [], y) :: S.rests d X x y) as (S.old as 0 ++ S.old as 1).dedup
        else if S.v x ∈ S.old as 1 then
          go ((S.sub X [x] [], y) :: (S.sub X [y] [], x) :: S.rests d X x y) as (S.old as 1 ++ S.old as 2).dedup
        else go [(S.sub X [x] [], y), (S.sub X [y] [], x), ((S.cap (inputOf z K) X x y).new, d)] as
            ((if S.w x ∈ S.old as 2 then S.old as 0 else S.old as 1) ++ S.old as 2).dedup := by
      intro as
      rw [hstep, swapStep, ite_eq_left hsmall]
    refine .ask _ (X.length ^ 3 + 3 * X.length + ((r + 3) ^ 3 + 3 * (r + 3))) (by
      rw [hstep, old_nil, old_nil, ite_eq_right List.not_mem_nil, ite_eq_right List.not_mem_nil]; rfl)
      hx (by omega) fun a ha => ?_
    rw [List.nil_append]
    by_cases hp : S.v x ∈ a.map fun c => S.v c
    · refine (swap_rest_ends h hm ht (Or.inl ⟨rfl, rfl⟩) ha hp cR fun as' => ?_).mono (by omega)
      rw [hstep, List.singleton_append, old_zero, ite_eq_left hp, old_succ]
      rfl
    refine .ask _ ((r + 3) ^ 3 + 3 * (r + 3)) (by
      rw [hstep, old_zero, ite_eq_right hp, old_succ, old_nil, ite_eq_right List.not_mem_nil]; rfl)
      hy (by omega) fun b hb => ?_
    by_cases hq : S.v x ∈ b.map fun c => S.v c
    · refine swap_rest_ends h hm ht (Or.inr ⟨rfl, rfl⟩) hb hq cR fun as' => ?_
      rw [hstep, List.singleton_append, List.cons_append, List.singleton_append, old_zero, ite_eq_right hp,
        old_succ, old_zero, ite_eq_left hq, old_succ, old_succ]
      rfl
    have hstep' : ∀ as', step (inputOf z K) (S, d) ([a] ++ [b] ++ as') =
        go [((S.cap (inputOf z K) X x y).new, d)] as'
          ((if S.w x ∈ S.old as' 0 then a.map (fun c => S.v c) else b.map fun c => S.v c) ++
            S.old as' 0).dedup := by
      intro as'
      rw [hstep, List.singleton_append, List.cons_append, List.singleton_append, old_zero, ite_eq_right hp,
        old_succ, old_zero, ite_eq_right hq, old_succ, old_succ]
      rfl
    refine .ask ((S.cap (inputOf z K) X x y).new, d) 0 (by
      have := hstep' []
      rw [List.append_nil] at this
      rw [this]; rfl) h0 (by omega) fun c hc => ?_
    refine .done (hstep' [c]) ?_
    rw [old_zero]
    by_cases h5 : S.w x ∈ c.map fun c => S.v c
    · rw [ite_eq_left h5]
      exact swap_end_x h hm ht ha hp hc h5 fun c => List.mem_append
    · rw [ite_eq_right h5]
      exact swap_end_y h hm ht hb hq hc ((swap_xy h hm ht hc).resolve_left h5) fun c => List.mem_append
  · -- a big fragment: first the replacement, then `X` only once
    have c1 := cost_big (c := (S.out (X ++ S.capE x y)).length) (by omega) (by omega : r + 1 ≤ X.length)
    rw [← hr'] at c1
    have hstep : ∀ as, step (inputOf z K) (S, d) as = go (((S.cap (inputOf z K) X x y).new, d) ::
        (if S.w x ∈ S.old as 0 then (S.sub X [x] [], y) else (S.sub X [y] [], x)) ::
        if S.v x ∈ S.old as 1 then S.rests d X x y else []) as
      (if S.v x ∈ S.old as 1 then S.old as 1 ++ S.old as 2 else S.old as 0 ++ S.old as 1).dedup := by
      intro as
      rw [hstep, swapStep, ite_eq_right hsmall]
    refine .ask ((S.cap (inputOf z K) X x y).new, d) (X.length ^ 3 + 3 * X.length +
      ((S.out (X ++ S.capE x y)).length ^ 3 + 3 * (S.out (X ++ S.capE x y)).length)) (by
      rw [hstep]; rfl) h0 (by omega) fun c hc => ?_
    rw [List.nil_append]
    -- which side of the fragment gets the demand
    obtain ⟨q, e, hqe, hj, hO, hC, hend⟩ : ∃ q e, (q = x ∧ e = y ∨ q = y ∧ e = x) ∧
        (if S.w x ∈ c.map (fun c => S.v c) then (S.sub X [x] [], y) else (S.sub X [y] [], x)) =
          (S.sub X [q] [], e) ∧ Ok K M (S.sub X [q] [], e) ∧
        cost (inputOf z K) (S.sub X [q] [], e) ≤ X.length ^ 3 + 3 * X.length ∧
        ∀ b, Spec K (S.sub X [q] [], e) b → S.v x ∉ b.map (fun c => S.v c) →
          Spec K (S, d) (c.map (fun c => S.v c) ++ b.map fun c => S.v c).dedup := by
      by_cases h5 : S.w x ∈ c.map fun c => S.v c
      · exact ⟨x, y, Or.inl ⟨rfl, rfl⟩, ite_eq_left h5, hx, cx, fun b hb hp => swap_end_x h hm ht hb hp hc
          h5 fun c => by rw [List.mem_append]; exact or_comm⟩
      · exact ⟨y, x, Or.inr ⟨rfl, rfl⟩, ite_eq_right h5, hy, cy, fun b hb hp => swap_end_y h hm ht hb hp hc
          ((swap_xy h hm ht hc).resolve_left h5) fun c => by rw [List.mem_append]; exact or_comm⟩
    have hstep' : ∀ as', step (inputOf z K) (S, d) ([c] ++ as') = go ((S.sub X [q] [], e) ::
        if S.v x ∈ S.old as' 0 then S.rests d X x y else []) as'
        (if S.v x ∈ S.old as' 0 then S.old as' 0 ++ S.old as' 1 else
          c.map (fun c => S.v c) ++ S.old as' 0).dedup := by
      intro as'
      rw [hstep, List.singleton_append, old_zero, old_succ, old_succ, hj]
      rfl
    refine .ask (S.sub X [q] [], e) ((S.out (X ++ S.capE x y)).length ^ 3 +
      3 * (S.out (X ++ S.capE x y)).length) (by
        have := hstep' []
        rw [List.append_nil] at this
        rw [this]; rfl) hO (by omega) fun b hb => ?_
    by_cases hp : S.v x ∈ b.map fun c => S.v c
    · refine swap_rest_ends h hm ht hqe hb hp le_rfl fun as' => ?_
      rw [List.append_assoc, hstep', List.singleton_append, old_zero, old_succ, ite_eq_left hp, ite_eq_left hp]
      rfl
    · refine .done ?_ (hend b hb hp)
      rw [hstep', old_zero, ite_eq_right hp, ite_eq_right hp]
      rfl

end Swap

/-- **Every question ends with a right answer**: the four cases of `step` -/
theorem ends {q : Cpx × ℕ} (h : Ok K M q) :
    Ends (step (inputOf z K)) (Ok K M) (Spec K) (cost (inputOf z K)) q (cost (inputOf z K) q - 1) [] := by
  obtain ⟨S, d⟩ := q
  by_cases h0 : S.red (inputOf z K) d = true
  · cases hb : S.bridge with
    | some x => exact link_ends h hb
    | none =>
      cases hc : S.cut (inputOf z K) d with
      | some c => exact cut_ends h hb hc
      | none =>
        unfold red at h0
        rw [hb, hc] at h0
        exact Bool.noConfusion h0
  · have h0 := Bool.eq_false_iff.2 h0
    by_cases h2 : S.rank (inputOf z K) d = 2
    · obtain ⟨t, ht⟩ : ∃ t, (S.swaps (inputOf z K) d).head? = some t := by
        cases e : S.swaps (inputOf z K) d with
        | nil => exact absurd e (rank_two h2)
        | cons t l => exact ⟨t, rfl⟩
      exact swap_ends h h2 ht
    · exact move_ends h h0 h2

end Cpx

end Algorithm
