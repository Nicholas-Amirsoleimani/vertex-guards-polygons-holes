module

public import Algorithm.CpxReg
public import Corners.Core.Comps

/-!
# Walks and components on the tables

Not needed to read the final theorem.  Some functions of `Cpx.lean` contain a loop that only looks for something:
* `home x` goes back around the vertex of `x` until it comes to a wall: the wall where the fan of `x` begins
  (`home_run`);
* `comp x` grows from `x` until nothing changes: the component of `x` (`comp_eq`, `comp_fin`), and `comps` is
  the list of all components (`comps_fin`, `comps_sum`);
* `half x` and `part x y` are the components of `x` after one or two links are undone: a connected part that
  only these links leave (`half_eq`, `part_eq`).
-/

@[expose] public section

namespace Algorithm

open Corners Corners.Dir

namespace Cpx

variable {S : Cpx} {g : ℕ → ℝ} {x y : ℕ} {L X Y : List ℕ}

/-! ### 1. The wall where a fan begins -/

/-- one step of `home`: over the link `y`, back around the vertex -/
def hop (S : Cpx) (y : ℕ) : ℕ := if S.link y then S.n (S.l y) else y

theorem home_hop : S.home x = S.hop^[S.A.length] x := rfl

theorem hop_link (h : (S.reg g).Link x) : S.hop x = (S.reg g).back x := by
  unfold hop
  rw [ite_eq_left (link_iff.2 h)]
  rfl

theorem hop_stop (h : ¬ (S.reg g).Link x) : S.hop x = x := by
  unfold hop
  rw [ite_eq_right fun h1 => h (link_iff.1 h1)]

/-- the name stays the same -/
theorem home_v (hG : (S.reg g).Glued) : S.v (S.home x) = S.v x := by
  have h1 : ∀ y, S.v (S.hop y) = S.v y := by
    intro y
    by_cases hy : (S.reg g).Link y
    · rw [hop_link hy]
      exact hG.org_back hy
    · rw [hop_stop hy]
  rw [home_hop]
  induction S.A.length generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih, h1]

/-- **`home x` is the wall where the fan of `x` begins** -/
theorem home_run (hO : (S.reg g).OK) (hx : x ∈ S.A) : (S.reg g).Run x (S.home x) := by
  obtain ⟨ln, o, hP⟩ := hO
  obtain ⟨n, h1, -, h3⟩ := hP.exists_first (mem_A.2 hx)
  -- the first `n` steps go back around the vertex
  have h4 : ∀ m ≤ n, S.hop^[m] x = (S.reg g).back^[m] x := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro hm
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega), hop_link (h3 m (by omega))]
  -- these darts are different, so there are at most `|A|` steps
  have h5 : ∀ i j, i < j → j < n → (S.reg g).back^[i] x ≠ (S.reg g).back^[j] x := by
    intro i j hij hj e
    have h6 : (S.reg g).back^[n - j + i] x = (S.reg g).back^[n] x := by
      rw [Function.iterate_add_apply, e, ← Function.iterate_add_apply, Nat.sub_add_cancel hj.le]
    have h7 := h3 (n - j + i) (by omega)
    rw [h6] at h7
    exact h1.2 h7
  have h8 : n ≤ S.A.length := by
    have h9 : (Finset.range n).card ≤ (S.reg g).A.card := by
      refine Finset.card_le_card_of_injOn (fun m => (S.reg g).back^[m] x) (fun m hm => ?_) fun i hi j hj e => ?_
      · exact (h3 m (Finset.mem_range.1 (Finset.mem_coe.1 hm))).1
      · have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
        have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
        rcases Nat.lt_trichotomy i j with l | l | l
        · exact absurd e (h5 i j l hj')
        · exact l
        · exact absurd e.symm (h5 j i l hi')
    rw [Finset.card_range] at h9
    exact h9.trans (List.toFinset_card_le _)
  refine ⟨n, ?_, ?_, h3⟩
  · rw [home_hop, ← Nat.sub_add_cancel h8, Function.iterate_add_apply, h4 n le_rfl,
      Function.iterate_fixed (hop_stop h1.2)]
  · rw [home_hop, ← Nat.sub_add_cancel h8, Function.iterate_add_apply, h4 n le_rfl,
      Function.iterate_fixed (hop_stop h1.2)]
    exact h1

/-- `home x` is a wall in use -/
theorem home_wall (hO : (S.reg g).OK) (hx : x ∈ S.A) : (S.reg g).Wall (S.home x) := by
  obtain ⟨_, _, h, _⟩ := home_run hO hx
  exact h

/-! ### 2. The component of a dart -/

theorem mem_grow : y ∈ S.grow L ↔ y ∈ S.A ∧ ∃ z ∈ L, y = z ∨ y = S.n z ∨ y = S.l z := by
  unfold grow
  rw [List.mem_filter, decide_eq_true_eq]

/-- a component is a filter of the list of all darts -/
theorem comp_grow (hx : x ∈ S.A) : ∃ L, S.comp x = S.grow L := by
  have h1 := List.length_pos_of_mem hx
  refine ⟨(fun L => S.grow L)^[S.A.length - 1] [x], ?_⟩
  unfold comp
  conv_lhs => rw [show S.A.length = S.A.length - 1 + 1 by omega]
  exact Function.iterate_succ_apply' _ _ _

/-- after `|A|` steps nothing changes any more -/
theorem comp_stop (hx : x ∈ S.A) : ∀ y ∈ S.grow (S.comp x), y ∈ S.comp x := by
  let F : ℕ → List ℕ := fun i => (fun L => S.grow L)^[i] [x]
  have hF : ∀ i, F (i + 1) = S.grow (F i) := fun i => Function.iterate_succ_apply' _ _ _
  have hA : ∀ i, ∀ y ∈ F i, y ∈ S.A := by
    intro i y hy
    cases i with
    | zero => rw [List.mem_singleton.1 hy]; exact hx
    | succ i => rw [hF] at hy; exact (mem_grow.1 hy).1
  have key : ∀ i, (∀ y ∈ S.grow (F i), y ∈ F i) ∨ i + 1 ≤ (F i).toFinset.card := by
    intro i
    induction i with
    | zero => exact Or.inr (by simp [F])
    | succ i ih =>
      rcases ih with h1 | h1
      · refine Or.inl fun y hy => ?_
        rw [hF] at hy ⊢
        obtain ⟨h2, z, h3, h4⟩ := mem_grow.1 hy
        exact mem_grow.2 ⟨h2, z, h1 z h3, h4⟩
      · by_cases h2 : ∀ y ∈ S.grow (F i), y ∈ F i
        · refine Or.inl fun y hy => ?_
          rw [hF] at hy ⊢
          obtain ⟨h2', z, h3, h4⟩ := mem_grow.1 hy
          exact mem_grow.2 ⟨h2', z, h2 z h3, h4⟩
        · push Not at h2
          obtain ⟨y, h3, h4⟩ := h2
          refine Or.inr ?_
          have h5 : (F i).toFinset ⊂ (F (i + 1)).toFinset := by
            refine Finset.ssubset_iff_of_subset (fun z hz => ?_) |>.2
              ⟨y, by rw [hF]; exact List.mem_toFinset.2 h3, fun h => h4 (List.mem_toFinset.1 h)⟩
            rw [hF]
            have hz' := List.mem_toFinset.1 hz
            exact List.mem_toFinset.2 (mem_grow.2 ⟨hA i z hz', z, hz', Or.inl rfl⟩)
          have h6 := Finset.card_lt_card h5
          omega
  rcases key S.A.length with h1 | h1
  · exact h1
  · exfalso
    have h2 : (F S.A.length).toFinset ⊆ S.A.toFinset := fun y hy =>
      List.mem_toFinset.2 (hA _ y (List.mem_toFinset.1 hy))
    have h3 := (Finset.card_le_card h2).trans (List.toFinset_card_le _)
    omega

theorem mem_comp_self (hx : x ∈ S.A) : x ∈ S.comp x := by
  unfold comp
  induction S.A.length with
  | zero => exact List.mem_singleton_self x
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact mem_grow.2 ⟨hx, x, ih, Or.inl rfl⟩

/-- the elements of `comp x` are those of the component -/
theorem mem_comp (hG : (S.reg g).Glued) (hx : x ∈ S.A) : y ∈ S.comp x ↔ y ∈ (S.reg g).cmp x := by
  have hc : (S.reg g).Closed ((S.reg g).cmp x) := hG.cmp_closed
  constructor
  · have h1 : ∀ m, ∀ y ∈ (fun L => S.grow L)^[m] [x], y ∈ (S.reg g).cmp x := by
      intro m
      induction m with
      | zero =>
        intro y hy
        rw [List.mem_singleton.1 hy]
        exact Reg.mem_cmp_self (mem_A.2 hx)
      | succ m ih =>
        intro y hy
        rw [Function.iterate_succ_apply'] at hy
        obtain ⟨h2, z, h3, h4⟩ := mem_grow.1 hy
        have h5 := ih z h3
        rcases h4 with rfl | rfl | rfl
        · exact h5
        · exact hc.1.2 z h5
        · by_cases h6 : S.l z = z
          · rw [h6]; exact h5
          · exact hc.2 z h5 ⟨Reg.cmp_sub h5, mem_A.2 h2, h6⟩
    exact h1 _ y
  · intro hy
    have h0 : ∀ z ∈ S.comp x, z ∈ S.A := by
      obtain ⟨L, hL⟩ := comp_grow hx
      rw [hL]
      exact fun z hz => (mem_grow.1 hz).1
    have h1 : (S.reg g).Closed (S.comp x).toFinset := by
      refine ⟨⟨fun z hz => ?_, fun z hz => ?_⟩, fun z hz hl => ?_⟩
      · exact mem_A.2 (h0 z (List.mem_toFinset.1 hz))
      · have h2 := List.mem_toFinset.1 hz
        exact List.mem_toFinset.2 (comp_stop hx _ (mem_grow.2
          ⟨mem_A.1 (hG.nxA z (mem_A.2 (h0 z h2))), z, h2, Or.inr (Or.inl rfl)⟩))
      · have h2 := List.mem_toFinset.1 hz
        exact List.mem_toFinset.2 (comp_stop hx _ (mem_grow.2 ⟨mem_A.1 hl.2.1, z, h2, Or.inr (Or.inr rfl)⟩))
    exact List.mem_toFinset.1 (h1.cmp_sub (List.mem_toFinset.2 (mem_comp_self hx)) hy)

/-- **`comp x` is the component of `x`**, in the order of the list of all darts -/
theorem comp_eq (hG : (S.reg g).Glued) (hx : x ∈ S.A) :
    S.comp x = S.A.filter fun y => decide (y ∈ (S.reg g).cmp x) := by
  obtain ⟨L, hL⟩ := comp_grow hx
  have h1 : ∀ y ∈ S.A, decide (∃ z ∈ L, y = z ∨ y = S.n z ∨ y = S.l z) = decide (y ∈ (S.reg g).cmp x) := by
    intro y hy
    refine decide_eq_decide.2 ?_
    rw [← mem_comp hG hx, hL, mem_grow]
    exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
  rw [hL]
  exact List.filter_congr h1

theorem comp_fin (hG : (S.reg g).Glued) (hx : x ∈ S.A) : (S.comp x).toFinset = (S.reg g).cmp x := by
  ext y
  rw [List.mem_toFinset, mem_comp hG hx]

theorem comp_nodup (h : S.A.Nodup) (hx : x ∈ S.A) : (S.comp x).Nodup := by
  obtain ⟨L, hL⟩ := comp_grow hx
  rw [hL]
  exact h.filter _

/-! ### 3. All components -/

theorem mem_comps {C : List ℕ} : C ∈ S.comps ↔ ∃ x ∈ S.A, S.comp x = C := by
  unfold comps
  rw [List.mem_dedup, List.mem_map]

/-- **`comps` is the list of the components**, each of them once -/
theorem comps_fin (hG : (S.reg g).Glued) (hY : Y.Nodup) (tY : (S.reg g).TSet Y.toFinset) :
    ((S.res Y).comps.map List.toFinset).Nodup ∧
      ((S.res Y).comps.map List.toFinset).toFinset = (S.reg g).comps Y.toFinset ∧
      ∀ C ∈ (S.res Y).comps, C.Nodup ∧ C ≠ [] := by
  have hR : ((S.res Y).reg g).Glued := hG.res tY
  refine ⟨List.Nodup.map_on (fun C hC C' hC' e => ?_) (List.nodup_dedup _), ?_, fun C hC => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_comps.1 hC
    obtain ⟨y, hy, rfl⟩ := mem_comps.1 hC'
    rw [comp_fin hR hx, comp_fin hR hy] at e
    rw [comp_eq hR hx, comp_eq hR hy, e]
  · ext C
    rw [List.mem_toFinset, List.mem_map, Reg.mem_comps]
    constructor
    · rintro ⟨C, hC, rfl⟩
      obtain ⟨x, hx, rfl⟩ := mem_comps.1 hC
      exact ⟨x, List.mem_toFinset.2 hx, (comp_fin hR hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ (S.res Y).A := List.mem_toFinset.1 hx
      exact ⟨_, mem_comps.2 ⟨x, hx', rfl⟩, comp_fin hR hx'⟩
  · obtain ⟨x, hx, rfl⟩ := mem_comps.1 hC
    exact ⟨comp_nodup hY hx, List.ne_nil_of_mem (mem_comp_self hx)⟩

/-- a sum over the list `comps` is a sum over the components -/
theorem comps_sum (hG : (S.reg g).Glued) (hY : Y.Nodup) (tY : (S.reg g).TSet Y.toFinset) {f' : List ℕ → ℕ}
    {f : Finset ℕ → ℕ} (h : ∀ C : List ℕ, C.Nodup → f' C = f C.toFinset) :
    ((S.res Y).comps.map f').sum = ∑ C ∈ (S.reg g).comps Y.toFinset, f C := by
  obtain ⟨h1, h2, h3⟩ := comps_fin hG hY tY
  rw [← h2, List.sum_toFinset _ h1, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun C hC => h C (h3 C hC).1)

/-! ### 4. A part that is cut off -/

/-- `T` has the triangles of `S`; the part `X` is connected; no link of `T` leaves it, and inside of it `T` has
the links of `S`.  Then `X` is a component of `T` -/
theorem cmp_part {S T : Reg ℕ ℕ} {X : Finset ℕ} (hT : T.Glued) (hA : T.A = S.A) (hn : T.nx = S.nx)
    (tX : S.TSet X) (hc : (S.res X).Conn) (h1 : ∀ z ∈ X, T.Link z → T.lk z ∈ X)
    (h2 : ∀ z ∈ X, (S.res X).Link z → T.lk z = S.lk z) (hx : x ∈ X) : T.cmp x = X := by
  have h3 : T.Closed X := ⟨⟨by rw [hA]; exact tX.1, by rw [hn]; exact tX.2⟩, h1⟩
  have h4 : T.cmp x ⊆ X := h3.cmp_sub hx
  have h5 : T.Closed (T.cmp x) := hT.cmp_closed
  have h6 : (S.res X).Closed (T.cmp x) := by
    refine ⟨⟨h4, fun z hz => ?_⟩, fun z hz hl => ?_⟩
    · have h7 := h5.1.2 z hz
      rwa [hn] at h7
    · have h7 := h2 z (h4 hz) hl
      have h8 : T.Link z := by
        refine ⟨h5.1.1 hz, ?_, ?_⟩
        · rw [h7, hA]; exact tX.1 hl.2.1
        · rw [h7]; exact hl.2.2
      have h9 := h5.2 z hz h8
      rwa [h7] at h9
  exact hc.2 _ h6 ⟨x, Reg.mem_cmp_self (h3.1.1 hx)⟩

/-- **The part on one side of a link** -/
theorem half_eq (hG : (S.reg g).Glued) {B : List ℕ} (tB : (S.reg g).TSet B.toFinset)
    (hc : ((S.reg g).res B.toFinset).Conn) (hx : (S.reg g).exits B.toFinset = {x}) :
    (S.half x).toFinset = B.toFinset := by
  obtain ⟨hxB, hxl, hxo⟩ := Reg.mem_exits.1
    (show x ∈ (S.reg g).exits B.toFinset from hx ▸ Finset.mem_singleton_self x)
  have hT : ((S.unlink x).reg g).Glued := by rw [reg_unlink]; exact hG.unlink hxl
  have hxA : x ∈ (S.unlink x).A := (mem_A (S := S) (g := g)).1 hxl.1
  unfold half
  rw [comp_fin hT hxA, reg_unlink]
  refine cmp_part (S := S.reg g) (hG.unlink hxl) rfl rfl tB hc (fun z hz hl => ?_) (fun z hz hl => ?_) hxB
  · obtain ⟨h1, h2, h3⟩ := (hG.link_unlink hxl).1 hl
    rw [Reg.unlink_lk_ne (by rintro (h | h); exacts [h2 h, h3 h])]
    by_contra h4
    have h5 : z ∈ (S.reg g).exits B.toFinset := Reg.mem_exits.2 ⟨hz, h1, h4⟩
    rw [hx] at h5
    exact h2 (Finset.mem_singleton.1 h5)
  · refine Reg.unlink_lk_ne ?_
    rintro (rfl | rfl)
    · exact hxo hl.2.1
    · exact hxo hz

/-- **The part behind two links** -/
theorem part_eq (hG : (S.reg g).Glued) {X : List ℕ} (tX : (S.reg g).TSet X.toFinset)
    (hc : ((S.reg g).res X.toFinset).Conn) (hx : (S.reg g).exits X.toFinset = {x, y}) (hl : S.l x ≠ y) :
    (S.part x y).toFinset = X.toFinset := by
  obtain ⟨hxX, hxl, hxo⟩ := Reg.mem_exits.1
    (show x ∈ (S.reg g).exits X.toFinset from hx ▸ Finset.mem_insert_self x _)
  obtain ⟨hyX, hyl, hyo⟩ := Reg.mem_exits.1
    (show y ∈ (S.reg g).exits X.toFinset from hx ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  have hU := hG.unlink hxl
  -- the partner of `z` after both links are undone
  have key : ∀ z, (((S.reg g).unlink x).unlink y).lk z =
      if z = x ∨ z = S.l x ∨ z = y ∨ z = S.l y then z else S.l z := by
    intro z
    by_cases hyx : y = x
    · subst hyx
      have e1 : ((S.reg g).unlink y).lk y = y := Reg.unlink_lk_eq (Or.inl rfl)
      rw [Reg.unlink_lk _ y z, e1, Reg.unlink_lk _ y z]
      show (if z = y ∨ z = y then z else if z = y ∨ z = S.l y then z else S.l z) = _
      split_ifs <;> first | rfl | (exfalso; tauto)
    · have e1 : ((S.reg g).unlink x).lk y = S.l y := by
        rw [Reg.unlink_lk]
        exact ite_eq_right (by rintro (h | h); exacts [hyx h, hl h.symm])
      rw [Reg.unlink_lk _ y z, e1, Reg.unlink_lk _ x z]
      show (if z = y ∨ z = S.l y then z else if z = x ∨ z = S.l x then z else S.l z) = _
      split_ifs <;> first | rfl | (exfalso; tauto)
  have hT : (((S.reg g).unlink x).unlink y).Glued := by
    by_cases hyx : y = x
    · subst hyx
      have e : ((S.reg g).unlink y).unlink y = (S.reg g).unlink y := by
        refine Reg.ext rfl rfl ?_ rfl rfl rfl rfl
        funext z
        rw [key, Reg.unlink_lk]
        show _ = if z = y ∨ z = S.l y then z else S.l z
        split_ifs <;> first | rfl | (exfalso; tauto)
      rw [e]
      exact hU
    · exact hU.unlink ((hG.link_unlink hxl).2 ⟨hyl, hyx, fun h => hl h.symm⟩)
  have e0 : ((S.unlink x).unlink y).reg g = ((S.reg g).unlink x).unlink y := by rw [reg_unlink, reg_unlink]
  have hxA : x ∈ ((S.unlink x).unlink y).A := (mem_A (S := S) (g := g)).1 hxl.1
  unfold part
  rw [comp_fin (by rw [e0]; exact hT) hxA, e0]
  refine cmp_part (S := S.reg g) hT rfl rfl tX hc (fun z hz h => ?_) (fun z hz h => ?_) hxX
  · have h1 := h.2.2
    rw [key] at h1 ⊢
    split_ifs at h1 ⊢ with h2
    · exact absurd rfl h1
    · by_contra h4
      have h5 : z ∈ (S.reg g).exits X.toFinset := by
        have h6 := h.2.1
        rw [key, ite_eq_right h2] at h6
        exact Reg.mem_exits.2 ⟨hz, ⟨tX.1 hz, h6, h1⟩, h4⟩
      rw [hx, Finset.mem_insert, Finset.mem_singleton] at h5
      tauto
  · rw [key]
    refine ite_eq_right ?_
    rintro (rfl | rfl | rfl | rfl)
    · exact hxo h.2.1
    · exact hxo hz
    · exact hyo h.2.1
    · exact hyo hz

theorem half_nodup (h : S.A.Nodup) (hx : x ∈ S.A) : (S.half x).Nodup := comp_nodup (S := S.unlink x) h hx

theorem part_nodup (h : S.A.Nodup) (hx : x ∈ S.A) : (S.part x y).Nodup :=
  comp_nodup (S := (S.unlink x).unlink y) h hx

end Cpx

end Algorithm
