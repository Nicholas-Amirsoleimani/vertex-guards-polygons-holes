module

public import Corners.Core.PieceA
public import Corners.Core.Values

/-! # The plain triangles with a common apex

No reduction applies to `S`, and `z` is a vertex. The file proves Proposition 5.3,
Corollary 5.4, and Lemma 5.5.

* `Min.one_wish`, `Min.wish_end`: at most one loaded wall ends at `z`, and if one does, then `z` is
  the apex of no plain triangle.
* `Min.chain`, `Min.chain_exits`: take the plain triangles with apex `z` out. As many components are
  left, and each has exactly two links to them, both at `z`.
* `Min.chain_val`: their weights modulo 3.
* `Min.one_line`: the walls opposite `z` lie on one boundary curve.

`v0 z` is the number of plain triangles with apex `z`. The paper calls `z` a hub if there are at
least two; most statements here also hold for one. -/

@[expose] public section

noncomputable section

namespace Corners
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d c : D} {k ν : ℕ} {x y : D}
  {z : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t K : Finset D} {i j l : ℕ} {G : Finset V}

/-! ## The plain triangles with apex `z` -/

open Classical in
/-- the places of the plain triangles with apex `z`: the side opposite `z` is a wall without demand
-/
def pst (S : Reg D V) (m : ℕ) (ρ : ℕ → D) : Finset ℕ :=
  (range m).filter fun i => S.Post (S.nx (ρ i))

theorem mem_pst : i ∈ S.pst m ρ ↔ i < m ∧ S.Post (S.nx (ρ i)) := by
  simp only [pst, mem_filter, mem_range]

theorem Row.v0_eq (R : S.Row z m ρ) : S.v0 z = (S.pst m ρ).card := by
  classical
  have e : ((S.outs z).filter fun x => S.Post (S.nx x)) = (S.pst m ρ).image ρ := by
    ext x
    rw [mem_filter, mem_image, mem_outs]
    constructor
    · rintro ⟨h1, h3⟩
      obtain ⟨i, hi, e⟩ := (R.mem x).1 h1
      exact ⟨i, mem_pst.2 ⟨hi, e ▸ h3⟩, e⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨h1, h2⟩ := mem_pst.1 hi
      exact ⟨⟨R.memA h1, R.org_eq h1⟩, h2⟩
  have e2 : S.v0 z = ((S.outs z).filter fun x => S.Post (S.nx x)).card := by
    unfold v0
    congr!
  rw [e2, e, card_image_of_injOn]
  intro i hi j hj e
  exact R.index_inj (mem_pst.1 (mem_coe.1 hi)).1 (mem_pst.1 (mem_coe.1 hj)).1 e

/-- the first of the two situations of `Cut`: only the fan of `z` is taken out -/
theorem Row.cut (M : Min ν r S d k) (R : S.Row z m ρ) : S.Cut z m ρ (S.pst m ρ) ∅ where
  row := R
  sub := fun _ hi => (mem_pst.1 hi).1
  ts := ⟨empty_subset _, fun _ hx => (notMem_empty _ hx).elim⟩
  dis := fun _ hx => (notMem_empty _ hx).elim
  out := fun i hi hiI => by
    by_cases hl : S.Link (S.nx (ρ i))
    · exact Or.inr ⟨hl, notMem_empty _⟩
    · refine Or.inl (mem_wsh.2 ⟨i, hi, rfl, ?_⟩)
      have hA := M.glued.nxA _ (R.memA hi)
      exact ⟨⟨hA, hl⟩, Nat.pos_of_ne_zero fun h0 => hiI (mem_pst.2 ⟨hi, ⟨hA, hl⟩, h0⟩)⟩
  inn := fun i hi => by
    obtain ⟨_, h1, h2⟩ := mem_pst.1 hi
    refine ⟨fun hc => ?_, fun hl => (h1.2 hl).elim⟩
    obtain ⟨_, _, _, _, h3⟩ := mem_wsh.1 hc
    omega
  one := fun _ _ _ _ hx => (notMem_empty _ hx).elim

/-- the sides opposite `z` follow one another -/
theorem Row.dst_nx (M : Min ν r S d k) (R : S.Row z m ρ) (hi : i + 1 < m) :
    S.dst (S.nx (ρ i)) = S.org (S.nx (ρ (i + 1))) := by
  show S.org (S.pv (ρ i)) = S.dst (ρ (i + 1))
  rw [← (R.run M).lk_pv hi, M.glued.dst_lk (R.step i hi).1]

/-- the fan of `z` has at least two triangles -/
theorem Row.two_le (M : Min ν r S d k) (R : S.Row z m ρ) : 2 ≤ m :=
  ((R.run M).link_pv R.pos).1 (M.links_of_wall R.first).2

/-- if no loaded wall ends at `z`, only the plain triangles with apex `z` count for `z` -/
theorem Row.heavy_pst (M : Min ν r S d k) (R : S.Row z m ρ) (h0 : S.dm (ρ 0) = 0)
    (h1 : S.dm (S.pv (ρ (m - 1))) = 0) : S.heavy m ρ = S.pst m ρ := by
  ext l
  constructor
  · intro hl
    have h2 := (mem_heavy.1 hl).1
    rcases R.heavy_cases M hl with ⟨a1, -⟩ | ⟨a1, a2, -⟩ | ⟨a1, a2, -⟩
    · exact mem_pst.2 ⟨h2, a1⟩
    · rw [(R.wall_iff M.glued h2).1 a1, h0] at a2
      exact absurd a2 zero_ne_one
    · rw [(R.wall_pv_iff h2).1 a1, h1] at a2
      exact absurd a2 zero_ne_one
  · intro hl
    obtain ⟨h2, h3⟩ := mem_pst.1 hl
    exact mem_heavy.2 ⟨h2, Or.inl h3⟩

/-- if a loaded wall ends at `z`, then no other triangle counts for `z` -/
theorem Row.heavy_one (M : Min ν r S d k) (R : S.Row z m ρ) (h : 0 ∈ S.heavy m ρ ∨ m - 1 ∈ S.heavy m ρ) :
    (S.heavy m ρ).card = 1 :=
  R.fan.ends M (R.count M (h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩))
    (fun _ _ => ⟨notMem_empty _, notMem_empty _⟩) (fun _ _ _ _ => notMem_empty _) h

/-- **At most one loaded wall ends at `z`**: Proposition 5.3(a), first sentence. -/
theorem Min.one_wish (M : Min ν r S d k) (R : S.Row z m ρ) :
    S.dm (ρ 0) + S.dm (S.pv (ρ (m - 1))) ≤ 1 := by
  have h2 := R.two_le M
  have a1 := M.dm_le_one (R.memA R.pos)
  have a2 := M.dm_le_one (M.glued.pvA (R.memA (show m - 1 < m by omega)))
  by_contra hc
  have h0 : 0 ∈ S.heavy m ρ := mem_heavy.2 ⟨R.pos, Or.inr (Or.inl (by omega))⟩
  have h1 : m - 1 ∈ S.heavy m ρ := mem_heavy.2 ⟨by omega, Or.inr (Or.inr (by omega))⟩
  have := card_le_one.1 (R.heavy_one M (Or.inl h0)).le _ h0 _ h1
  omega

/-- **Proposition 5.3(b).** Let `z` be the apex of a plain triangle, and take all plain
triangles with apex `z` out. The components of the rest are as described in `Windows`. -/
theorem Min.chain (M : Min ν r S d k) (R : S.Row z m ρ) (hv : 1 ≤ S.v0 z) :
    S.Windows m ρ (S.pst m ρ) ∅ := by
  classical
  have h := M.glued
  have C := R.cut M
  have hm := R.two_le M
  have hl : m - 1 < m := by omega
  rw [R.v0_eq] at hv
  obtain ⟨p, hp⟩ := card_pos.1 hv
  obtain ⟨p1, p2⟩ := mem_pst.1 hp
  have hph : p ∈ S.heavy m ρ := mem_heavy.2 ⟨p1, Or.inl p2⟩
  -- no loaded wall ends at `z`
  have h0 : S.dm (ρ 0) = 0 := by
    by_contra h0
    have a1 : 0 ∈ S.heavy m ρ := mem_heavy.2 ⟨R.pos, Or.inr (Or.inl (Nat.pos_of_ne_zero h0))⟩
    have a2 := card_le_one.1 (R.heavy_one M (Or.inl a1)).le _ hph _ a1
    exact p2.1.2 (a2 ▸ (M.links_of_wall R.first).1)
  have h1 : S.dm (S.pv (ρ (m - 1))) = 0 := by
    by_contra h0
    have a1 : m - 1 ∈ S.heavy m ρ := mem_heavy.2 ⟨hl, Or.inr (Or.inr (Nat.pos_of_ne_zero h0))⟩
    have a2 := card_le_one.1 (R.heavy_one M (Or.inr a1)).le _ hph _ a1
    have a3 := (M.links_of_wall R.last).2
    rw [h.pv_pv (R.memA hl)] at a3
    exact p2.1.2 (a2 ▸ a3)
  have B := R.count M ⟨p, hph⟩
  rw [R.heavy_pst M h0 h1] at B
  refine M.windows C B h0 h1 fun x hx => ?_
  have h1 := M.two_exits (C.tset_lobe M (x := x)) ⟨x, Reg.Cut.lobe_self hx⟩ fun e =>
    (Reg.mem_wind.1 (Reg.Cut.lobe_sub (e.symm ▸ R.memA (C.sub p hp)))).2.1 p hp Reg.mem_tri_self
  refine h1.trans ((card_le_card (t := ((brd m (S.pst m ρ)).filter fun p =>
    ρ p.2 ∈ S.lobe ρ (S.pst m ρ) ∅ x).image fun p => S.gate ρ p.1 p.2) fun y hy => ?_).trans
    card_image_le)
  rcases C.lobe_exit M hx hy with h2 | ⟨a, b, h2, h3, h4⟩
  · exact (notMem_empty _ h2).elim
  · exact mem_image.2 ⟨(a, b), mem_filter.2 ⟨h2, h4⟩, h3.symm⟩

/-- **Proposition 5.3(a), second sentence**: if a loaded wall ends at `z`, then `z` is
the apex of no plain triangle. -/
theorem Min.wish_end (M : Min ν r S d k) (R : S.Row z m ρ)
    (h : S.dm (ρ 0) ≠ 0 ∨ S.dm (S.pv (ρ (m - 1))) ≠ 0) : S.v0 z = 0 := by
  by_contra hc
  have W := M.chain R (by omega)
  have h3 := R.pos
  have h1 := W.wish (ρ 0) (Reg.mem_band.2 ⟨0, h3, Reg.mem_tri_self⟩)
  have h2 := W.wish (S.pv (ρ (m - 1))) (Reg.mem_band.2 ⟨m - 1, by omega, Reg.pv_mem_tri⟩)
  rw [ite_eq_right (R.rho_not_wsh M h3)] at h1
  rw [ite_eq_right (R.pv_not_wsh M (by omega))] at h2
  omega

/-- the links from a component to the two posts beside its interval; they are different -/
theorem Windows.gates (M : Min ν r S d k) (C : S.Cut z m ρ I t) (W : S.Windows m ρ I t)
    (hn : Nxt I i j) :
    ρ (i + 1) ∈ S.exits (S.lobe ρ I t (ρ (i + 1))) ∧
      S.pv (ρ (j - 1)) ∈ S.exits (S.lobe ρ I t (ρ (i + 1))) ∧ ρ (i + 1) ≠ S.pv (ρ (j - 1)) := by
  have hi := W.nb i hn.1
  have hj := W.nb j hn.2.1
  have hjm := C.sub j hn.2.1
  have R := C.row.run M
  refine ⟨Reg.mem_exits.2 ⟨Reg.Cut.lobe_self (C.rho_wind M hi.2.1 hi.2.2.1),
    R.link_succ M.glued hi.2.1, W.lk_first M C hn.1⟩, Reg.mem_exits.2 ⟨?_,
    (R.link_pv (by omega)).2 (by omega), W.lk_last M C hn.2.1⟩, fun e => ?_⟩
  · rw [W.same i j hn]
    exact (C.tset_lobe M).pv_mem (Reg.Cut.lobe_self (C.rho_wind M (by omega) hj.2.2.2))
  · exact C.row.pv_ne M (show j - 1 < m by omega) (e ▸ C.row.org_eq hi.2.1)

/-- **Each component has exactly two links to the plain triangles with apex `z`, both at `z`**: the
end of Proposition 5.3(b). -/
theorem Min.chain_exits (M : Min ν r S d k) (R : S.Row z m ρ) (hv : 1 ≤ S.v0 z)
    (hn : Nxt (S.pst m ρ) i j) :
    S.exits (S.lobe ρ (S.pst m ρ) ∅ (ρ (i + 1))) = {ρ (i + 1), S.pv (ρ (j - 1))} := by
  have W := M.chain R hv
  obtain ⟨h1, h2, _⟩ := W.gates M (R.cut M) hn
  refine Subset.antisymm (fun x hx => ?_) (insert_subset h1 (singleton_subset_iff.2 h2))
  rw [mem_insert, mem_singleton]
  exact (W.ex i j hn x hx).resolve_left (notMem_empty _)

/-- The weights in Corollary 5.4: 1 modulo 3 for a component with one inner interval, 2
modulo 3 for the one with the first and the last interval. -/
theorem Min.chain_val (M : Min ν r S d k) (R : S.Row z m ρ) (hv : 1 ≤ S.v0 z)
    (hn : Nxt (S.pst m ρ) i j) :
    (i < j → (S.res (S.lobe ρ (S.pst m ρ) ∅ (ρ (i + 1)))).val6 % 18 = 0) ∧
      (j ≤ i → (S.res (S.lobe ρ (S.pst m ρ) ∅ (ρ (i + 1)))).val6 % 18 = 6) :=
  ⟨(M.chain R hv).inner M (R.cut M) hn, (M.chain R hv).outer M (R.cut M) hn⟩

/-- **Lemma 5.5.** The walls opposite `z` of the plain triangles with apex `z` lie on
one boundary curve, and this is not the curve of `z`. -/
theorem Min.one_line (M : Min ν r S d k) {ln : V → ℕ} {o : ℕ} (hP : S.Piece ln o)
    (R : S.Row z m ρ) : ∀ i ∈ S.pst m ρ, ln (S.org (S.nx (ρ i))) ≠ ln z ∧
      ∀ j ∈ S.pst m ρ, ln (S.org (S.nx (ρ i))) = ln (S.org (S.nx (ρ j))) := by
  classical
  intro i hi
  have h := M.glued
  have hv : 1 ≤ S.v0 z := by
    rw [R.v0_eq]
    exact card_pos.2 ⟨i, hi⟩
  have W := M.chain R hv
  have C := R.cut M
  have hwall : ∀ i ∈ S.pst m ρ, ln (S.org (S.pv (ρ i))) = ln (S.org (S.nx (ρ i))) := fun i hi =>
    hP.wall _ (Reg.mem_pst.1 hi).2.1
  refine ⟨fun e => ?_, posts_const (fun i => ln (S.org (S.nx (ρ i)))) (fun i j hn hij => ?_) i hi⟩
  · have h1 := (W.nb i hi).2.1
    refine M.two_lines hP (R.step i h1).1 ?_
    rw [hwall i hi, e, h.dst_pv (R.memA (C.sub i hi)), R.org_eq (C.sub i hi)]
  · have hi := W.nb i hn.1
    have hj := W.nb j hn.2.1
    have hjm := C.sub j hn.2.1
    have g := W.gates M C hn
    have e1 : S.dst (S.pv (ρ (j - 1))) = z := by
      rw [h.dst_pv (R.memA (by omega)), R.org_eq (by omega)]
    have e2 := Reg.two_exits_line h (C.tset_lobe M) (M.chain_exits R hv hn) g.2.2 hP.lab
      (show ln (S.org (ρ (i + 1))) = ln (S.dst (S.pv (ρ (j - 1)))) by rw [e1, R.org_eq hi.2.1])
      (M.two_lines hP (Reg.mem_exits.1 g.1).2.1).symm
    have e2 : ln (S.org (S.pv (ρ (j - 1)))) = ln (S.org (S.nx (ρ (i + 1)))) := e2
    have e3 := R.dst_nx M (show j - 1 + 1 < m by omega)
    rw [show j - 1 + 1 = j by omega] at e3
    show ln (S.org (S.nx (ρ i))) = ln (S.org (S.nx (ρ j)))
    rw [← e3, ← hwall i hn.1]
    have e4 : S.org (S.pv (ρ i)) = S.org (S.nx (ρ (i + 1))) := R.dst_nx M hi.2.1
    rw [e4]
    exact e2.symm

end Reg
end Corners
