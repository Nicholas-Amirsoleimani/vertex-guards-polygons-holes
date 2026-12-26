module

public import Corners.Core.End

/-! # The steps, as the program makes them

A round of the program finds one of the steps of `round`, asks for answers of smaller complexes, and puts them
together. This file collects what is needed to check such a round: the questions are complexes (`OK`) and smaller, and
answers for them give an answer for `S`. No minimality is used in the first three steps.

| step | the questions | the answer for `S` |
|---|---|---|
| one triangle | none (`one_cut`) | `Ans.cut` with `Q = S.A` |
| a cut `(Q, A)` | `S.quest C A` for the components `C` (`cut_ok`) | `Ans.cut` |
| one link `x` out of `B` | first `S.A \ B`, then `B` (`link_side`, `link_lt`, `link_ok`, `link_end`, `link_ok'`) | `link_right` |
| the replacement of `X` | the new complex (`CapOf.ok`, `CapOf.card`), `X` (`Side.ask_ok`, `Swap.lt`), and the rest (`Swap.rest_ok`) | `CapOf.sound_x`, `CapOf.sound_y`, `Side.sound_p` |

The answer for the new complex contains `S.dst x` or `S.org y` (`CapOf.ends`), an answer for `X` with the demand on `x`
contains `S.org x` or `S.dst x` (`Side.of_ans`). -/

@[expose] public section

noncomputable section

namespace Corners
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d x y : D} {k m : ℕ} {B C Q X : Finset D}
  {A G₁ G₂ : Finset V}

/-! ## Cuts -/

/-- if everything is taken out, the step needs only the vertices of `A` -/
theorem cheap_all (h : A.card ≤ k) : S.Cheap k S.A A := by
  unfold Cheap comps
  rw [Finset.sdiff_self, Finset.image_empty, Finset.sum_empty, Finset.sum_empty]
  omega

/-- **One triangle is a cut step**: `Q` is the whole complex -/
theorem one_cut (hS : S.OK) (hd : d ∈ S.A) (hA : S.tri d = S.A) (hv : S.val6 ≤ 18 * k + 6) :
    ∃ A : Finset V, (∀ v ∈ A, ∃ x ∈ S.A, S.org x = v) ∧ S.CutOK d S.A A ∧ S.Cheap k S.A A := by
  obtain ⟨A, h1, h2, h3, h4, h5⟩ := one_guards hS hd hA hv
  exact ⟨A, h2, ⟨hS.glued.tset_A, fun x hx => Or.inl (h3 x hx), h4, h5⟩, cheap_all h1⟩

/-- **The questions of a cut step** are complexes, and they are smaller -/
theorem cut_ok (hS : S.OK) (hQ : S.TSet Q) (hne : Q.Nonempty) (hC : C ∈ S.comps (S.A \ Q)) :
    (S.quest C A).OK ∧ C.Nonempty ∧ C.card < S.A.card := by
  have h := hS.glued
  have tY : S.TSet (S.A \ Q) := hQ.compl h
  refine ⟨quest_ok hS (comp_tset h tY hC) (comp_conn h tY hC), (comp_conn h tY hC).1, ?_⟩
  obtain ⟨x, hx⟩ := hne
  exact Finset.card_lt_card (Finset.ssubset_iff_of_subset ((comp_sub h tY hC).trans Finset.sdiff_subset) |>.2
    ⟨x, hQ.1 hx, fun h3 => (Finset.mem_sdiff.1 (comp_sub h tY hC h3)).2 hx⟩)

/-! ## One link -/

/-- one of the two sides of the link can be taken as `B` -/
theorem link_side (hS : S.OK) (hv : S.val6 = 18 * k + 6) (hB : S.TSet B) (hx : S.exits B = {x}) :
    (S.res B).val6 % 18 = 6 ∨ (S.res B).val6 % 18 = 12 ∨
      (S.exits (S.A \ B) = {S.lk x} ∧ (S.res (S.A \ B)).val6 % 18 = 12) := by
  have h := hS.glued
  have h3 : (S.res B).val6 + (S.res (S.A \ B)).val6 = S.val6 + 6 * (S.exits B).card := h.val6_split hB
  rw [hx, Finset.card_singleton, hv] at h3
  obtain ⟨b, hb⟩ := (h.res hB).six_dvd
  rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with h5 | h5 | h5
  · exact Or.inr (Or.inr ⟨one_exit_compl h hx, by omega⟩)
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))

/-- both sides of the link are smaller than `S` -/
theorem link_lt (hB : S.TSet B) (hx : S.exits B = {x}) :
    x ∈ B ∧ S.lk x ∈ S.A \ B ∧ B.card < S.A.card ∧ (S.A \ B).card < S.A.card := by
  obtain ⟨hxB, hxl, hxo⟩ := mem_exits.1 (show x ∈ S.exits B from hx ▸ Finset.mem_singleton_self x)
  exact ⟨hxB, Finset.mem_sdiff.2 ⟨hxl.2.1, hxo⟩,
    Finset.card_lt_card (Finset.ssubset_iff_of_subset hB.1 |>.2 ⟨S.lk x, hxl.2.1, hxo⟩),
    Finset.card_lt_card (Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.2
      ⟨x, hxl.1, fun h3 => (Finset.mem_sdiff.1 h3).2 hxB⟩)⟩

/-- **The step with one link**: `m` more demands on the link for the side `S.A \ B`; then `m` demands at a vertex of the
link for `B`. The number `m` is given by the weight of `B` -/
theorem link_right [DecidableEq V] {w e₁ e₂ : D} (hS : S.OK) (hE : S.Exact) (hd : d ∈ S.A) (hv : S.val6 = 18 * k + 6)
    (hB : S.TSet B) (hx : S.exits B = {x}) (hm : m ≤ 1) (hw6 : (S.res B).val6 % 18 = 6 + 6 * m)
    (he₂ : e₂ ∈ S.A \ B) (hd₂ : d ∈ S.A \ B → e₂ ∈ S.tri d)
    (h2 : ((S.res (S.A \ B)).more (wishAt (S.lk x) m) fun _ => 0).Ans r e₂ G₂)
    (hw : (S.res B).Wall w) (hwG : 0 < m → S.org w ∈ G₂) (he₁ : e₁ ∈ B) (hd₁ : d ∈ B → e₁ ∈ S.tri d)
    (h1 : ((S.res B).more (fun _ => 0) (wishAt w m)).Ans r e₁ G₁) : S.Ans r d (G₁ ∪ G₂) := by
  have h3 : (S.res B).val6 + (S.res (S.A \ B)).val6 = S.val6 + 6 * (S.exits B).card := hS.glued.val6_split hB
  rw [hx, Finset.card_singleton, hv] at h3
  have a1 := Nat.div_add_mod (S.res B).val6 18
  exact Ans.link (i := (S.res B).val6 / 18) (j := k - (S.res B).val6 / 18) hS hE hd hB hx hm (by omega) (by omega)
    he₁ hd₁ he₂ hd₂ hw h2 hwG h1

/-! ## The replacement -/

theorem Swap.lt (h : S.Swap d X x y) (M : S.Base d k) : X.card < S.A.card := by
  obtain ⟨κ, c₁, c₂, H, -⟩ := h
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨H.ts.1, fun e => H.nd (e ▸ M.hd)⟩)

/-- **What is left without `X` and its neighbors** is nothing or a smaller complex; it is asked if the answer for `X`
contains `S.org x` -/
theorem Swap.rest_ok (h : S.Swap d X x y) (M : Min 0 r S d k) :
    S.A \ (X ∪ S.capE x y) = ∅ ∨
      ((S.res (S.A \ (X ∪ S.capE x y))).OK ∧ (S.A \ (X ∪ S.capE x y)).card < S.A.card) := by
  obtain ⟨κ, c₁, c₂, H, hj, -⟩ := h
  refine (H.rest_ok M (H.pcut M hj)).imp_right fun h1 => ⟨h1, ?_⟩
  exact Finset.card_lt_card (Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.2 ⟨x, H.ts.1 H.x_mem.1, fun h4 =>
    (Finset.mem_sdiff.1 h4).2 (Finset.mem_union_left _ H.x_mem.1)⟩)

end Reg
end Corners
