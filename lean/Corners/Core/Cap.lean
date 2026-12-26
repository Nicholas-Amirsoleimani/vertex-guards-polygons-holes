module

public import Corners.Core.CapAlone

/-! # One triangle in place of `X`

Section 10. `X` is a fragment that is not trivial. It is an M_j or an inner A (`κ.jins = 0`), and it is rigid. The darts
`x : p → x'` and `y : y' → p` are its sides at the two links to the rest `R` of `S`. `S.Swap d X x y` says all this.
Then the replacement is right, if no reduction applies to `S` (`M : Min 0 r S d k`):

1. Replace `X` by a single triangle `E` with the loaded wall `x'y'`. An answer `G₀` for the new complex contains `x'`
   or `y'` (`CapOf.ends`).
2. If it contains `x'`, take an answer `G₁` for `X` alone, with one more demand on `x` and with the root `y`. It
   contains `p` or `x'`.
3. If `G₁` does not contain `p`, then `x'` lies in both, and `G₀ ∪ G₁` is an answer for `S` (`CapOf.sound_x`).
4. If `G₁` contains `p`, the new complex is not needed: `Side.sound_p` in `CapAlone.lean`.

If `G₀` contains `y'`, exchange `x` and `y` in steps 2 to 4 (`CapOf.sound_y`). Together with answers for all smaller
complexes this gives an answer for `S` (`Swap.solve`).

The parts, all in the namespace `Corners.Reg`:

| file | content |
|---|---|
| `CapDefs` | the new complex `capReg`, the hypotheses `CapOf`, and the angles of `E` (`Side.cap_angles`) |
| `CapRest` | the angles of the rest at `x'` and `y'` (`Side.rest_lt`) |
| `CapReg` | links and walls of the new complex, its weight (`CapOf.val6`) and its size (`CapOf.card`) |
| `CapOk` | the new complex is a complex (`CapOf.ok`) |
| `CapLift` | flips of the new complex are flips of `S` in the rest (`CapOf.lift`) |
| `CapBack`, `CapLean` | Lemma 10.3 (`CapOf.gate_mark`, `CapOf.lean_x`, `CapOf.lean_y`) |
| `CapGlue` | the union is a good set (`CapOf.glue`) |
| `CapSolve` | what an answer for `X` gives (`Side.of_ans`) |
| `CapAlone` | the case that `p` is a guard (`Side.sound_p`) | -/

@[expose] public section

noncomputable section

namespace Corners
namespace Reg

/-- **The replacement can be made at `X`**: a fragment that is not trivial, inner, not a Z, and rigid -/
def Swap {D V : Type} [DecidableEq D] (S : Reg D V) (d : D) (X : Finset D) (x y : D) : Prop :=
  ∃ κ c₁ c₂, S.Side d X x y κ ∧ κ.jins = 0 ∧ X.card ≠ 3 ∧ S.Inn X (S.org x) ∧ S.Rigid X (S.org x) c₁ c₂

/-- **A nontrivial fragment** of `S` or of its mirror image -/
def Big {D V : Type} [DecidableEq D] (S : Reg D V) (d : D) (X : Finset D) : Prop :=
  X.card ≠ 3 ∧ ∃ x y κ, S.Side d X x y κ ∨ S.mir.Side d X x y κ

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d x y o : D} {k : ℕ}
  {X : Finset D} {κ : Gate D} {c₁ c₂ : V} {α β γ : ℝ} {G₀ G₁ : Finset V}

/-- the third dart of `E` can be the side of `X` after `x` -/
theorem Side.nx_third (H : S.Side d X x y κ) (M : Min 0 r S d k) :
    S.nx x ∈ X ∧ S.nx x ≠ x ∧ S.nx x ≠ y :=
  ⟨H.ts.2 x H.x_mem.1, M.glued.nx1 x (H.ts.1 H.x_mem.1), fun e =>
    (H.three_names M).2.2 (show S.org (S.nx x) = S.org y by rw [e])⟩

/-- **Everything for the replacement**: there are angles for `E`, and with every choice of them the lemmas about
`CapOf` apply -/
theorem Swap.cap (h : S.Swap d X x y) (M : Min 0 r S d k) : ∃ κ c₁ c₂, S.Side d X x y κ ∧ κ.jins = 0 ∧
    S.Inn X (S.org x) ∧ S.Rigid X (S.org x) c₁ c₂ ∧ (∃ α β γ, S.CapAng X x y c₁ c₂ α β γ) ∧
      ∀ α β γ, S.CapAng X x y c₁ c₂ α β γ → CapOf r S d k X x y κ c₁ c₂ (S.nx x) α β γ := by
  obtain ⟨κ, c₁, c₂, H, hj, hb, hi, hr⟩ := h
  obtain ⟨o1, o2, o3⟩ := H.nx_third M
  exact ⟨κ, c₁, c₂, H, hj, hi, hr, H.cap_angles M hi hr, fun _ _ _ hA => ⟨M, H, hj, hi, hb, hr, o1, o2, o3, hA⟩⟩

section Q
variable (Q : CapOf r S d k X x y κ c₁ c₂ o α β γ)
include Q

theorem CapOf.d_mem : d ∈ (S.capReg X x o y α β γ).A :=
  Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Q.M.hd, Q.H.nd⟩)

theorem CapOf.o_mem : o ∈ (S.capReg X x o y α β γ).A :=
  Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

/-- **An answer for the new complex contains `x'` or `y'`**, because of the demand on the wall `o` of `E` -/
theorem CapOf.ends (h : (S.capReg X x o y α β γ).Got r d G₀) : S.dst x ∈ G₀ ∨ S.org y ∈ G₀ := by
  have h1 := h.wish Q.ok Q.o_mem (by
    show 0 < (if o = o then 1 else if o = x ∨ o = y then 0 else S.dm o)
    rw [ite_eq_left rfl]
    exact Nat.one_pos)
  obtain ⟨w1, w2⟩ := Q.corners
  rwa [w1, w2] at h1

/-- the two answers have a vertex in common, so they are small enough together -/
theorem CapOf.count [DecidableEq V] {a : V} (h0 : (S.capReg X x o y α β γ).Ans r d G₀)
    (h1 : 18 * G₁.card ≤ (S.res X).val6) (a0 : a ∈ G₀) (a1 : a ∈ G₁) : 18 * (G₀ ∪ G₁).card ≤ S.val6 + 6 := by
  have hv := Q.val6
  have h2 := h0.card
  have h3 := Finset.card_union_add_card_inter G₀ G₁
  have h4 : 0 < (G₀ ∩ G₁).card := Finset.card_pos.2 ⟨a, Finset.mem_inter.2 ⟨a0, a1⟩⟩
  omega

/-- **The replacement is right** if `x'` lies in both answers -/
theorem CapOf.sound_x [DecidableEq V] (h0 : (S.capReg X x o y α β γ).Ans r d G₀) (hx : S.dst x ∈ G₀)
    (h1 : ((S.res X).more (wishAt x 1) fun _ => 0).Ans r y G₁) (hp : S.org x ∉ G₁) : S.Ans r d (G₀ ∪ G₁) := by
  have M := Q.M
  obtain ⟨c1, w, U, hU, hUt, hf, hy⟩ := Q.H.of_ans M Q.hj Q.hi (q := x) (e := y)
    (by rw [Q.H.ex]; exact Finset.mem_insert_self _ _) Q.H.y_mem.1 h1
  obtain ⟨T₀, hT₀, hgood⟩ := h0.got
  obtain ⟨T, hT, hTs, hTX, rfl⟩ := Q.lift hT₀
  exact Got.ans M.ok M.exact (Q.glue hT hTs hTX hgood hU hUt hf Finset.subset_union_left Finset.subset_union_right
    (Or.inr (Or.inl (Finset.mem_union_left _ hx))) (Or.inr (Or.inr hy))) (Q.count h0 c1 hx (w.resolve_left hp))

/-- **The replacement is right** if `y'` lies in both answers -/
theorem CapOf.sound_y [DecidableEq V] (h0 : (S.capReg X x o y α β γ).Ans r d G₀) (hy : S.org y ∈ G₀)
    (h1 : ((S.res X).more (wishAt y 1) fun _ => 0).Ans r x G₁) (hp : S.org x ∉ G₁) : S.Ans r d (G₀ ∪ G₁) := by
  have M := Q.M
  obtain ⟨c1, w, U, hU, hUt, hf, hx⟩ := Q.H.of_ans M Q.hj Q.hi (q := y) (e := x)
    (by rw [Q.H.ex]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) Q.H.x_mem.1 h1
  rw [Q.H.at_p] at w
  rw [Finset.union_comm] at hUt
  obtain ⟨T₀, hT₀, hgood⟩ := h0.got
  obtain ⟨T, hT, hTs, hTX, rfl⟩ := Q.lift hT₀
  exact Got.ans M.ok M.exact (Q.glue hT hTs hTX hgood hU hUt hf Finset.subset_union_left Finset.subset_union_right
    (Or.inr (Or.inr hx)) (Or.inr (Or.inl (Finset.mem_union_left _ hy)))) (Q.count h0 c1 hy (w.resolve_right hp))

end Q

/-- **The result of Section 10**: answers for all smaller complexes give an answer for `S`, if no reduction applies to
`S` and the replacement can be made -/
theorem Swap.solve (h : S.Swap d X x y) (M : Min 0 r S d k) (ih : Smaller D V S.A.card) : ∃ G, S.Ans r d G := by
  classical
  obtain ⟨κ, c₁, c₂, H, hj, hi, -, ⟨α, β, γ, hA⟩, hQ⟩ := h.cap M
  have Q := hQ α β γ hA
  obtain ⟨G₀, h0⟩ := ih r _ Q.ok Q.card d Q.d_mem
  have hlt : X.card < S.A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨H.ts.1, H.ne_A M⟩)
  -- an answer for `X` that contains `p` is enough
  have hp : ∀ {q e : D} {G₁ : Finset V}, q ∈ S.exits X → e ∈ X →
      ((S.res X).more (wishAt q 1) fun _ => 0).Ans r e G₁ → S.org x ∈ G₁ → ∃ G, S.Ans r d G := by
    intro q e G₁ hq he h1 h2
    rcases Finset.eq_empty_or_nonempty (S.A \ (X ∪ S.capE x y)) with h3 | h3
    · exact ⟨_, H.sound_p (z := d) (G₂ := ∅) M hj hi hq he h1 h2 (Or.inl ⟨h3, rfl⟩)⟩
    · obtain ⟨z, a1, a2⟩ := exists_wanted d h3
      have hO := (H.rest_ok M (H.pcut M hj)).resolve_left h3.ne_empty
      have hc : (S.A \ (X ∪ S.capE x y)).card < S.A.card := Finset.card_lt_card
        (Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.2 ⟨x, H.ts.1 H.x_mem.1, fun h4 =>
          (Finset.mem_sdiff.1 h4).2 (Finset.mem_union_left _ H.x_mem.1)⟩)
      obtain ⟨G₂, h4⟩ := ih r _ hO hc z a1
      exact ⟨_, H.sound_p M hj hi hq he h1 h2 (Or.inr ⟨a1, fun h5 => by rw [a2 h5]; exact mem_tri_self, h4⟩)⟩
  have qx : x ∈ S.exits X := by rw [H.ex]; exact Finset.mem_insert_self _ _
  have qy : y ∈ S.exits X := by rw [H.ex]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rcases Q.ends h0.got with h2 | h2
  · obtain ⟨G₁, h1⟩ := ih r _ (H.ask_ok M qx) hlt y H.y_mem.1
    by_cases h3 : S.org x ∈ G₁
    · exact hp qx H.y_mem.1 h1 h3
    · exact ⟨_, Q.sound_x h0 h2 h1 h3⟩
  · obtain ⟨G₁, h1⟩ := ih r _ (H.ask_ok M qy) hlt x H.x_mem.1
    by_cases h3 : S.org x ∈ G₁
    · exact hp qy H.x_mem.1 h1 h3
    · exact ⟨_, Q.sound_y h0 h2 h1 h3⟩

end Reg
end Corners
