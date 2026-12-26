module

public import Corners.Core.CapGlue
public import Corners.Core.Sound

/-! # Answers for the fragment

`X` is an inner fragment that is not a Z. So its weight is 1 modulo 3: `val6` is a multiple of 18
(`Side.six`). The program asks for an answer for `X` with one more demand on the side `q` of one of its two links and
with a root `e` in `X`. By `Side.of_ans` such an answer needs no more guards than an answer without the demand;
it contains an end of `q`, and the flips for it change neither the triangle of `q` nor the one of `e`. -/

@[expose] public section

noncomputable section

namespace Corners
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d e x y q : D}
  {k : ℕ} {X : Finset D} {κ : Gate D} {G : Finset V}

section Alone
variable (H : S.Side d X x y κ) (M : Min 0 r S d k)
include H M

theorem Side.ne_A : X ≠ S.A := fun e => H.nd (e ▸ M.hd)

/-- the complex `X` with one more demand on the side `q` -/
theorem Side.ask_ok (hq : q ∈ S.exits X) : ((S.res X).more (wishAt q 1) fun _ => 0).OK := by
  obtain ⟨-, -, q3⟩ := mem_exits.1 hq
  refine part_ok M.ok H.ts (H.connX M) (fun p _ h => ?_) fun _ _ h => absurd h (Nat.lt_irrefl 0)
  rw [wishAt_eq h]
  exact fun hl => q3 hl.2.1

variable (hj : κ.jins = 0) (hi : S.Inn X (S.org x))
include hj hi

omit M in
/-- the weight of `X` is 1 modulo 3 -/
theorem Side.six : ∃ m, (S.res X).val6 = 18 * m := by
  have hv := H.vi hi
  rw [hj] at hv
  exact ⟨(S.res X).val6 / 18, by omega⟩

/-- **What an answer for `X` gives**, with one more demand on the side `q` and with the root `e` -/
theorem Side.of_ans (hq : q ∈ S.exits X) (he : e ∈ X)
    (hG : ((S.res X).more (wishAt q 1) fun _ => 0).Ans r e G) :
    18 * G.card ≤ (S.res X).val6 ∧ (S.org q ∈ G ∨ S.dst q ∈ G) ∧
      ∃ U, S.Inside r d X U ∧ Same (S.tri q ∪ S.tri e) S U ∧ (∀ z ∈ X, (U.res X).Fed G z) ∧ U.Hit G e := by
  obtain ⟨q1, -, -⟩ := mem_exits.1 hq
  have hP := H.ask_ok M hq
  have c1 := hG.card
  rw [val6_wish (S := S.res X) q1] at c1
  obtain ⟨m, hm⟩ := H.six hj hi
  have hw := hG.got.wish hP q1 (by
    show 0 < S.dm q + wishAt q 1 q
    rw [wishAt_self]
    omega)
  refine ⟨by omega, hw, ?_⟩
  obtain ⟨T', h1, h2⟩ := hG.got
  obtain ⟨U, k1, rfl, k3, k4⟩ := Reach.lift M.ok H.ts (fun h => absurd h H.nd) h1
  refine ⟨U, ⟨⟨_, _, _, h1⟩, k1, k3, k4⟩, Same.union ?_ ?_, fun z hz => Fed.less (h2.2 z hz), h2.1⟩
  · refine Same.of_part k1 (h1.frozen hP (y := q) q1 (Or.inr (Or.inl ?_))).1
    refine ⟨q, Reg.mem_tri_self, ?_⟩
    show 0 < S.dm q + wishAt q 1 q
    rw [wishAt_self]
    omega
  · exact Same.of_part k1 (h1.frozen hP (y := e) he (Or.inl Reg.mem_tri_self)).1

end Alone

end Reg
end Corners
