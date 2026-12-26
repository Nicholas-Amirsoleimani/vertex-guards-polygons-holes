module

public import Corners.Core.Fan

/-! # The weights of the components modulo 3

The end of the proof of Corollary 5.4, equation (5.2), for every cut in the
sense of `Cut`. `Windows.inner`: a component that contains one inner interval has a weight that is 1
modulo 3 (`val6` is 0 modulo 18). `Windows.outer`: the component that contains the first and the
last interval has a weight that is 2 modulo 3 (`val6` is 6 modulo 18). -/

@[expose] public section

noncomputable section

namespace Corners
namespace Reg
open Finset

variable {D V : Type} [DecidableEq D] {S : Reg D V} {r : Rule V} {d : D} {k ν : ℕ} {x y : D}
  {z : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t : Finset D} {i j l : ℕ}

theorem Row.pv_not_wsh (M : Min ν r S d k) (R : S.Row z m ρ) (hl : l < m) :
    S.pv (ρ l) ∉ S.wsh m ρ := by
  intro hc
  obtain ⟨i, hi, e, _⟩ := mem_wsh.1 hc
  refine R.pv_ne M hi ?_
  have h1 : S.dst (S.pv (ρ l)) = S.org (S.pv (ρ i)) := by rw [e]; rfl
  rw [← h1, M.glued.dst_pv (R.memA hl), R.org_eq hl]

theorem Row.rho_not_wsh (M : Min ν r S d k) (R : S.Row z m ρ) (hl : l < m) :
    ρ l ∉ S.wsh m ρ := by
  intro hc
  obtain ⟨i, hi, e, _⟩ := mem_wsh.1 hc
  exact R.nx_ne M hi (e ▸ R.org_eq hl)

namespace Windows
variable (M : Min ν r S d k) (C : S.Cut z m ρ I t) (W : S.Windows m ρ I t)
include M C W

/-- a component consists of triangles outside the fan and of the triangles of the fan between its two posts -/
theorem mem_lobe (hn : Nxt I i j) (hx : x ∈ S.lobe ρ I t (ρ (i + 1))) :
    x ∈ S.rest m ρ t ∨ ∃ l < m, l ∉ I ∧ InW i j l ∧ x ∈ S.tri (ρ l) := by
  refine (Cut.wind_cases M (Cut.lobe_sub hx)).imp_right ?_
  rintro ⟨l, hl, hlI, h1⟩
  refine ⟨l, hl, hlI, (W.place i j l hn hl hlI).1 ?_, h1⟩
  exact (C.tset_lobe M).tri_sub hx (M.glued.mem_tri_symm (C.row.memA hl) h1)

/-- a triangle at a place in `I` lies in no component -/
theorem post_not (hi : i ∈ I) (hx : x ∈ S.tri (ρ i)) : x ∉ S.lobe ρ I t y := fun h1 =>
  (mem_wind.1 (Cut.lobe_sub h1)).2.1 i hi hx

theorem lk_first (hi : i ∈ I) : S.lk (ρ (i + 1)) ∉ S.lobe ρ I t y := by
  rw [(C.row.run M).lk_succ M.glued (W.nb i hi).2.1]
  exact W.post_not M C hi pv_mem_tri

theorem lk_last (hj : j ∈ I) : S.lk (S.pv (ρ (j - 1))) ∉ S.lobe ρ I t y := by
  have h1 := W.nb j hj
  have h2 := C.sub j hj
  rw [(C.row.run M).lk_pv (by omega), show j - 1 + 1 = j by omega]
  exact W.post_not M C hj mem_tri_self

/-- the copies of `z` in a component: the first places of its intervals -/
theorem cops_lobe (hn : Nxt I i j) : S.cops (S.lobe ρ I t (ρ (i + 1))) {S.org (ρ 0)} =
    ((range m).filter fun l => (l ∉ I ∧ (l = 0 ∨ l - 1 ∈ I)) ∧ InW i j l).card := by
  have h := M.glued
  rw [C.row.org_eq C.row.pos, C.fan.cops_eq M Cut.lobe_sub fun x hx => ?_]
  · congr 1
    refine filter_congr fun l hl => and_congr_right fun h1 => ?_
    exact W.place i j l hn (mem_range.1 hl) h1.1
  · refine wall_comp h (C.tset_wind M) (mem_comps.2 ⟨ρ (i + 1), ?_, rfl⟩) hx
    exact C.rho_wind M (W.nb i hn.1).2.1 (W.nb i hn.1).2.2.1

theorem cops_inner (hn : Nxt I i j) (hij : i < j) : S.cops (S.lobe ρ I t (ρ (i + 1))) {S.org (ρ 0)} = 1 := by
  rw [W.cops_lobe M C hn, card_eq_one]
  obtain ⟨a1, a2, a3, -⟩ := W.nb i hn.1
  refine ⟨i + 1, ?_⟩
  ext l
  rw [mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨-, ⟨h1, h2⟩, h3⟩
    have h4 : i < l ∧ l < j := by rcases h3 with h3 | h3 <;> omega
    have h5 := h2.resolve_left (by omega)
    rcases hn.2.2 with h6 | h6
    · have := h6.2 _ h5
      omega
    · have := h6.1 j hn.2.1
      omega
  · rintro rfl
    refine ⟨a2, ⟨a3, Or.inr ?_⟩, Or.inl ⟨hij, by omega, ?_⟩⟩
    · rw [Nat.add_sub_cancel]
      exact hn.1
    · exact lt_of_le_of_ne hij fun e => a3 (e ▸ hn.2.1)

theorem cops_outer (hn : Nxt I i j) (hji : j ≤ i) : S.cops (S.lobe ρ I t (ρ (i + 1))) {S.org (ρ 0)} = 2 := by
  rw [W.cops_lobe M C hn, ← card_pair (show 0 ≠ i + 1 by omega)]
  obtain ⟨a1, a2, a3, -⟩ := W.nb i hn.1
  obtain ⟨b1, -⟩ := W.nb j hn.2.1
  obtain ⟨c1, c2⟩ : (∀ l ∈ I, l ≤ i) ∧ ∀ l ∈ I, j ≤ l := hn.2.2.resolve_left fun h => absurd h.1 (by omega)
  congr 1
  ext l
  rw [mem_filter, mem_range, mem_insert, mem_singleton]
  constructor
  · rintro ⟨-, ⟨h1, h2⟩, h3⟩
    rcases h2 with h2 | h2
    · exact Or.inl h2
    · have := c1 _ h2
      have := c2 _ h2
      rcases h3 with h3 | h3 <;> omega
  · rintro (rfl | rfl)
    · exact ⟨by omega, ⟨fun h1 => absurd (W.nb 0 h1).1 (lt_irrefl 0), Or.inl rfl⟩, Or.inr ⟨hji, Or.inl b1⟩⟩
    · exact ⟨a2, ⟨a3, Or.inr (by rw [Nat.add_sub_cancel]; exact hn.1)⟩, Or.inr ⟨hji, Or.inr (by omega)⟩⟩

theorem inner (hn : Nxt I i j) (hij : i < j) :
    (S.res (S.lobe ρ I t (ρ (i + 1)))).val6 % 18 = 0 := by
  have h1 := W.full i hn.1
  rw [W.cops_inner M C hn hij] at h1
  omega

theorem outer (hn : Nxt I i j) (hji : j ≤ i) :
    (S.res (S.lobe ρ I t (ρ (i + 1)))).val6 % 18 = 6 := by
  have h1 := W.full i hn.1
  rw [W.cops_outer M C hn hji] at h1
  omega

end Windows
end Reg
end Corners
