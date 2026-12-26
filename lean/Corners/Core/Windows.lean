module

public import Corners.Core.Posts
public import Corners.Core.Run
public import Corners.Core.RowMin
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Taking out a fan: what is taken out

`Cut` describes the two situations in which we count, the one of Proposition 5.3 (`t` is
empty) and the one of Proposition 5.6 (`t` is one triangle). `lobe x` is the component of `x` when
only the triangles at the places `I` and `t` are taken out. -/

@[expose] public section

noncomputable section

namespace Corners
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S : Reg D V} {r : Rule V} {d : D} {k ν : ℕ} {x y : D}
  {z : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t : Finset D} {i j l : ℕ}

/-! ## The fan of a vertex, if no reduction applies -/

theorem Row.nx_ne (M : Min ν r S d k) (R : S.Row z m ρ) (hi : i < m) : S.org (S.nx (ρ i)) ≠ z := by
  have := M.ends_ne (R.memA hi)
  rw [R.org_eq hi] at this
  exact this.symm

theorem Row.pv_ne (M : Min ν r S d k) (R : S.Row z m ρ) (hi : i < m) : S.org (S.pv (ρ i)) ≠ z := by
  have h1 := M.ends_ne (M.glued.pvA (R.memA hi))
  rwa [M.glued.dst_pv (R.memA hi), R.org_eq hi] at h1

/-- only one vertex of a triangle in the fan is `z` -/
theorem Row.eq_of_org (M : Min ν r S d k) (R : S.Row z m ρ) (hi : i < m) (hx : x ∈ S.tri (ρ i))
    (e : S.org x = z) : x = ρ i := by
  rcases mem_tri.1 hx with e1 | e1 | e1
  · exact e1
  · exact (R.nx_ne M hi (e1 ▸ e)).elim
  · exact (R.pv_ne M hi (e1 ▸ e)).elim

theorem Row.run (M : Min ν r S d k) (R : S.Row z m ρ) : S.Strip m ρ where
  mem := fun _ hi => R.memA hi
  dis := fun i hi j hj h => R.index_inj hi hj (R.eq_of_org M hi h (R.org_eq hj)).symm
  pos := R.pos
  first := R.first
  last := R.last
  step := R.step

theorem Row.mem_band (M : Min ν r S d k) (R : S.Row z m ρ) :
    x ∈ S.band m ρ ↔ x ∈ S.A ∧ ∃ y ∈ S.tri x, S.org y = z := by
  have h := M.glued
  constructor
  · intro hx
    obtain ⟨i, hi, hxi⟩ := Reg.mem_band.1 hx
    exact ⟨h.tri_sub (R.memA hi) hxi, ρ i, h.mem_tri_symm (R.memA hi) hxi, R.org_eq hi⟩
  · rintro ⟨hx, y, hy, e⟩
    obtain ⟨i, hi, e1⟩ := (R.mem y).1 ⟨h.tri_sub hx hy, e⟩
    exact Reg.mem_band.2 ⟨i, hi, e1 ▸ h.mem_tri_symm hx hy⟩

/-- the side opposite `z` is not glued to a triangle of the fan: Lemma 4.5(c) -/
theorem Row.opp_band (M : Min ν r S d k) (R : S.Row z m ρ) (hi : i < m)
    (hl : S.Link (S.nx (ρ i))) : S.lk (S.nx (ρ i)) ∉ S.band m ρ := by
  have h := M.glued
  intro hc
  obtain ⟨j, hj, hj1⟩ := Reg.mem_band.1 hc
  rcases mem_tri.1 hj1 with e | e | e
  · refine R.pv_ne M hi ?_
    have e1 : S.dst (S.nx (ρ i)) = S.org (S.pv (ρ i)) := rfl
    rw [← e1, ← h.org_lk hl, e, R.org_eq hj]
  · obtain ⟨ln, o, hP⟩ := M.ok
    exact R.opp (M.neat hP) hi hj hl e
  · refine R.nx_ne M hi ?_
    rw [← h.dst_lk hl, e, h.dst_pv (R.memA hj), R.org_eq hj]

/-- a link between a triangle of the strip and a triangle outside is the side opposite the common
vertex -/
theorem Strip.eq_nx (h : S.Glued) (R : S.Strip m ρ) (hi : i < m) (hx : x ∈ S.tri (ρ i))
    (hl : S.Link x) (ho : S.lk x ∉ S.band m ρ) : x = S.nx (ρ i) := by
  rcases mem_tri.1 hx with e | e | e
  · refine (ho ?_).elim
    have h1 := (R.link_iff h hi).1 (e ▸ hl)
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [e, R.lk_succ h hi]
    exact Reg.mem_band.2 ⟨j, by omega, pv_mem_tri⟩
  · exact e
  · refine (ho ?_).elim
    have h1 := (R.link_pv hi).1 (e ▸ hl)
    rw [e, R.lk_pv h1]
    exact Reg.mem_band.2 ⟨i + 1, h1, mem_tri_self⟩

/-! ## What is taken out -/

/-- the loaded walls opposite `z` -/
def wsh (S : Reg D V) (m : ℕ) (ρ : ℕ → D) : Finset D :=
  ((range m).filter fun i => S.Wall (S.nx (ρ i)) ∧ 0 < S.dm (S.nx (ρ i))).image fun i => S.nx (ρ i)

theorem mem_wsh : x ∈ S.wsh m ρ ↔ ∃ i < m, x = S.nx (ρ i) ∧ S.Wall x ∧ 0 < S.dm x := by
  simp only [wsh, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨i, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨i, h1, rfl, h2, h3⟩
  · rintro ⟨i, h1, rfl, h2, h3⟩
    exact ⟨i, ⟨h1, h2, h3⟩, rfl⟩

/-- The fan of `z` with `m` triangles, and a set `t` of further triangles, which is empty or a
single triangle in our two cases. `I` is the set of the places without a piece behind them: the side
opposite `z` is a wall without demand or leads to `t`. At all other places it is a loaded wall or a
link that does not lead to `t`. At most one link leads to `t` from outside the fan and `t`. -/
structure Cut (S : Reg D V) (z : V) (m : ℕ) (ρ : ℕ → D) (I : Finset ℕ) (t : Finset D) : Prop where
  row : S.Row z m ρ
  sub : ∀ i ∈ I, i < m
  ts : S.TSet t
  dis : ∀ x ∈ t, x ∉ S.band m ρ
  out : ∀ i < m, i ∉ I →
    S.nx (ρ i) ∈ S.wsh m ρ ∨ (S.Link (S.nx (ρ i)) ∧ S.lk (S.nx (ρ i)) ∉ t)
  inn : ∀ i ∈ I, S.nx (ρ i) ∉ S.wsh m ρ ∧ (S.Link (S.nx (ρ i)) → S.lk (S.nx (ρ i)) ∈ t)
  one : ∀ x y, S.Link x → S.Link y → S.lk x ∈ t → S.lk y ∈ t → x ∉ S.band m ρ ∪ t →
    y ∉ S.band m ρ ∪ t → x = y

/-- the triangles outside the fan and outside `t` -/
def rest (S : Reg D V) (m : ℕ) (ρ : ℕ → D) (t : Finset D) : Finset D := S.A \ (S.band m ρ ∪ t)
/-- what is left if only the triangles at the places `I` and `t` are taken out -/
def wind (S : Reg D V) (ρ : ℕ → D) (I : Finset ℕ) (t : Finset D) : Finset D :=
  S.A \ (I.biUnion (fun i => S.tri (ρ i)) ∪ t)
/-- the component of `wind` that contains the side `x` -/
def lobe (S : Reg D V) (ρ : ℕ → D) (I : Finset ℕ) (t : Finset D) (x : D) : Finset D :=
  (S.res (S.wind ρ I t)).cmp x
theorem mem_rest : x ∈ S.rest m ρ t ↔ x ∈ S.A ∧ x ∉ S.band m ρ ∧ x ∉ t := by
  simp only [rest, mem_sdiff, mem_union, not_or]

theorem mem_wind : x ∈ S.wind ρ I t ↔ x ∈ S.A ∧ (∀ i ∈ I, x ∉ S.tri (ρ i)) ∧ x ∉ t := by
  simp only [wind, mem_sdiff, mem_union, not_or, mem_biUnion, not_exists, not_and]

namespace Cut
variable (M : Min ν r S d k) (C : S.Cut z m ρ I t)
include M C

theorem place_wind (hi : i < m) (hiI : i ∉ I) (hx : x ∈ S.tri (ρ i)) : x ∈ S.wind ρ I t := by
  have h := M.glued
  refine mem_wind.2 ⟨h.tri_sub (C.row.memA hi) hx, fun j hj h1 => hiI ?_, fun h1 =>
    C.dis x h1 (Reg.mem_band.2 ⟨i, hi, hx⟩)⟩
  rwa [(C.row.run M).uniq h hi (C.sub j hj) hx h1]

omit C in
theorem wind_cases (hx : x ∈ S.wind ρ I t) :
    x ∈ S.rest m ρ t ∨ ∃ i < m, i ∉ I ∧ x ∈ S.tri (ρ i) := by
  obtain ⟨h1, h2, h3⟩ := mem_wind.1 hx
  by_cases c : x ∈ S.band m ρ
  · obtain ⟨i, hi, hxi⟩ := Reg.mem_band.1 c
    exact Or.inr ⟨i, hi, fun hc => h2 i hc hxi, hxi⟩
  · exact Or.inl (mem_rest.2 ⟨h1, c, h3⟩)

theorem tset_wind : S.TSet (S.wind ρ I t) := by
  have h := M.glued
  refine TSet.compl h (TSet.union ⟨fun x hx => ?_, fun x hx => ?_⟩ C.ts)
  · obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 hx
    exact h.tri_sub (C.row.memA (C.sub i hi)) hxi
  · obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 hx
    exact mem_biUnion.2 ⟨i, hi, (h.tset_tri (C.row.memA (C.sub i hi))).2 x hxi⟩

end Cut
end Reg
end Corners
