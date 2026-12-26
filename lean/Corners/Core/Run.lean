module

public import Corners.Core.Reg

/-! # A stretch of triangles around a vertex

A *strip* consists of triangles `ρ 0, .., ρ (m-1)`, each glued to the next one along a side that
ends at the vertex where all the sides `ρ i` start, with a wall at each end. The fan of a vertex of
`S` is a strip, and so is an interval of a fan inside the component to which it belongs. -/

@[expose] public section

noncomputable section

namespace Corners
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S : Reg D V} {m : ℕ} {ρ : ℕ → D} {x y : D}

structure Strip (S : Reg D V) (m : ℕ) (ρ : ℕ → D) : Prop where
  mem : ∀ i < m, ρ i ∈ S.A
  dis : ∀ i < m, ∀ j < m, ρ j ∈ S.tri (ρ i) → i = j
  pos : 0 < m
  first : S.Wall (ρ 0)
  last : S.Wall (S.pv (ρ (m - 1)))
  step : ∀ i, i + 1 < m → S.Link (S.pv (ρ i)) ∧ ρ (i + 1) = S.rot (ρ i)

/-- all sides of the triangles of the strip -/
def band (S : Reg D V) (m : ℕ) (ρ : ℕ → D) : Finset D := (range m).biUnion fun i => S.tri (ρ i)

theorem mem_band : x ∈ S.band m ρ ↔ ∃ i < m, x ∈ S.tri (ρ i) := by
  simp only [band, mem_biUnion, mem_range]

namespace Strip

theorem tset (h : S.Glued) (R : S.Strip m ρ) : S.TSet (S.band m ρ) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨i, hi, hxi⟩ := mem_band.1 hx
  · exact h.tri_sub (R.mem i hi) hxi
  · exact mem_band.2 ⟨i, hi, (h.tset_tri (R.mem i hi)).2 x hxi⟩

theorem uniq (h : S.Glued) (R : S.Strip m ρ) {i j : ℕ} (hi : i < m) (hj : j < m)
    (h1 : x ∈ S.tri (ρ i)) (h2 : x ∈ S.tri (ρ j)) : i = j := by
  refine R.dis i hi j hj ?_
  rw [← h.tri_eq (R.mem i hi) h1]
  exact h.mem_tri_symm (R.mem j hj) h2

theorem sum {M : Type*} [AddCommMonoid M] (h : S.Glued) (R : S.Strip m ρ) (f : D → M) :
    ∑ x ∈ S.band m ρ, f x = ∑ i ∈ range m, (f (ρ i) + f (S.nx (ρ i)) + f (S.pv (ρ i))) := by
  rw [band, sum_biUnion]
  · refine sum_congr rfl fun i hi => ?_
    have h1 := R.mem i (mem_range.1 hi)
    have a1 : ρ i ∉ ({S.nx (ρ i), S.pv (ρ i)} : Finset D) := by
      rw [mem_insert, mem_singleton]
      rintro (e | e)
      · exact h.nx1 _ h1 e.symm
      · exact h.pv_ne h1 e.symm
    have a2 : S.nx (ρ i) ∉ ({S.pv (ρ i)} : Finset D) := by
      rw [mem_singleton]
      exact h.nx_ne_pv h1
    rw [tri, sum_insert a1, sum_insert a2, sum_singleton, add_assoc]
  · intro i hi j hj hij
    refine disjoint_left.2 fun x h1 h2 => hij ?_
    exact R.uniq h (mem_range.1 (mem_coe.1 hi)) (mem_range.1 (mem_coe.1 hj)) h1 h2

/-- the last side of a triangle in the strip is glued to the first side of the next one -/
theorem lk_pv (R : S.Strip m ρ) {i : ℕ} (hi : i + 1 < m) : S.lk (S.pv (ρ i)) = ρ (i + 1) :=
  (R.step i hi).2.symm

theorem lk_succ (h : S.Glued) (R : S.Strip m ρ) {i : ℕ} (hi : i + 1 < m) :
    S.lk (ρ (i + 1)) = S.pv (ρ i) := by
  rw [← R.lk_pv hi]
  exact h.lk2 _ (R.step i hi).1.1

theorem link_succ (h : S.Glued) (R : S.Strip m ρ) {i : ℕ} (hi : i + 1 < m) : S.Link (ρ (i + 1)) := by
  rw [← R.lk_pv hi]
  exact (R.step i hi).1.symm h

theorem link_pv (R : S.Strip m ρ) {i : ℕ} (hi : i < m) : S.Link (S.pv (ρ i)) ↔ i + 1 < m := by
  refine ⟨fun hl => ?_, fun h1 => (R.step i h1).1⟩
  by_contra hc
  have e : i = m - 1 := by omega
  exact R.last.2 (e ▸ hl)

theorem link_iff (h : S.Glued) (R : S.Strip m ρ) {i : ℕ} (hi : i < m) : S.Link (ρ i) ↔ 0 < i := by
  constructor
  · intro hl
    by_contra hc
    have e : i = 0 := by omega
    exact R.first.2 (e ▸ hl)
  · intro h1
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact R.link_succ h hi

end Strip

end Reg
end Corners
