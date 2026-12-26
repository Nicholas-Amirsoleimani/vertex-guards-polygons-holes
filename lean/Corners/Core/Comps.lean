module

public import Corners.Core.Red
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The components of a part

`S.comps Y` for a set `Y` of whole triangles: the components are disjoint, connected, and cover `Y`; no link leads
from one to another. The weights and the numbers of copies add up (`sum_val6`, `sum_cops`). -/

@[expose] public section

noncomputable section

namespace Corners
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S : Reg D V} {x y : D} {B C C' Y : Finset D} {A : Finset V}

theorem Glued.org_lk (h : S.Glued) (hx : S.Link x) : S.org (S.lk x) = S.dst x := h.ends x hx

/-- `val6` as a sum over the sides -/
theorem val6_res_sum (S : Reg D V) (C : Finset D) : (S.res C).val6 =
    ∑ x ∈ C, (1 + 3 * (if (S.res C).Link x then 0 else 1) + 6 * S.dm x + 12 * S.am x) := by
  have e : (S.res C).W.card = ∑ x ∈ C, (if (S.res C).Link x then 0 else 1) := by
    rw [W, card_filter]
    exact sum_congr rfl fun x _ => by split_ifs <;> rfl
  have e2 : (S.res C).val6 = C.card + 3 * (S.res C).W.card + 6 * (∑ x ∈ C, S.dm x) +
      12 * (∑ x ∈ C, S.am x) := rfl
  rw [e2, e, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    card_eq_sum_ones]

theorem mem_comps : C ∈ S.comps Y ↔ ∃ x ∈ Y, (S.res Y).cmp x = C := by
  unfold comps
  exact mem_image

section
variable (h : S.Glued) (tY : S.TSet Y)
include h tY

theorem comp_closed (hC : C ∈ S.comps Y) : (S.res Y).Closed C := by
  obtain ⟨x, _, rfl⟩ := mem_comps.1 hC
  exact (h.res tY).cmp_closed

theorem comp_tset (hC : C ∈ S.comps Y) : S.TSet C := TSet.of_res tY.1 (comp_closed h tY hC).1

theorem comp_sub (hC : C ∈ S.comps Y) : C ⊆ Y := (comp_closed h tY hC).1.1

theorem comp_conn (hC : C ∈ S.comps Y) : (S.res C).Conn := by
  obtain ⟨x, hx, rfl⟩ := mem_comps.1 hC
  exact (h.res tY).cmp_conn (x := x) hx

/-- every dart of `Y` lies in a component -/
theorem comp_cover (hx : x ∈ Y) : ∃ C ∈ S.comps Y, x ∈ C :=
  ⟨_, mem_comps.2 ⟨x, hx, rfl⟩, mem_cmp_self (S := S.res Y) hx⟩

/-- a component is the component of each of its darts -/
theorem comp_eq (hC : C ∈ S.comps Y) (hx : x ∈ C) : (S.res Y).cmp x = C := by
  obtain ⟨y, hy, rfl⟩ := mem_comps.1 hC
  exact (h.res tY).cmp_eq (x := y) hy hx

theorem comp_same (hC : C ∈ S.comps Y) (hC' : C' ∈ S.comps Y) (hx : x ∈ C) (hx' : x ∈ C') : C = C' :=
  (comp_eq h tY hC hx).symm.trans (comp_eq h tY hC' hx')

theorem comp_disj (hC : C ∈ S.comps Y) (hC' : C' ∈ S.comps Y) (hne : C ≠ C') : Disjoint C C' :=
  disjoint_left.2 fun _ hx hx' => hne (comp_same h tY hC hC' hx hx')

/-- the links that leave a component leave `Y` -/
theorem exits_comp (hC : C ∈ S.comps Y) : x ∈ S.exits C ↔ x ∈ C ∧ x ∈ S.exits Y := by
  have hs := comp_sub h tY hC
  rw [mem_exits, mem_exits]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, hs h1, h2, fun h4 => h3 ((comp_closed h tY hC).2 x h1 ⟨hs h1, h4, h2.2.2⟩)⟩
  · rintro ⟨h1, _, h2, h3⟩
    exact ⟨h1, h2, fun h4 => h3 (hs h4)⟩

theorem link_comp (hC : C ∈ S.comps Y) (hx : x ∈ C) : (S.res C).Link x ↔ (S.res Y).Link x := by
  have hs := comp_sub h tY hC
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hs h1, hs h2, h3⟩
  · intro hl
    exact ⟨hx, (comp_closed h tY hC).2 x hx hl, hl.2.2⟩

theorem wall_comp (hC : C ∈ S.comps Y) (hx : x ∈ C) : (S.res C).Wall x ↔ (S.res Y).Wall x := by
  unfold Wall
  rw [link_comp h tY hC hx]
  exact and_congr_left fun _ => ⟨fun _ => comp_sub h tY hC hx, fun _ => hx⟩

theorem comps_eq_self (hc : (S.res Y).Conn) : S.comps Y = {Y} := by
  ext C
  rw [mem_singleton]
  constructor
  · intro hC
    exact hc.2 C (comp_closed h tY hC) (comp_conn h tY hC).1
  · rintro rfl
    obtain ⟨x, hx⟩ := hc.1
    obtain ⟨C', hC', _⟩ := comp_cover h tY hx
    have e : C' = C := hc.2 C' (comp_closed h tY hC') (comp_conn h tY hC').1
    rwa [e] at hC'

/-- a sum over `Y` is a sum over the components -/
theorem sum_comps (f : D → ℕ) : ∑ C ∈ S.comps Y, ∑ x ∈ C, f x = ∑ x ∈ Y, f x := by
  rw [← sum_fiberwise_of_maps_to (s := Y) (t := S.comps Y) (g := fun x => (S.res Y).cmp x)
    fun x hx => mem_comps.2 ⟨x, hx, rfl⟩]
  refine sum_congr rfl fun C hC => sum_congr ?_ fun _ _ => rfl
  ext x
  rw [mem_filter]
  exact ⟨fun hx => ⟨comp_sub h tY hC hx, comp_eq h tY hC hx⟩,
    fun ⟨h1, h2⟩ => h2 ▸ mem_cmp_self (S := S.res Y) h1⟩

theorem sum_val6 : ∑ C ∈ S.comps Y, (S.res C).val6 = (S.res Y).val6 := by
  rw [val6_res_sum S Y, ← sum_comps h tY]
  refine sum_congr rfl fun C hC => ?_
  rw [val6_res_sum]
  refine sum_congr rfl fun x hx => ?_
  simp only [link_comp h tY hC hx]

theorem sum_cops : ∑ C ∈ S.comps Y, S.cops C A = S.cops Y A := by
  classical
  unfold cops
  rw [← sum_comps h tY]
  refine sum_congr rfl fun C hC => sum_congr rfl fun x hx => ?_
  unfold dem
  simp only [wall_comp h tY hC hx]

end

/-! ## Copies -/

theorem dem_pos : 0 < S.dem C A x ↔ (S.res C).Wall x ∧ S.org x ∈ A := by
  unfold dem
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => Nat.one_pos⟩
  · exact ⟨fun h1 => absurd h1 (Nat.lt_irrefl 0), fun h1 => absurd h1 h⟩

theorem dem_le : S.dem C A x ≤ 1 := by
  unfold dem
  split_ifs <;> omega

theorem dem_eq_one (hw : (S.res C).Wall x) (ha : S.org x ∈ A) : S.dem C A x = 1 :=
  Nat.le_antisymm dem_le (dem_pos.2 ⟨hw, ha⟩)

/-- a vertex of `A` that lies in the connected part `C` has a copy there -/
theorem cops_pos (hO : S.OK) (tC : S.TSet C) (hc : (S.res C).Conn) (hx : x ∈ C) (ha : S.org x ∈ A) :
    0 < S.cops C A := by
  obtain ⟨l, p, hP⟩ := hO.part tC hc
  obtain ⟨w, h1, h2⟩ := hP.name_has_wall (x := x) hx
  have h3 : S.org w ∈ A := by
    rw [show S.org w = S.org x from h2]
    exact ha
  unfold cops
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨w, h1.1, dem_pos.2 ⟨h1, h3⟩⟩

theorem cops_empty (C : Finset D) : S.cops C ∅ = 0 :=
  sum_eq_zero fun x _ => by
    have h := (dem_pos (S := S) (C := C) (A := (∅ : Finset V)) (x := x)).not.2 fun h => notMem_empty _ h.2
    omega

/-- the copies of two different vertices are counted separately -/
theorem cops_pair {a b : V} [DecidableEq V] (hab : a ≠ b) (C : Finset D) :
    S.cops C {a, b} = S.cops C {a} + S.cops C {b} := by
  unfold cops
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold dem
  simp only [mem_insert, mem_singleton]
  by_cases hw : (S.res C).Wall x
  · by_cases e1 : S.org x = a
    · simp [hw, e1, hab]
    · by_cases e2 : S.org x = b
      · simp [hw, e2, hab.symm]
      · simp [e1, e2]
  · simp [hw]

end Reg
end Corners
