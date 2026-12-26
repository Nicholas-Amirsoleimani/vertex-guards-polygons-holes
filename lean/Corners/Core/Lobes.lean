module

public import Corners.Core.Windows

/-! # Taking out a fan: components and links

`Windows` says how the components lie behind the fan when the triangles at the places `I` and `t` are
taken out. This is the result of the count in the proofs of Propositions 5.3 and 5.6. The count itself
is in `Count.lean` and `Fan.lean`, and `Min.windows` is proved there. This file has the definition, the
links from a component to the fan (`gate`), and what follows about the places. -/

@[expose] public section

noncomputable section

namespace Corners
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S : Reg D V} {r : Rule V} {d : D} {k ν : ℕ} {x y : D}
  {z : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t : Finset D} {i j l : ℕ}

/-- For a post `a` and a neighboring place `b`: the side of the triangle at `b` that is glued to the
triangle at `a`. -/
def gate (S : Reg D V) (ρ : ℕ → D) (a b : ℕ) : D := if b = a + 1 then ρ b else S.pv (ρ b)

namespace Cut
variable (M : Min ν r S d k) (C : S.Cut z m ρ I t)
include M C

theorem closed_lobe : (S.res (S.wind ρ I t)).Closed (S.lobe ρ I t x) :=
  (M.glued.res (C.tset_wind M)).cmp_closed

theorem tset_lobe : S.TSet (S.lobe ρ I t x) :=
  TSet.of_res (C.tset_wind M).1 (C.closed_lobe M).1

omit C M in
theorem lobe_sub : S.lobe ρ I t x ⊆ S.wind ρ I t := cmp_sub

omit C M in
theorem lobe_self (hx : x ∈ S.wind ρ I t) : x ∈ S.lobe ρ I t x := mem_cmp_self hx

theorem lobe_eq (hx : x ∈ S.wind ρ I t) (hy : y ∈ S.lobe ρ I t x) :
    S.lobe ρ I t y = S.lobe ρ I t x := (M.glued.res (C.tset_wind M)).cmp_eq hx hy

theorem lobe_link (hy : y ∈ S.lobe ρ I t x) (hl : S.Link y) (hw : S.lk y ∈ S.wind ρ I t) :
    S.lk y ∈ S.lobe ρ I t x :=
  (C.closed_lobe M).2 y hy ((link_res (C.tset_wind M).1).2 ⟨lobe_sub hy, hl, hw⟩)

theorem rho_wind (hi : i < m) (hiI : i ∉ I) : ρ i ∈ S.wind ρ I t :=
  C.place_wind M hi hiI mem_tri_self

theorem mem_lobe_iff (hx : x ∈ S.wind ρ I t) (hy : y ∈ S.wind ρ I t) :
    y ∈ S.lobe ρ I t x ↔ S.lobe ρ I t y = S.lobe ρ I t x :=
  ⟨C.lobe_eq M hx, fun e => e ▸ lobe_self hy⟩

/-- two neighbors in the fan that are not taken out are in one component -/
theorem lobe_succ (hi : i + 1 < m) (h1 : i ∉ I) (h2 : i + 1 ∉ I) :
    S.lobe ρ I t (ρ i) = S.lobe ρ I t (ρ (i + 1)) := by
  have h3 := C.rho_wind M (by omega : i < m) h1
  have h4 := C.rho_wind M hi h2
  refine ((C.mem_lobe_iff M h3 h4).1 ?_).symm
  have R := C.row.run M
  rw [← R.lk_pv hi] at h4 ⊢
  exact C.lobe_link M ((C.tset_lobe M).pv_mem (lobe_self h3)) (R.step i hi).1 h4

/-- **The links that leave a component** lead to `t` or end at `z` and lead to a triangle at a place
in `I`. -/
theorem lobe_exit (hx : x ∈ S.wind ρ I t) (hy : y ∈ S.exits (S.lobe ρ I t x)) :
    S.lk y ∈ t ∨ ∃ a b, (a, b) ∈ brd m I ∧ y = S.gate ρ a b ∧ ρ b ∈ S.lobe ρ I t x := by
  have h := M.glued
  have R := C.row.run M
  obtain ⟨h1, h2, h3⟩ := mem_exits.1 hy
  have hyN := lobe_sub h1
  by_cases c : S.lk y ∈ t
  · exact Or.inl c
  refine Or.inr ?_
  have h4 : ∃ a ∈ I, S.lk y ∈ S.tri (ρ a) := by
    by_contra hc
    push Not at hc
    exact h3 (C.lobe_link M h1 h2 (mem_wind.2 ⟨h2.2.1, hc, c⟩))
  obtain ⟨a, haI, h5⟩ := h4
  have ha := C.sub a haI
  have hls := h2.symm h
  have hlk : S.lk (S.lk y) = y := h.lk2 y h2.1
  rcases mem_tri.1 h5 with e | e | e
  · have h6 := (R.link_iff h ha).1 (e ▸ hls)
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have h7 : y = S.pv (ρ b) := by rw [← hlk, e, R.lk_succ h ha]
    have h8 : b ∉ I := fun hb => (mem_wind.1 hyN).2.1 b hb (h7 ▸ pv_mem_tri)
    refine ⟨b + 1, b, mem_brd.2 ⟨haI, by omega, h8, Or.inr rfl⟩, ?_, ?_⟩
    · rw [gate, ite_eq_right (by omega), h7]
    · rw [← h.nx_pv (C.row.memA (by omega : b < m)), ← h7]
      exact (C.tset_lobe M).2 y h1
  · exfalso
    have h6 := (C.inn a haI).2 (e ▸ hls)
    rw [← e, hlk] at h6
    exact (mem_wind.1 hyN).2.2 h6
  · have h6 := (R.link_pv ha).1 (e ▸ hls)
    have h7 : y = ρ (a + 1) := by rw [← hlk, e, R.lk_pv h6]
    have h8 : a + 1 ∉ I := fun hb => (mem_wind.1 hyN).2.1 _ hb (h7 ▸ mem_tri_self)
    refine ⟨a, a + 1, mem_brd.2 ⟨haI, h6, h8, Or.inl rfl⟩, ?_, h7 ▸ h1⟩
    rw [gate, ite_eq_left rfl, h7]

end Cut

/-- **What the count gives.** `lobe (ρ (i + 1))` is the component that contains the interval between
the post `i` and the next post `j`, going round. For `j ≤ i` it contains the first and the last
interval. -/
structure Windows (S : Reg D V) (m : ℕ) (ρ : ℕ → D) (I : Finset ℕ) (t : Finset D) : Prop where
  /-- every loaded wall opposite `z` has one demand, and there are no other demands in the fan -/
  wish : ∀ x ∈ S.band m ρ, S.dm x = if x ∈ S.wsh m ρ then 1 else 0
  nb : ∀ i ∈ I, 0 < i ∧ i + 1 < m ∧ i + 1 ∉ I ∧ i - 1 ∉ I
  place : ∀ i j l, Nxt I i j → l < m → l ∉ I → (ρ l ∈ S.lobe ρ I t (ρ (i + 1)) ↔ InW i j l)
  same : ∀ i j, Nxt I i j → S.lobe ρ I t (ρ (i + 1)) = S.lobe ρ I t (ρ (j - 1))
  ex : ∀ i j, Nxt I i j → ∀ x ∈ S.exits (S.lobe ρ I t (ρ (i + 1))),
    S.lk x ∈ t ∨ x = ρ (i + 1) ∨ x = S.pv (ρ (j - 1))
  inj : ∀ i ∈ I, ∀ j ∈ I, S.lobe ρ I t (ρ (i + 1)) = S.lobe ρ I t (ρ (j + 1)) → i = j
  all : ∀ x ∈ S.wind ρ I t, ∃ i ∈ I, x ∈ S.lobe ρ I t (ρ (i + 1))
  /-- with a demand at every copy of `z = org (ρ 0)`, the weight of the component is divisible by 3 -/
  full : ∀ i ∈ I, 18 ∣ (S.res (S.lobe ρ I t (ρ (i + 1)))).val6 +
    12 * S.cops (S.lobe ρ I t (ρ (i + 1))) {S.org (ρ 0)} + 6

end Reg
end Corners
