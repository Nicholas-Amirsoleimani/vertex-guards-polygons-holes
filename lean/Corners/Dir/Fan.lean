module

public import Corners.Core.K
public import Corners.Core.Mirror
public import Plane.Placed
public import Mathlib.Data.List.GetD

/-! # Directions in place of angles

The program never adds angles. Every side of every triangle has a *direction*, and a sum of consecutive angles
at a vertex is compared with 180 degrees by ONE question about the first and the last direction.

* `Dir.cross a b` is the determinant of two directions; it is positive exactly if `b` lies to the left of `a`.
  `Dir.gap a b` is the angle from `a` counterclockwise to `b` (1 means 180 degrees).
* `S.Dirs w`: the region `S` has the directions `w : D → ℂ`. Partners have opposite directions, every triangle
  turns to the left, and every angle of `S` is the angle between two directions.
* **`Dirs.fan_lt`**: if a fan of consecutive triangles has less than 360 degrees, then it has less than 180 degrees
  exactly if the reversed last direction lies to the left of the first one. `fan_eq` and `fan_gt` are the cases of
  exactly 180 degrees and of more. There is a form for lists of darts (`S.Fan l`) and one for numbered darts.
* `S.HasDirs K pt u` is the form for the program: `K` is the table of the corners, `pt v` the corner that belongs to
  the name `v`, `u x` the direction of `x`, written as a pair of corners, and `Dir.Ask K d e` is the question `turn`.
  A side without a demand runs from the corner of its start to the corner of its end; only a loaded wall may have
  another direction (the wall of a triangle that replaces a fragment, see `Corners.Dir.Cap`).
* Parts, more demands, new names, flips, and the mirror image keep the directions. -/

@[expose] public section

noncomputable section

open Real

namespace Corners
namespace Dir

/-! ## 1. Two directions -/

/-- the determinant of two directions: positive exactly if `b` lies to the left of `a` -/
def cross (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- the angle from the direction `a` counterclockwise to the direction `b`; 1 means 180 degrees. It is used only
if `b` lies to the left of `a` -/
def gap (a b : ℂ) : ℝ := Complex.arg (b / a) / π

variable {a b c : ℂ} {s t : ℝ}

theorem cross_swap (a b : ℂ) : cross b a = - cross a b := by
  simp only [cross]; ring
theorem cross_neg (a b : ℂ) : cross a (-b) = - cross a b := by
  simp only [cross, Complex.neg_re, Complex.neg_im]; ring
theorem neg_cross (a b : ℂ) : cross (-a) b = - cross a b := by
  simp only [cross, Complex.neg_re, Complex.neg_im]; ring
theorem cross_self (a : ℂ) : cross a a = 0 := by
  simp only [cross]; ring
theorem cross_add (a b c : ℂ) : cross a (b + c) = cross a b + cross a c := by
  simp only [cross, Complex.add_re, Complex.add_im]; ring
theorem add_cross (a b c : ℂ) : cross (a + b) c = cross a c + cross b c := by
  simp only [cross, Complex.add_re, Complex.add_im]; ring

/-- the reversed `b` lies to the left of `a` exactly if `a` lies to the left of `b` -/
theorem cross_rev (a b : ℂ) : cross a (-b) = cross b a := by
  rw [cross_neg, cross_swap a b]

theorem ne_left (h : 0 < cross a b) : a ≠ 0 := by
  rintro rfl; simp [cross] at h
theorem ne_right (h : 0 < cross a b) : b ≠ 0 := by
  rintro rfl; simp [cross] at h

theorem cross_polar (a b : ℂ) : cross a b = ‖a‖ * ‖b‖ * Real.sin (b.arg - a.arg) := by
  have h1 := Complex.norm_mul_cos_arg a
  have h2 := Complex.norm_mul_sin_arg a
  have h3 := Complex.norm_mul_cos_arg b
  have h4 := Complex.norm_mul_sin_arg b
  rw [cross, ← h1, ← h2, ← h3, ← h4, Real.sin_sub]
  ring

/-- **The heart of the matter.** A number `s` between 0 and 2 that is the angle from `a` to `b` up to full turns
is compared with 1 by the determinant of `a` and `b`. -/
theorem sign_cases (ha : a ≠ 0) (hb : b ≠ 0) (h0 : 0 < s) (h2 : s < 2)
    (hs : ((s * π : ℝ) : Real.Angle) = (b.arg : Real.Angle) - (a.arg : Real.Angle)) :
    (s < 1 ∧ 0 < cross a b) ∨ (s = 1 ∧ cross a b = 0) ∨ (1 < s ∧ cross a b < 0) := by
  have hp := pi_pos
  have e : Real.sin (s * π) = Real.sin (b.arg - a.arg) := by
    have := congrArg Real.Angle.sin hs
    rwa [← Real.Angle.coe_sub, Real.Angle.sin_coe, Real.Angle.sin_coe] at this
  have hn : 0 < ‖a‖ * ‖b‖ := mul_pos (norm_pos_iff.2 ha) (norm_pos_iff.2 hb)
  have hc : cross a b = ‖a‖ * ‖b‖ * Real.sin (s * π) := by rw [cross_polar, e]
  rcases lt_trichotomy s 1 with h | h | h
  · have k := Real.sin_pos_of_pos_of_lt_pi (mul_pos h0 hp) (by nlinarith)
    exact Or.inl ⟨h, by rw [hc]; exact mul_pos hn k⟩
  · refine Or.inr (Or.inl ⟨h, ?_⟩)
    rw [hc, h, one_mul, Real.sin_pi, mul_zero]
  · have k := Real.sin_pos_of_pos_of_lt_pi (x := s * π - π) (by nlinarith) (by nlinarith)
    rw [Real.sin_sub_pi] at k
    exact Or.inr (Or.inr ⟨h, by rw [hc]; nlinarith⟩)

theorem gap_coe (ha : a ≠ 0) (hb : b ≠ 0) :
    ((gap a b * π : ℝ) : Real.Angle) = (b.arg : Real.Angle) - (a.arg : Real.Angle) := by
  have e : gap a b * π = Complex.arg (b / a) := div_mul_cancel₀ _ pi_ne_zero
  rw [e]
  exact Complex.arg_div_coe_angle hb ha

/-- an angle to the left lies between 0 and 180 degrees -/
theorem gap_mem (h : 0 < cross a b) : 0 < gap a b ∧ gap a b < 1 := by
  have ha := ne_left h
  have hN := Complex.normSq_pos.2 ha
  have h1 : 0 < (b / a).im := by
    have e : (b / a).im = cross a b / Complex.normSq a := by
      rw [Complex.div_im, cross]; ring
    rw [e]
    exact div_pos h hN
  constructor
  · refine div_pos (lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun e => ?_) pi_pos
    exact h1.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
  · exact (div_lt_one pi_pos).2 (Complex.arg_lt_pi_iff.2 (Or.inr h1.ne'))

/-- two numbers that are the same angle up to full turns are equal, if they differ by less than 2 -/
theorem eq_of_coe_mul (h : ((s * π : ℝ) : Real.Angle) = ((t * π : ℝ) : Real.Angle)) (h1 : s - t < 2)
    (h2 : -2 < s - t) : s = t := by
  have hp := pi_pos
  have := eq_of_coe h (by nlinarith) (by nlinarith)
  exact mul_right_cancel₀ hp.ne' this

/-- a number between 0 and 1 that is the angle from `a` to `b` up to full turns is `gap a b` -/
theorem eq_gap (ha : a ≠ 0) (hb : b ≠ 0) (h0 : 0 < s) (h1 : s < 1)
    (hs : ((s * π : ℝ) : Real.Angle) = (b.arg : Real.Angle) - (a.arg : Real.Angle)) : s = gap a b := by
  have hc : 0 < cross a b := by
    rcases sign_cases ha hb h0 (by linarith) hs with h | h | h
    · exact h.2
    · linarith [h.1]
    · linarith [h.1]
  have hg := gap_mem hc
  exact eq_of_coe_mul (hs.trans (gap_coe ha hb).symm) (by linarith) (by linarith)

theorem coe_neg_arg (ha : a ≠ 0) : (((-a).arg : ℝ) : Real.Angle) = (a.arg : Real.Angle) + π :=
  Complex.arg_neg_coe_angle ha

/-- **the three angles of a triangle add up to 180 degrees** -/
theorem gap_sum (h1 : 0 < cross a b) (h2 : 0 < cross b c) (h3 : 0 < cross c a) :
    gap a (-c) + gap b (-a) + gap c (-b) = 1 := by
  have ha := ne_left h1
  have hb := ne_left h2
  have hc := ne_left h3
  have m1 := gap_mem (show 0 < cross a (-c) by rw [cross_rev]; exact h3)
  have m2 := gap_mem (show 0 < cross b (-a) by rw [cross_rev]; exact h1)
  have m3 := gap_mem (show 0 < cross c (-b) by rw [cross_rev]; exact h2)
  refine eq_of_coe_mul ?_ (by linarith) (by linarith)
  rw [add_mul, add_mul, Real.Angle.coe_add, Real.Angle.coe_add, gap_coe ha (neg_ne_zero.2 hc),
    gap_coe hb (neg_ne_zero.2 ha), gap_coe hc (neg_ne_zero.2 hb), coe_neg_arg ha, coe_neg_arg hb, coe_neg_arg hc,
    one_mul]
  have h5 : ((π : ℝ) : Real.Angle) + π + π = π := by rw [Real.Angle.coe_pi_add_coe_pi, zero_add]
  refine Eq.trans ?_ h5
  abel

/-- two neighboring angles add up, if together they have less than 180 degrees -/
theorem gap_add (h1 : 0 < cross a b) (h2 : 0 < cross b c) (h3 : 0 < cross a c) :
    gap a b + gap b c = gap a c := by
  have ha := ne_left h1
  have hb := ne_left h2
  have hc := ne_right h2
  have m1 := gap_mem h1
  have m2 := gap_mem h2
  have m3 := gap_mem h3
  refine eq_of_coe_mul ?_ (by linarith) (by linarith)
  rw [add_mul, Real.Angle.coe_add, gap_coe ha hb, gap_coe hb hc, gap_coe ha hc]
  abel

end Dir

namespace Reg
open Dir

/-! ## 2. The directions of a region -/

section Plain
variable {D V : Type} {S : Reg D V} {w : D → ℂ} {x y : D} {v : V} {ρ : ℕ → D} {m n : ℕ}

/-- **`S` has the directions `w`**: partners have opposite directions, every triangle turns to the left at each of
its vertices, and every angle is the angle from the side that starts there to the reversed side that ends there -/
structure Dirs (S : Reg D V) (w : D → ℂ) : Prop where
  opp : ∀ x, S.Link x → w (S.lk x) = - w x
  left : ∀ x ∈ S.A, 0 < cross (w x) (w (S.nx x))
  ang : ∀ x ∈ S.A, S.ang x = gap (w x) (- w (S.pv x))

theorem Dirs.left_pv (h : S.Dirs w) (hG : S.Glued) (hx : x ∈ S.A) : 0 < cross (w x) (- w (S.pv x)) := by
  rw [cross_rev]
  have k := h.left _ (hG.pvA hx)
  rwa [hG.nx_pv hx] at k

theorem Dirs.ne (h : S.Dirs w) (hx : x ∈ S.A) : w x ≠ 0 := ne_left (h.left x hx)

/-- the angles lie between 0 and 180 degrees -/
theorem Dirs.ang_mem (h : S.Dirs w) (hG : S.Glued) (hx : x ∈ S.A) : 0 < S.ang x ∧ S.ang x < 1 := by
  rw [h.ang x hx]
  exact gap_mem (h.left_pv hG hx)

/-- the angles of a triangle add up to 180 degrees -/
theorem Dirs.sum1 (h : S.Dirs w) (hG : S.Glued) (hx : x ∈ S.A) :
    S.ang x + S.ang (S.nx x) + S.ang (S.pv x) = 1 := by
  have hn := hG.nxA x hx
  have hp := hG.pvA hx
  rw [h.ang x hx, h.ang _ hn, h.ang _ hp, hG.pv_nx hx, hG.pv_pv hx]
  have h3 := h.left _ hp
  rw [hG.nx_pv hx] at h3
  exact gap_sum (h.left x hx) (h.left _ hn) h3

theorem Dirs.ang_coe (h : S.Dirs w) (hG : S.Glued) (hx : x ∈ S.A) :
    ((S.ang x * π : ℝ) : Real.Angle) = ((- w (S.pv x)).arg : Real.Angle) - ((w x).arg : Real.Angle) := by
  rw [h.ang x hx]
  exact gap_coe (h.ne hx) (neg_ne_zero.2 (h.ne (hG.pvA hx)))

/-- the next dart of a fan has the reversed direction of the side over which the step goes -/
theorem Dirs.rot (h : S.Dirs w) (hl : S.Link (S.pv x)) : w (S.rot x) = - w (S.pv x) := h.opp _ hl

/-! ## 3. Consecutive angles at a vertex -/

/-- the `n + 1` darts `ρ 0, .., ρ n` start at the same vertex and follow one another around it -/
def Steps (S : Reg D V) (n : ℕ) (ρ : ℕ → D) : Prop :=
  ρ 0 ∈ S.A ∧ ∀ i < n, S.Link (S.pv (ρ i)) ∧ ρ (i + 1) = S.rot (ρ i)

/-- the darts of the list start at the same vertex and follow one another around it -/
def Fan (S : Reg D V) (l : List D) : Prop :=
  (∀ x ∈ l, x ∈ S.A) ∧ l.IsChain fun x y => S.Link (S.pv x) ∧ y = S.rot x

theorem Steps.mem (h : S.Steps n ρ) {i : ℕ} (hi : i ≤ n) : ρ i ∈ S.A := by
  cases i with
  | zero => exact h.1
  | succ i =>
    obtain ⟨h1, h2⟩ := h.2 i (by omega)
    rw [h2]
    exact h1.2.1

/-- a piece of a fan -/
theorem Steps.shift (h : S.Steps n ρ) {i k : ℕ} (hk : i + k ≤ n) : S.Steps k fun j => ρ (i + j) :=
  ⟨h.mem (by omega), fun j hj => h.2 (i + j) (by omega)⟩

/-- the whole fan of a vertex -/
theorem Row.steps (R : S.Row v m ρ) : S.Steps (m - 1) ρ :=
  ⟨R.memA R.pos, fun i hi => R.step i (by omega)⟩

/-- **telescoping**: up to full turns, the sum is the angle from the first direction to the reversed last one -/
theorem Dirs.steps_coe (h : S.Dirs w) (hG : S.Glued) (hs : S.Steps n ρ) :
    (((∑ i ∈ Finset.range (n + 1), S.ang (ρ i)) * π : ℝ) : Real.Angle) =
      ((- w (S.pv (ρ n))).arg : Real.Angle) - ((w (ρ 0)).arg : Real.Angle) := by
  induction n with
  | zero => simpa using h.ang_coe hG hs.1
  | succ n ih =>
    obtain ⟨h1, h2⟩ := hs.2 n (by omega)
    rw [Finset.sum_range_succ, add_mul, Real.Angle.coe_add, ih ⟨hs.1, fun i hi => hs.2 i (by omega)⟩,
      h.ang_coe hG (hs.mem le_rfl), h2, h.rot h1]
    abel

theorem Dirs.steps_pos (h : S.Dirs w) (hG : S.Glued) (hs : S.Steps n ρ) :
    0 < ∑ i ∈ Finset.range (n + 1), S.ang (ρ i) :=
  Finset.sum_pos (fun i hi => (h.ang_mem hG (hs.mem (by have := Finset.mem_range.1 hi; omega))).1)
    ⟨0, Finset.mem_range.2 (by omega)⟩

/-- the three cases for a fan of less than 360 degrees -/
theorem Dirs.steps_cases (h : S.Dirs w) (hG : S.Glued) (hs : S.Steps n ρ)
    (h2 : ∑ i ∈ Finset.range (n + 1), S.ang (ρ i) < 2) :
    (∑ i ∈ Finset.range (n + 1), S.ang (ρ i) < 1 ∧ 0 < cross (w (ρ 0)) (- w (S.pv (ρ n)))) ∨
    (∑ i ∈ Finset.range (n + 1), S.ang (ρ i) = 1 ∧ cross (w (ρ 0)) (- w (S.pv (ρ n))) = 0) ∨
    (1 < ∑ i ∈ Finset.range (n + 1), S.ang (ρ i) ∧ cross (w (ρ 0)) (- w (S.pv (ρ n))) < 0) :=
  sign_cases (h.ne hs.1) (neg_ne_zero.2 (h.ne (hG.pvA (hs.mem le_rfl)))) (h.steps_pos hG hs) h2
    (h.steps_coe hG hs)

/-- **Less than 180 degrees: one question about the first and the last direction** -/
theorem Dirs.fan_lt (h : S.Dirs w) (hG : S.Glued) (hs : S.Steps n ρ)
    (h2 : ∑ i ∈ Finset.range (n + 1), S.ang (ρ i) < 2) :
    ∑ i ∈ Finset.range (n + 1), S.ang (ρ i) < 1 ↔ 0 < cross (w (ρ 0)) (- w (S.pv (ρ n))) := by
  rcases h.steps_cases hG hs h2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> intro k <;> linarith

/-- exactly 180 degrees: the two directions lie on one line -/
theorem Dirs.fan_eq (h : S.Dirs w) (hG : S.Glued) (hs : S.Steps n ρ)
    (h2 : ∑ i ∈ Finset.range (n + 1), S.ang (ρ i) < 2) :
    ∑ i ∈ Finset.range (n + 1), S.ang (ρ i) = 1 ↔ cross (w (ρ 0)) (- w (S.pv (ρ n))) = 0 := by
  rcases h.steps_cases hG hs h2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> intro k <;> linarith

/-- more than 180 degrees: the question with the two directions exchanged -/
theorem Dirs.fan_gt (h : S.Dirs w) (hG : S.Glued) (hs : S.Steps n ρ)
    (h2 : ∑ i ∈ Finset.range (n + 1), S.ang (ρ i) < 2) :
    1 < ∑ i ∈ Finset.range (n + 1), S.ang (ρ i) ↔ 0 < cross (- w (S.pv (ρ n))) (w (ρ 0)) := by
  rw [cross_swap (w (ρ 0))]
  rcases h.steps_cases hG hs h2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> intro k <;> linarith

/-- a sum of less than 180 degrees IS the angle between the two directions -/
theorem Dirs.fan_gap (h : S.Dirs w) (hG : S.Glued) (hs : S.Steps n ρ)
    (h1 : ∑ i ∈ Finset.range (n + 1), S.ang (ρ i) < 1) :
    ∑ i ∈ Finset.range (n + 1), S.ang (ρ i) = gap (w (ρ 0)) (- w (S.pv (ρ n))) :=
  eq_gap (h.ne hs.1) (neg_ne_zero.2 (h.ne (hG.pvA (hs.mem le_rfl)))) (h.steps_pos hG hs) h1
    (h.steps_coe hG hs)

/-! ### The same for lists -/

/-- a nonempty list as numbered darts -/
theorem Fan.steps {l : List D} (hl : S.Fan l) (hne : l ≠ []) :
    S.Steps (l.length - 1) (fun i => l.getD i (l.head hne)) ∧
      ∑ i ∈ Finset.range (l.length - 1 + 1), S.ang (l.getD i (l.head hne)) = (l.map S.ang).sum ∧
      l.getD 0 (l.head hne) = l.head hne ∧ l.getD (l.length - 1) (l.head hne) = l.getLast hne := by
  have h0 : 0 < l.length := List.length_pos_iff.2 hne
  have g : ∀ (i : ℕ) (hi : i < l.length), l.getD i (l.head hne) = l[i] := fun i hi =>
    List.getD_eq_getElem l _ hi
  refine ⟨⟨?_, fun i hi => ?_⟩, ?_, ?_, ?_⟩
  · show l.getD 0 (l.head hne) ∈ S.A
    rw [g 0 h0]
    exact hl.1 _ (List.getElem_mem _)
  · have k := List.isChain_iff_getElem.1 hl.2 i (by omega)
    show S.Link (S.pv (l.getD i (l.head hne))) ∧ l.getD (i + 1) (l.head hne) = S.rot (l.getD i (l.head hne))
    rw [g i (by omega), g (i + 1) (by omega)]
    exact k
  · rw [show l.length - 1 + 1 = l.length by omega, Finset.sum_range, ← Fin.sum_univ_fun_getElem l S.ang]
    exact Finset.sum_congr rfl fun i _ => by rw [g i i.2]
  · rw [g 0 h0, List.head_eq_getElem]
  · rw [g _ (by omega), List.getLast_eq_getElem]

theorem Dirs.list_lt (h : S.Dirs w) (hG : S.Glued) {l : List D} (hl : S.Fan l) (hne : l ≠ [])
    (h2 : (l.map S.ang).sum < 2) :
    (l.map S.ang).sum < 1 ↔ 0 < cross (w (l.head hne)) (- w (S.pv (l.getLast hne))) := by
  obtain ⟨k1, k2, k3, k4⟩ := hl.steps hne
  have := h.fan_lt hG k1 (by rw [k2]; exact h2)
  rwa [k2, k3, k4] at this

theorem Dirs.list_eq (h : S.Dirs w) (hG : S.Glued) {l : List D} (hl : S.Fan l) (hne : l ≠ [])
    (h2 : (l.map S.ang).sum < 2) :
    (l.map S.ang).sum = 1 ↔ cross (w (l.head hne)) (- w (S.pv (l.getLast hne))) = 0 := by
  obtain ⟨k1, k2, k3, k4⟩ := hl.steps hne
  have := h.fan_eq hG k1 (by rw [k2]; exact h2)
  rwa [k2, k3, k4] at this

/-! ### Reflex links -/

/-- a link is reflex at the start of `x`: the fan of the two triangles beside it -/
theorem Dirs.mk_iff (h : S.Dirs w) (hG : S.Glued) :
    S.Mk x ↔ S.Link x ∧ ¬ 0 < cross (w (S.nx (S.lk x))) (- w (S.pv x)) := by
  refine and_congr_right fun hl => ?_
  have hA := hG.nxA _ hl.2.1
  have hs : S.Steps 1 fun i => if i = 0 then S.nx (S.lk x) else x := by
    refine ⟨hA, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    show S.Link (S.pv (S.nx (S.lk x))) ∧ x = S.lk (S.pv (S.nx (S.lk x)))
    rw [hG.pv_nx hl.2.1, hG.lk2 x hl.1]
    exact ⟨hl.symm hG, rfl⟩
  have e : ∑ i ∈ Finset.range (1 + 1), S.ang (if i = 0 then S.nx (S.lk x) else x) =
      S.ang x + S.ang (S.nx (S.lk x)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    exact add_comm _ _
  have m1 := h.ang_mem hG hl.1
  have m2 := h.ang_mem hG hA
  have k := h.fan_lt hG hs (by rw [e]; linarith)
  rw [e] at k
  exact not_lt.symm.trans (not_congr k)

/-- a link can be flipped: two questions, one at each end -/
theorem Dirs.flp_iff (h : S.Dirs w) (hG : S.Glued) :
    S.Flp x ↔ S.Link x ∧ 0 < cross (w (S.nx (S.lk x))) (- w (S.pv x)) ∧
      0 < cross (w (S.nx x)) (- w (S.pv (S.lk x))) := by
  unfold Flp
  refine and_congr_right fun hl => ?_
  rw [h.mk_iff hG, h.mk_iff hG, hG.lk2 x hl.1]
  constructor
  · exact fun k => ⟨not_not.1 fun c => k.1 ⟨hl, c⟩, not_not.1 fun c => k.2 ⟨hl.symm hG, c⟩⟩
  · exact fun k => ⟨fun c => c.2 k.1, fun c => c.2 k.2⟩

/-! ### The whole angle at a vertex: the two walls of its fan -/

/-- the fan of `v` begins at every wall that starts at `v` -/
theorem Row.first_eq (hG : S.Glued) (R : S.Row v m ρ) (hx : S.Wall x) (e : S.org x = v) : ρ 0 = x := by
  obtain ⟨i, hi, rfl⟩ := R.index hx.1 e
  rw [(R.wall_iff hG hi).1 hx]

/-- the fan of `v` ends at every wall that ends at `v` -/
theorem Row.last_eq (hG : S.Glued) (R : S.Row v m ρ) (hy : S.Wall y) (e : S.dst y = v) :
    S.pv (ρ (m - 1)) = y := by
  obtain ⟨i, hi, k⟩ := R.index (hG.nxA y hy.1) e
  have k2 : S.pv (ρ i) = y := by rw [k]; exact hG.pv_nx hy.1
  rw [← (R.wall_pv_iff hi).1 (by rw [k2]; exact hy)]
  exact k2

end Plain

section Whole
variable {D V : Type} [DecidableEq D] {S : Reg D V} {w : D → ℂ} {x y : D} {v : V} {ln : V → ℕ} {o : ℕ}
  {ρ : ℕ → D} {m : ℕ}

theorem Row.sum_pred (R : S.Row v m ρ) : ∑ i ∈ Finset.range (m - 1 + 1), S.ang (ρ i) = S.tot v := by
  have := R.pos
  rw [R.tot_eq_sum, show m - 1 + 1 = m by omega]

theorem Dirs.row_lt (h : S.Dirs w) (hG : S.Glued) (R : S.Row v m ρ) (h2 : S.tot v < 2) (hx : S.Wall x)
    (ex : S.org x = v) (hy : S.Wall y) (ey : S.dst y = v) : S.tot v < 1 ↔ 0 < cross (w x) (- w y) := by
  have k := h.fan_lt hG R.steps (by rw [R.sum_pred]; exact h2)
  rwa [R.sum_pred, R.first_eq hG hx ex, R.last_eq hG hy ey] at k

theorem Dirs.row_gap (h : S.Dirs w) (hG : S.Glued) (R : S.Row v m ρ) (h1 : S.tot v < 1) (hx : S.Wall x)
    (ex : S.org x = v) (hy : S.Wall y) (ey : S.dst y = v) : S.tot v = gap (w x) (- w y) := by
  have k := h.fan_gap hG R.steps (by rw [R.sum_pred]; exact h1)
  rwa [R.sum_pred, R.first_eq hG hx ex, R.last_eq hG hy ey] at k

/-- **Convex or not: one question about the two walls of a vertex.** `x` is the wall that starts at `v`, `y` the
wall that ends there. -/
theorem Dirs.tot_lt (h : S.Dirs w) (hP : S.Piece ln o) (hE : S.Exact) (hx : S.Wall x) (ex : S.org x = v)
    (hy : S.Wall y) (ey : S.dst y = v) : S.tot v < 1 ↔ 0 < cross (w x) (- w y) := by
  obtain ⟨m, r, R⟩ := hP.exists_row hE hx.1
  rw [ex] at R
  exact h.row_lt hP.toGlued R (hP.lt2 v) hx ex hy ey

/-- the angle at a convex vertex is the angle between its two walls -/
theorem Dirs.tot_gap (h : S.Dirs w) (hP : S.Piece ln o) (hE : S.Exact) (hx : S.Wall x) (ex : S.org x = v)
    (hy : S.Wall y) (ey : S.dst y = v) (h1 : S.tot v < 1) : S.tot v = gap (w x) (- w y) := by
  obtain ⟨m, r, R⟩ := hP.exists_row hE hx.1
  rw [ex] at R
  exact h.row_gap hP.toGlued R h1 hx ex hy ey

end Whole

/-! ## 4. Flips -/

section Flips
variable {D V : Type} [DecidableEq D] {S : Reg D V} {w : D → ℂ} {r : Rule V} {s x : D}

/-- the partner of a side lies in another triangle -/
theorem Dirs.lk_not_tri (h : S.Dirs w) (hG : S.Glued) (hs : S.Link s) : S.lk s ∉ S.tri s := by
  rw [mem_tri]
  rintro (k | k | k)
  · exact hs.2.2 k
  · have h1 := h.left s hs.1
    rw [← k, h.opp s hs, cross_neg, cross_self] at h1
    simp at h1
  · have h1 := h.left _ (hG.pvA hs.1)
    rw [hG.nx_pv hs.1, ← k, h.opp s hs, neg_cross, cross_self] at h1
    simp at h1

/-- the directions after the flip of `s`: only the two darts of the link get new ones, `w → z` and `z → w` -/
def turnW (S : Reg D V) (r : Rule V) (w : D → ℂ) (s x : D) : ℂ :=
  if x = S.s1 r s then - (w (S.nx (S.lk s)) + w (S.pv s)) else
  if x = S.s2 r s then w (S.nx (S.lk s)) + w (S.pv s) else w x

/-- **A flip of two triangles whose sides close up keeps the directions**, if the rule gives the angle between the
side `z → x` and the new link `z → w` -/
theorem Dirs.flip (h : S.Dirs w) (hG : S.Glued) (hs : S.Flp s)
    (h1 : w s + w (S.nx s) + w (S.pv s) = 0)
    (h2 : w (S.lk s) + w (S.nx (S.lk s)) + w (S.pv (S.lk s)) = 0)
    (hz : S.gz r s = gap (w (S.pv s)) (w (S.nx (S.lk s)) + w (S.pv s))) :
    (S.flip r s).Dirs (S.turnW r w s) := by
  have H : S.Six s := hG.six hs.1 (h.lk_not_tri hG hs.1)
  obtain ⟨hl, hx, hy⟩ := (h.flp_iff hG).1 hs
  have ht := h.opp s hl
  -- the values at the six darts
  have wp : S.turnW r w s (S.s1 r s) = - (w (S.nx (S.lk s)) + w (S.pv s)) := ite_eq_left rfl
  have wq : S.turnW r w s (S.s2 r s) = w (S.nx (S.lk s)) + w (S.pv s) := by
    unfold turnW; rw [ite_eq_right (H.pq r).symm, ite_eq_left rfl]
  have wo : ∀ z, z ≠ s → z ≠ S.lk s → S.turnW r w s z = w z := by
    intro z z1 z2
    unfold turnW; rw [ite_eq_right (ne_s1 z1 z2 r), ite_eq_right (ne_s2 z1 z2 r)]
  have wc := wo _ H.sc.symm H.tc.symm
  have wb := wo _ H.sb.symm H.tb.symm
  have wa := wo _ H.sa.symm H.ta.symm
  have we := wo _ H.se.symm H.te.symm
  -- the old triangles
  have l1 := h.left s H.sA
  have l2 := h.left _ H.aA
  have l3 := h.left _ H.bA
  have l4 := h.left _ H.tA
  have l5 := h.left _ H.cA
  have l6 := h.left _ H.eA
  have a1 := h.ang s H.sA
  have a2 := h.ang _ H.aA
  have a3 := h.ang _ H.bA
  have a4 := h.ang _ H.tA
  have a5 := h.ang _ H.cA
  have a6 := h.ang _ H.eA
  rw [hG.pv_nx H.sA] at a2
  rw [hG.pv_pv H.sA] at a3
  rw [hG.pv_nx H.tA] at a5
  rw [hG.pv_pv H.tA] at a6
  change 0 < cross (w (S.nx s)) (w (S.pv s)) at l2
  change 0 < cross (w (S.nx (S.lk s))) (w (S.pv (S.lk s))) at l5
  rw [H.nxb] at l3
  rw [H.nxe] at l6
  rw [ht] at h2 l4 l6 a4 a5
  generalize w (S.nx (S.lk s)) = c at *
  generalize w (S.pv s) = b at *
  generalize w (S.nx s) = a at *
  generalize w (S.pv (S.lk s)) = e at *
  generalize w s = σ at *
  have hq : c + b = - (a + e) := by linear_combination h1 + h2
  rw [cross_rev] at hx hy
  -- the new triangles
  have n1 : 0 < cross c (-(c + b)) := by
    rw [cross_neg, cross_add, cross_self, zero_add, ← cross_swap]; exact hx
  have n2 : 0 < cross (-(c + b)) b := by
    rw [neg_cross, add_cross, cross_self, add_zero, ← cross_swap]; exact hx
  have n3 : 0 < cross a (c + b) := by
    rw [hq, cross_neg, cross_add, cross_self, zero_add, ← cross_swap]; exact hy
  have n4 : 0 < cross (c + b) e := by
    rw [hq, neg_cross, add_cross, cross_self, add_zero, ← cross_swap]; exact hy
  -- the new angles
  have g1 : gap c σ + gap σ (-b) = gap c (-b) := by
    rw [neg_cross, ← cross_swap] at l4
    exact gap_add l4 (by rw [cross_rev]; exact l3) (by rw [cross_rev]; exact hx)
  have g2 : gap a (-σ) + gap (-σ) (-e) = gap a (-e) :=
    gap_add (by rw [cross_rev]; exact l1) (by rw [cross_rev]; exact l6) (by rw [cross_rev]; exact hy)
  have g3 : gap c (-b) + gap (-(c + b)) (-c) + gap b (-(-(c + b))) = 1 := gap_sum n1 n2 hx
  have g4 : gap b (c + b) + gap (c + b) (-a) = gap b (-a) := by
    refine gap_add ?_ (by rw [cross_rev]; exact n3) (by rw [cross_rev]; exact l2)
    rw [cross_add, cross_self, add_zero]; exact hx
  have g5 : gap e (-(c + b)) + gap (-(c + b)) (-c) = gap e (-c) := by
    refine gap_add ?_ (by rw [cross_rev]; exact n1) (by rw [cross_rev]; exact l5)
    rw [cross_rev]; exact n4
  rw [neg_neg] at a5 g3
  refine ⟨fun x hx => ?_, fun x hxA => ?_, fun x hxA => ?_⟩
  · have hx' : S.Link x := hx
    show S.turnW r w s (S.lk x) = - S.turnW r w s x
    by_cases x1 : x = S.s1 r s
    · rw [x1, H.lkp r, wp, wq, neg_neg]
    · by_cases x2 : x = S.s2 r s
      · rw [x2, H.lkq r, wp, wq]
      · obtain ⟨y1, y2⟩ := ne_of_ne_s12 x1 x2
        rw [wo x y1 y2, wo (S.lk x) (fun k => y2 ?_) (fun k => y1 (hG.lk_inj hx'.1 H.sA k)), h.opp x hx']
        rw [← hG.lk2 x hx'.1, k]
  · rcases S.flip_cases r s x with rfl | rfl | rfl | rfl | rfl | rfl | ⟨o1, o2⟩
    · rw [flip_nx_c H, wc, wp]; exact n1
    · rw [flip_nx_p H, wp, wb]; exact n2
    · rw [flip_nx_b H, wb, wc]; exact hx
    · rw [flip_nx_a H, wa, wq]; exact n3
    · rw [flip_nx_q H, wq, we]; exact n4
    · rw [flip_nx_e H, we, wa]; exact hy
    · have m1 := hG.nx_not_mem_tri H.sA hxA o1
      have m2 := hG.nx_not_mem_tri H.tA hxA o2
      rw [flip_nx_out o1 o2, wo x (ne_of_not_mem_tri o1).1 (ne_of_not_mem_tri o2).1,
        wo _ (ne_of_not_mem_tri m1).1 (ne_of_not_mem_tri m2).1]
      exact h.left x hxA
  · rcases S.flip_cases r s x with rfl | rfl | rfl | rfl | rfl | rfl | ⟨o1, o2⟩
    · rw [flip_ang_c H, flip_pv_c H, wc, wb, a1, a5]; linarith
    · rw [flip_ang_p H, flip_pv_p H, wp, wc, a1, a5, hz]; linarith
    · rw [flip_ang_b H, flip_pv_b H, wb, wp, neg_neg, hz]
    · rw [flip_ang_a H, flip_pv_a H, wa, we, a2, a4]; exact g2
    · rw [flip_ang_q H, flip_pv_q H, wq, wa, a3, hz]; linarith
    · rw [flip_ang_e H, flip_pv_e H, we, wq, a6, a1, a5, hz]; linarith
    · have m1 := hG.nx_not_mem_tri H.sA hxA o1
      have m2 := hG.nx_not_mem_tri H.tA hxA o2
      have m3 := hG.nx_not_mem_tri H.sA (hG.nxA x hxA) m1
      have m4 := hG.nx_not_mem_tri H.tA (hG.nxA x hxA) m2
      rw [flip_ang_out o1 o2, flip_pv_out hG H hxA o1 o2, wo x (ne_of_not_mem_tri o1).1 (ne_of_not_mem_tri o2).1,
        wo (S.pv x) (ne_of_not_mem_tri m3).1 (ne_of_not_mem_tri m4).1]
      exact h.ang x hxA

end Flips

end Reg

/-! ## 5. Directions as pairs of corners -/

namespace Dir

/-- the direction `(i, j)` leads from corner `i` to corner `j`; this is the reversed one -/
def rev (d : ℕ × ℕ) : ℕ × ℕ := (d.2, d.1)

/-- the direction `(i, j)` as a vector; `K` is the table of the corners -/
def dirv (K : ℕ → Pt) (d : ℕ × ℕ) : ℂ := vec (K d.1) (K d.2)

/-- **the question `turn`**: the direction `e` lies to the left of the direction `d` -/
def Ask (K : ℕ → Pt) (d e : ℕ × ℕ) : Prop :=
  0 < ((K d.2).1 - (K d.1).1) * ((K e.2).2 - (K e.1).2) - ((K d.2).2 - (K d.1).2) * ((K e.2).1 - (K e.1).1)

/-- the angle from the direction `d` counterclockwise to the direction `e`; 1 means 180 degrees -/
def angle (K : ℕ → Pt) (d e : ℕ × ℕ) : ℝ := gap (dirv K d) (dirv K e)

/-- the mirror image of a point -/
def mirP (q : Pt) : Pt := (q.1, -q.2)

variable {K : ℕ → Pt} {d e : ℕ × ℕ}

@[simp] theorem rev_rev (d : ℕ × ℕ) : rev (rev d) = d := rfl

theorem ask_iff : Ask K d e ↔ 0 < cross (dirv K d) (dirv K e) := Iff.rfl

theorem dirv_rev (K : ℕ → Pt) (d : ℕ × ℕ) : dirv K (rev d) = - dirv K d := vec_swap _ _

theorem ask_rev_iff : Ask K d (rev e) ↔ 0 < cross (dirv K d) (- dirv K e) := by
  rw [ask_iff, dirv_rev]

/-- the question about a reversed direction is the question the other way around -/
theorem ask_rev : Ask K d (rev e) ↔ Ask K e d := by
  rw [ask_rev_iff, cross_rev, ask_iff]

theorem angle_rev (K : ℕ → Pt) (d e : ℕ × ℕ) : angle K d (rev e) = gap (dirv K d) (- dirv K e) := by
  rw [angle, dirv_rev]

theorem mirP_mirP (q : Pt) : mirP (mirP q) = q := Prod.ext rfl (neg_neg _)
theorem mirP_comp {α : Type*} (f : α → Pt) : mirP ∘ (mirP ∘ f) = f := funext fun _ => mirP_mirP _

/-- **in the mirror the question is asked the other way around** -/
theorem ask_mir : Ask (mirP ∘ K) d e ↔ Ask K e d := by
  simp only [Ask, mirP, Function.comp_apply]
  constructor <;> intro h <;> linarith

theorem vec_mirP (p q : Pt) : vec (mirP p) (mirP q) = (starRingEnd ℂ) (vec p q) := by
  apply Complex.ext <;> simp [vec, mirP]; ring

theorem gap_conj (a b : ℂ) : gap ((starRingEnd ℂ) a) ((starRingEnd ℂ) b) = gap b a := by
  have e : (starRingEnd ℂ) b / (starRingEnd ℂ) a = (starRingEnd ℂ) (b / a) := (map_div₀ _ _ _).symm
  rw [gap, gap, e, Complex.arg_conj, ← Complex.arg_inv, inv_div]

/-- the angle in the mirror -/
theorem angle_mir : angle (mirP ∘ K) d e = angle K e d := by
  show gap (vec (mirP _) (mirP _)) (vec (mirP _) (mirP _)) = _
  rw [vec_mirP, vec_mirP, gap_conj]
  rfl

theorem ccw_mirP (v q r : Pt) : ccw (mirP v) (mirP q) (mirP r) = ccw v r q := by
  simp only [ccw, mirP]; ring

theorem angl_mirP (v q r : Pt) : angl (mirP v) (mirP q) (mirP r) = angl v r q := by
  have k := gap_conj (vec v q) (vec v r)
  rw [← vec_mirP, ← vec_mirP] at k
  exact (div_left_inj₀ pi_ne_zero).1 k

/-- **The rule takes the new angles from the plane**, where the vertex `v` stands at `pt v`: it is `trueRule`, or its
mirror image for a region that is the mirror image of one in the plane -/
def Fair {V : Type} (r : Rule V) (pt : V → Pt) : Prop :=
  r = Room.trueRule pt ∨ r = (Room.trueRule (mirP ∘ pt)).mir

theorem fair_true {V : Type} (pt : V → Pt) : Fair (Room.trueRule pt) pt := Or.inl rfl

theorem Fair.mir {V : Type} {r : Rule V} {pt : V → Pt} (h : Fair r pt) : Fair r.mir (mirP ∘ pt) := by
  rcases h with rfl | rfl
  · exact Or.inr (by rw [mirP_comp])
  · exact Or.inl (Rule.mir_mir _)

/-- the same for other names -/
theorem Fair.comap {U V : Type} {r : Rule V} {pt : V → Pt} (h : Fair r pt) (q : U → V) :
    Fair (r.comap q) (pt ∘ q) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem vec_tri (a b c : Pt) : vec a b + vec b c + vec c a = 0 := by
  apply Complex.ext <;> simp [vec]

theorem vec_add (a b c : Pt) : vec a b + vec b c = vec a c := by
  apply Complex.ext <;> simp [vec]

/-- the angle of a triangle in the plane -/
theorem gap_vec (v q r : Pt) : gap (vec v q) (vec v r) = angl v q r / π := rfl

theorem cross_vec (v q r : Pt) : cross (vec v q) (vec v r) = ccw v q r := rfl

end Dir

namespace Reg
open Dir

section Table
variable {D V U : Type} {S : Reg D V} {K : ℕ → Pt} {pt : V → Pt} {u u' : D → ℕ × ℕ} {x y : D} {v : V}
  {ρ : ℕ → D} {n : ℕ}

/-- **`S` has the directions `u`** (pairs of corners from the table `K`). `pt v` is the point where the vertex with
the name `v` stands. A side without a demand runs from the point of its start to the point of its end; a loaded
wall may have any direction that fits to the angles. -/
structure HasDirs (S : Reg D V) (K : ℕ → Pt) (pt : V → Pt) (u : D → ℕ × ℕ) : Prop where
  left : ∀ x ∈ S.A, Ask K (u x) (u (S.nx x))
  ang : ∀ x ∈ S.A, S.ang x = angle K (u x) (rev (u (S.pv x)))
  real : ∀ x ∈ S.A, S.dm x = 0 → K (u x).1 = pt (S.org x) ∧ K (u x).2 = pt (S.dst x)

/-- a side of a link carries no demand -/
theorem Glued.dm_link (hG : S.Glued) (hx : S.Link x) : S.dm x = 0 :=
  Nat.eq_zero_of_not_pos fun h => hG.dmW x hx.1 h hx

theorem HasDirs.dirv_eq (h : S.HasDirs K pt u) (hx : x ∈ S.A) (h0 : S.dm x = 0) :
    dirv K (u x) = vec (pt (S.org x)) (pt (S.dst x)) := by
  obtain ⟨h1, h2⟩ := h.real x hx h0
  rw [dirv, h1, h2]

/-- the directions as vectors -/
theorem HasDirs.dirs (h : S.HasDirs K pt u) (hG : S.Glued) : S.Dirs fun z => dirv K (u z) where
  opp x hx := by
    have hl := hx.symm hG
    show dirv K (u (S.lk x)) = - dirv K (u x)
    rw [h.dirv_eq hl.1 (hG.dm_link hl), h.dirv_eq hx.1 (hG.dm_link hx), hG.ends x hx, hG.dst_lk hx]
    exact vec_swap _ _
  left x hx := h.left x hx
  ang x hx := by rw [h.ang x hx, angle_rev]

/-- **Less than 180 degrees: the question `turn` about the first and the reversed last direction of the fan** -/
theorem HasDirs.fan_lt (h : S.HasDirs K pt u) (hG : S.Glued) (hs : S.Steps n ρ)
    (h2 : ∑ i ∈ Finset.range (n + 1), S.ang (ρ i) < 2) :
    ∑ i ∈ Finset.range (n + 1), S.ang (ρ i) < 1 ↔ Ask K (u (ρ 0)) (rev (u (S.pv (ρ n)))) :=
  ((h.dirs hG).fan_lt hG hs h2).trans ask_rev_iff.symm

/-- exactly 180 degrees: the answer is no, in both orders -/
theorem HasDirs.fan_eq (h : S.HasDirs K pt u) (hG : S.Glued) (hs : S.Steps n ρ)
    (h2 : ∑ i ∈ Finset.range (n + 1), S.ang (ρ i) < 2) :
    ∑ i ∈ Finset.range (n + 1), S.ang (ρ i) = 1 ↔
      ¬ Ask K (u (ρ 0)) (rev (u (S.pv (ρ n)))) ∧ ¬ Ask K (rev (u (S.pv (ρ n)))) (u (ρ 0)) := by
  rw [ask_rev_iff, ask_iff, dirv_rev, cross_swap (dirv K (u (ρ 0)))]
  rcases (h.dirs hG).steps_cases hG hs h2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨fun k => absurd k a.ne, fun k => absurd b k.1⟩
  · exact ⟨fun _ => ⟨by rw [b]; exact lt_irrefl _, by rw [b, neg_zero]; exact lt_irrefl _⟩, fun _ => a⟩
  · exact ⟨fun k => absurd k a.ne', fun k => absurd (neg_pos.2 b) k.2⟩

/-- the same for a list of consecutive darts -/
theorem HasDirs.list_lt (h : S.HasDirs K pt u) (hG : S.Glued) {l : List D} (hl : S.Fan l) (hne : l ≠ [])
    (h2 : (l.map S.ang).sum < 2) :
    (l.map S.ang).sum < 1 ↔ Ask K (u (l.head hne)) (rev (u (S.pv (l.getLast hne)))) :=
  ((h.dirs hG).list_lt hG hl hne h2).trans ask_rev_iff.symm

/-- reflex: one question -/
theorem HasDirs.mk_iff (h : S.HasDirs K pt u) (hG : S.Glued) :
    S.Mk x ↔ S.Link x ∧ ¬ Ask K (u (S.nx (S.lk x))) (rev (u (S.pv x))) := by
  rw [(h.dirs hG).mk_iff hG, ask_rev_iff]

/-- flippable: two questions -/
theorem HasDirs.flp_iff (h : S.HasDirs K pt u) (hG : S.Glued) :
    S.Flp x ↔ S.Link x ∧ Ask K (u (S.nx (S.lk x))) (rev (u (S.pv x))) ∧
      Ask K (u (S.nx x)) (rev (u (S.pv (S.lk x)))) := by
  rw [(h.dirs hG).flp_iff hG, ask_rev_iff, ask_rev_iff]

/-! ### The start, parts, demands, names -/

/-- only the directions of the darts in use matter -/
theorem HasDirs.congr (h : S.HasDirs K pt u) (hG : S.Glued) (e : ∀ x ∈ S.A, u' x = u x) :
    S.HasDirs K pt u' where
  left x hx := by rw [e x hx, e _ (hG.nxA x hx)]; exact h.left x hx
  ang x hx := by rw [e x hx, e _ (hG.pvA hx)]; exact h.ang x hx
  real x hx := by rw [e x hx]; exact h.real x hx

/-- **The start**: triangles in the plane, where every side runs from the point of its start to the point of its
end, have these directions -/
theorem HasDirs.start (hG : S.Glued) (hu : ∀ x ∈ S.A, K (u x).1 = pt (S.org x) ∧ K (u x).2 = pt (S.dst x))
    (pos : ∀ x ∈ S.A, 0 < ccw (pt (S.org x)) (pt (S.dst x)) (pt (S.org (S.pv x))))
    (ang : ∀ x ∈ S.A, S.ang x = angl (pt (S.org x)) (pt (S.dst x)) (pt (S.org (S.pv x))) / π) :
    S.HasDirs K pt u where
  left x hx := by
    obtain ⟨h1, h2⟩ := hu x hx
    obtain ⟨h3, h4⟩ := hu _ (hG.nxA x hx)
    have k : 0 < ccw (pt (S.org x)) (pt (S.dst x)) (pt (S.dst (S.nx x))) := pos x hx
    have h3 : K (u (S.nx x)).1 = pt (S.dst x) := h3
    unfold Ask
    rw [h1, h2, h3, h4]
    simp only [ccw] at k
    linarith
  ang x hx := by
    obtain ⟨h1, h2⟩ := hu x hx
    obtain ⟨h3, h4⟩ := hu _ (hG.pvA hx)
    rw [hG.dst_pv hx] at h4
    rw [ang x hx, angle, dirv, dirv, rev, h1, h2, h3, h4, gap_vec]
  real x hx _ := hu x hx

/-- **Parts, more demands, other names**: `T` has the triangles of some darts of `S`, perhaps with more demands and
with other names for the vertices at the same points -/
theorem HasDirs.sub {T : Reg D U} {pt' : U → Pt} (h : S.HasDirs K pt u) (hA : T.A ⊆ S.A)
    (hT : ∀ x ∈ T.A, T.nx x ∈ T.A) (nx : ∀ x ∈ T.A, T.nx x = S.nx x) (ang : ∀ x ∈ T.A, T.ang x = S.ang x)
    (dm : ∀ x ∈ T.A, T.dm x = 0 → S.dm x = 0) (org : ∀ x ∈ T.A, pt' (T.org x) = pt (S.org x))
    (hu : ∀ x ∈ T.A, u' x = u x) : T.HasDirs K pt' u' where
  left x hx := by rw [hu _ (hT x hx), hu x hx, nx x hx]; exact h.left x (hA hx)
  ang x hx := by
    have e : T.pv x = S.pv x := by
      show T.nx (T.nx x) = S.nx (S.nx x)
      rw [nx _ (hT x hx), nx x hx]
    have hp : T.pv x ∈ T.A := hT _ (hT x hx)
    rw [hu _ hp, hu x hx, ang x hx, e]
    exact h.ang x (hA hx)
  real x hx h0 := by
    have e : pt' (T.dst x) = pt (S.dst x) := by
      show pt' (T.org (T.nx x)) = pt (S.org (S.nx x))
      rw [org _ (hT x hx), nx x hx]
    rw [hu x hx, org x hx, e]
    exact h.real x (hA hx) (dm x hx h0)

/-- a part has the same directions -/
theorem HasDirs.res (h : S.HasDirs K pt u) {B : Finset D} (hB : S.TSet B) : (S.res B).HasDirs K pt u :=
  h.sub hB.1 hB.2 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ k => k) (fun _ _ => rfl) fun _ _ => rfl

/-- more demands do no harm -/
theorem HasDirs.more (h : S.HasDirs K pt u) (hG : S.Glued) (e a : D → ℕ) : (S.more e a).HasDirs K pt u :=
  h.sub (T := S.more e a) (fun _ k => k) hG.nxA (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ k => Nat.eq_zero_of_add_eq_zero_right k) (fun _ _ => rfl) fun _ _ => rfl

/-- new names for the vertices, at the same points -/
theorem HasDirs.ren (h : S.HasDirs K pt u) (hG : S.Glued) {p : D → U} {pt' : U → Pt}
    (hp : ∀ x ∈ S.A, pt' (p x) = pt (S.org x)) : (S.ren p).HasDirs K pt' u :=
  h.sub (T := S.ren p) (fun _ k => k) hG.nxA (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ k => k) hp fun _ _ => rfl

end Table

section TableD
variable {D V : Type} [DecidableEq D] {S T : Reg D V} {K : ℕ → Pt} {pt : V → Pt} {u : D → ℕ × ℕ} {x y s d : D}
  {v : V} {ln : V → ℕ} {o : ℕ} {r : Rule V}

/-- **Convex or not: one question about the two walls of a vertex.** `x` is the wall that starts at `v`, `y` the
wall that ends there. -/
theorem HasDirs.tot_lt (h : S.HasDirs K pt u) (hP : S.Piece ln o) (hE : S.Exact) (hx : S.Wall x)
    (ex : S.org x = v) (hy : S.Wall y) (ey : S.dst y = v) : S.tot v < 1 ↔ Ask K (u x) (rev (u y)) :=
  ((h.dirs hP.toGlued).tot_lt hP hE hx ex hy ey).trans ask_rev_iff.symm

theorem HasDirs.tot_angle (h : S.HasDirs K pt u) (hP : S.Piece ln o) (hE : S.Exact) (hx : S.Wall x)
    (ex : S.org x = v) (hy : S.Wall y) (ey : S.dst y = v) (h1 : S.tot v < 1) :
    S.tot v = angle K (u x) (rev (u y)) := by
  rw [angle_rev]
  exact (h.dirs hP.toGlued).tot_gap hP hE hx ex hy ey h1

/-- a complex in the plane has the directions of its sides -/
theorem _root_.Corners.Room.Placed.hasDirs {Q : Set Pt} (h : Room.Placed pt S Q) (hG : S.Glued)
    (hu : ∀ x ∈ S.A, K (u x).1 = pt (S.org x) ∧ K (u x).2 = pt (S.dst x)) : S.HasDirs K pt u :=
  .start hG hu h.pos h.angle

/-! ### The mirror image -/

/-- **The mirror image exchanges left and right**: it has the reversed directions, for the mirrored corners. The
question about mirrored corners is the old one asked the other way around (`Dir.ask_mir`). -/
theorem HasDirs.mir (h : S.HasDirs K pt u) (hG : S.Glued) :
    S.mir.HasDirs (mirP ∘ K) (mirP ∘ pt) fun x => rev (u x) where
  left x hx := by
    have hx : x ∈ S.A := hx
    have k := h.left _ (hG.pvA hx)
    rw [hG.nx_pv hx] at k
    rw [mir_nx hG hx, ask_mir, ask_rev]
    unfold Ask at *
    simp only [rev]
    linarith
  ang x hx := by
    have hx : x ∈ S.A := hx
    rw [mir_ang hG hx, h.ang _ (hG.nxA x hx), hG.pv_nx hx, mir_pv hG hx, angle_mir, rev_rev]
  real x hx h0 := by
    have hx : x ∈ S.A := hx
    obtain ⟨h1, h2⟩ := h.real x hx h0
    rw [mir_org hG hx, mir_dst hG hx]
    exact ⟨congrArg mirP h2, congrArg mirP h1⟩

/-- back from the mirror -/
theorem HasDirs.of_mir (h : S.mir.HasDirs K pt u) (hM : S.mir.Glued) :
    S.HasDirs (mirP ∘ K) (mirP ∘ pt) fun x => rev (u x) := by
  have k := h.mir hM
  rwa [mir_mir] at k

/-! ### Flips -/

/-- the directions after the flip of `s`: the two darts of the link get the directions `w → z` and `z → w`, where
`z` is the start of `pv s` and `w` the start of `pv (lk s)`; all others keep theirs -/
def turnU (S : Reg D V) (r : Rule V) (u : D → ℕ × ℕ) (s x : D) : ℕ × ℕ :=
  if x = S.s1 r s then ((u (S.pv (S.lk s))).1, (u (S.pv s)).1) else
  if x = S.s2 r s then ((u (S.pv s)).1, (u (S.pv (S.lk s))).1) else u x

/-- the six sides of two triangles without demands, in the plane -/
theorem HasDirs.six (h : S.HasDirs K pt u) (hG : S.Glued) (hl : S.Link s) (hf : ¬ S.Front s)
    (hf' : ¬ S.Front (S.lk s)) :
    dirv K (u s) = vec (pt (S.org s)) (pt (S.dst s)) ∧
    dirv K (u (S.nx s)) = vec (pt (S.dst s)) (pt (S.org (S.pv s))) ∧
    dirv K (u (S.pv s)) = vec (pt (S.org (S.pv s))) (pt (S.org s)) ∧
    dirv K (u (S.lk s)) = vec (pt (S.dst s)) (pt (S.org s)) ∧
    dirv K (u (S.nx (S.lk s))) = vec (pt (S.org s)) (pt (S.org (S.pv (S.lk s)))) ∧
    dirv K (u (S.pv (S.lk s))) = vec (pt (S.org (S.pv (S.lk s)))) (pt (S.dst s)) := by
  have d0 : ∀ {x}, ¬ S.Front x → ∀ y ∈ S.tri x, S.dm y = 0 := fun hx y hy =>
    Nat.eq_zero_of_not_pos fun k => hx ⟨y, hy, k⟩
  have hA := hl.1
  have hB := hl.2.1
  refine ⟨h.dirv_eq hA (d0 hf _ mem_tri_self), h.dirv_eq (hG.nxA _ hA) (d0 hf _ nx_mem_tri), ?_, ?_, ?_, ?_⟩
  · rw [h.dirv_eq (hG.pvA hA) (d0 hf _ pv_mem_tri), hG.dst_pv hA]
  · rw [h.dirv_eq hB (d0 hf' _ mem_tri_self), hG.ends s hl, hG.dst_lk hl]
  · rw [h.dirv_eq (hG.nxA _ hB) (d0 hf' _ nx_mem_tri)]
    have e : S.org (S.nx (S.lk s)) = S.org s := hG.dst_lk hl
    rw [e]; rfl
  · rw [h.dirv_eq (hG.pvA hB) (d0 hf' _ pv_mem_tri), hG.dst_pv hB, hG.ends s hl]

/-- a flip keeps the directions, if the rule gives the angle between the side `z → x` and the new link `z → w` -/
theorem HasDirs.flip_of (h : S.HasDirs K pt u) (hG : S.Glued) (hs : S.Flp s) (hf : ¬ S.Front s)
    (hf' : ¬ S.Front (S.lk s))
    (hz : S.gz r s = gap (vec (pt (S.org (S.pv s))) (pt (S.org s)))
      (vec (pt (S.org (S.pv s))) (pt (S.org (S.pv (S.lk s)))))) :
    (S.flip r s).HasDirs K pt (S.turnU r u s) := by
  have hW := h.dirs hG
  have H : S.Six s := hG.six hs.1 (hW.lk_not_tri hG hs.1)
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h.six hG hs.1 hf hf'
  have d1 : S.dm (S.pv s) = 0 := Nat.eq_zero_of_not_pos fun k => hf ⟨_, pv_mem_tri, k⟩
  have d2 : S.dm (S.pv (S.lk s)) = 0 := Nat.eq_zero_of_not_pos fun k => hf' ⟨_, pv_mem_tri, k⟩
  have p1 := (h.real _ H.bA d1).1
  have p2 := (h.real _ H.eA d2).1
  have k := hW.flip (r := r) hG hs (by rw [e1, e2, e3, vec_tri]) (by rw [e4, e5, e6, vec_tri])
    (by rw [hz, e3, e5, add_comm, vec_add])
  have eW : ∀ x, S.turnW r (fun z => dirv K (u z)) s x = dirv K (S.turnU r u s x) := by
    intro x
    unfold turnW turnU
    beta_reduce
    split_ifs with x1 x2
    · rw [e3, e5, dirv, p1, p2, add_comm, vec_add, ← vec_swap]
    · rw [e3, e5, dirv, p1, p2, add_comm, vec_add]
    · rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have := k.left x hx
    rwa [eW, eW] at this
  · have := k.ang x hx
    rwa [eW, eW, ← angle_rev] at this
  · have hx : x ∈ S.A := hx
    have h0 : S.dm x = 0 := h0
    by_cases x1 : x = S.s1 r s
    · rw [x1, flip_org_p H, flip_dst_p H, turnU, ite_eq_left rfl]
      exact ⟨p2, p1⟩
    · by_cases x2 : x = S.s2 r s
      · rw [x2, flip_org_q H, flip_dst_q H, turnU, ite_eq_right (H.pq r).symm, ite_eq_left rfl]
        exact ⟨p1, p2⟩
      · obtain ⟨y1, y2⟩ := ne_of_ne_s12 x1 x2
        rw [flip_org_out y1 y2, flip_dst_out hG H hx y1 y2, turnU, ite_eq_right x1, ite_eq_right x2]
        exact h.real x hx h0

/-- the quadrilateral of a flippable link in the plane, and the four angles beside the link -/
theorem HasDirs.quad (h : S.HasDirs K pt u) (hG : S.Glued) (hs : S.Flp s) (hf : ¬ S.Front s)
    (hf' : ¬ S.Front (S.lk s)) :
    Room.Fits pt (S.org s) (S.dst s) (S.org (S.pv s)) (S.org (S.pv (S.lk s)))
      (S.ang s) (S.ang (S.nx s)) (S.ang (S.nx (S.lk s))) (S.ang (S.lk s)) := by
  have hW := h.dirs hG
  obtain ⟨hl, hx, hy⟩ := (hW.flp_iff hG).1 hs
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h.six hG hl hf hf'
  have hA := hl.1
  have hB := hl.2.1
  have l1 := hW.left s hA
  have l2 := hW.left _ hB
  have a1 := hW.ang s hA
  have a2 := hW.ang _ (hG.nxA _ hA)
  have a3 := hW.ang _ (hG.nxA _ hB)
  have a4 := hW.ang _ hB
  rw [hG.pv_nx hA] at a2
  rw [hG.pv_nx hB] at a3
  simp only [e1, e2, e3, e4, e5, e6, ← vec_swap] at hx hy l1 l2 a1 a2 a3 a4
  refine ⟨⟨?_, ?_, hx, hy⟩, a1, a2, a3, a4⟩
  · simp only [cross, vec, ccw] at *; linarith
  · simp only [cross, vec, ccw] at *; linarith

/-- a fair rule gives the angle between the side `z → x` and the new link `z → w` -/
theorem HasDirs.gz_eq (h : S.HasDirs K pt u) (hG : S.Glued) (hr : Fair r pt) (hs : S.Flp s) (hf : ¬ S.Front s)
    (hf' : ¬ S.Front (S.lk s)) :
    S.gz r s = gap (vec (pt (S.org (S.pv s))) (pt (S.org s)))
      (vec (pt (S.org (S.pv s))) (pt (S.org (S.pv (S.lk s))))) := by
  have F := h.quad hG hs hf hf'
  rcases hr with rfl | rfl
  · exact ite_eq_left F
  · obtain ⟨⟨h1, h2, h3, h4⟩, a1, a2, a3, a4⟩ := F
    have F' : Room.Fits (mirP ∘ pt) (S.dst s) (S.org s) (S.org (S.pv s)) (S.org (S.pv (S.lk s)))
        (S.ang (S.nx s)) (S.ang s) (S.ang (S.lk s)) (S.ang (S.nx (S.lk s))) := by
      simp only [Room.Fits, Function.comp_apply, ccw_mirP, angl_mirP]
      refine ⟨⟨?_, ?_, h4, h3⟩, a2, a1, a4, a3⟩
      · simp only [ccw] at *; linarith
      · simp only [ccw] at *; linarith
    have e : S.gz (Room.trueRule (mirP ∘ pt)).mir s = 1 - S.ang s - S.ang (S.nx s) -
        angl ((mirP ∘ pt) (S.org (S.pv s))) ((mirP ∘ pt) (S.dst s)) ((mirP ∘ pt) (S.org (S.pv (S.lk s)))) / π :=
      congrArg (fun t => 1 - S.ang s - S.ang (S.nx s) - t) (ite_eq_left F')
    rw [e, Function.comp_apply, Function.comp_apply, Function.comp_apply, angl_mirP, a1, a2, gap_vec]
    have s1 := angl_sum h1
    have s2 := Room.split_z h1 h2 h3 h4
    have hp := pi_pos
    field_simp
    linarith

/-- **An allowed flip keeps the directions**: only the two darts of the link get new ones -/
theorem HasDirs.flip (h : S.HasDirs K pt u) (hG : S.Glued) (hr : Fair r pt) (hs : S.Flp s) (hx : S.Free d s) :
    (S.flip r s).HasDirs K pt (S.turnU r u s) := by
  have f1 := (hx s (Or.inl rfl)).2.1
  have f2 := (hx _ (Or.inr rfl)).2.1
  exact h.flip_of hG hs f1 f2 (h.gz_eq hG hr hs f1 f2)

/-- **After allowed flips there are directions again**, and loaded walls keep theirs -/
theorem HasDirs.reach (h : S.HasDirs K pt u) (hG : S.Glued) (hr : Fair r pt) (R : Reach r d S T) :
    T.Glued ∧ ∃ u', T.HasDirs K pt u' ∧ ∀ x ∈ S.A, 0 < S.dm x → u' x = u x := by
  induction R with
  | refl => exact ⟨hG, u, h, fun _ _ _ => rfl⟩
  | @step T s R hs hx ih =>
    obtain ⟨gT, u', h', e⟩ := ih
    have hn := (h'.dirs gT).lk_not_tri gT hs.1
    refine ⟨gT.flip hs.1 hn, _, h'.flip gT hr hs hx, fun x hxA h0 => ?_⟩
    have H : T.Six s := gT.six hs.1 hn
    rw [← R.A] at hxA
    have h0' : 0 < T.dm x := by rw [R.dm]; exact h0
    have hw : ¬ T.Link x := gT.dmW x hxA h0'
    obtain ⟨y1, y2⟩ := H.wall_ne ⟨hxA, hw⟩
    rw [turnU, ite_eq_right (ne_s1 y1 y2 r), ite_eq_right (ne_s2 y1 y2 r)]
    exact e x (by rw [← R.A]; exact hxA) h0

end TableD

end Reg
end Corners
