module

public import Algorithm.CpxPoly
public import Algorithm.CpxMove

/-!
# What the recursion promises

Not needed to read the final theorem.  `solveCpx_spec`: for a complex in the plane (`Fresh`) the numbers in
`solveCpx (inputOf z K) S d` are different corners, and they are an answer for the complex and the root `d`.

Every question ends with a right answer (`Cpx.ends`), the number of questions below a question is at most its
cost (`Cpx.rank_le`), and all questions and answers are small (`Cpx.ok_size`, `Cpx.spec_size`).  So `solve_right`
applies to the first question, `S` with exact names (`Cpx.new_fine`), and `Cpx.child_right` leads back to the
names of `S`.
-/

@[expose] public section

namespace Algorithm

open Corners Corners.Dir

variable {z : List ℕ} {K : List Pt} {S : Cpx} {d : ℕ} {g : ℕ → ℝ}

/-- at the start the directions fit: every side runs from its start to its end -/
theorem Fresh.fine (h : Fresh K S d g) : S.Fine K g fun v => K.getD v (0, 0) where
  nodup := h.nodup
  lt := h.lt
  low x hx := by
    rw [h.dir x hx]
    exact ⟨h.names x hx, h.names _ (Cpx.mem_A.1 (h.ok.glued.nxA x (Cpx.mem_A.2 hx)))⟩
  ok := h.ok
  dirs := by
    have e : S.tb K = fun c => K.getD c (0, 0) := by
      unfold Cpx.tb
      rw [h.o]
      exact ite_eq_right Bool.false_ne_true
    rw [e]
    refine Reg.HasDirs.start h.ok.glued (fun x hx => ?_) (fun x hx => h.pos x (Cpx.mem_A.1 hx))
      fun x hx => h.g x (Cpx.mem_A.1 hx)
    rw [h.dir x (Cpx.mem_A.1 hx)]
    exact ⟨rfl, rfl⟩

namespace Cpx

/-- all numbers of a complex are at most twice its size -/
theorem size_small {T : Cpx} (hT : T.Tab) : T.Small (2 * size T) := by
  have h1 := size_eq T
  have h2 := length_lt_size T.A
  have h3 := length_lt_size T.T
  have hrow : ∀ {x}, x < T.T.length → size (T.row x) ≤ size T := by
    intro x hx
    have e : T.row x = T.T[x] := List.getD_eq_getElem _ _ hx
    have := size_le_of_mem (List.getElem_mem hx)
    rw [e]
    omega
  have hs : ∀ r : Row, size r =
      r.1 + r.2.1 + r.2.2.1 + r.2.2.2.1.1 + r.2.2.2.1.2 + r.2.2.2.2.1 + r.2.2.2.2.2 + 13 := by
    rintro ⟨a, b, c, ⟨d, e⟩, f, g⟩
    simp only [size_pair, size_nat]
    omega
  refine ⟨by omega, fun x hx => ?_, fun x hx => ?_⟩
  · unfold n l v u e a
    by_cases h : x < T.T.length
    · have h4 := hrow h
      rw [hs] at h4
      omega
    · rw [row_out (not_lt.1 h)]
      exact ⟨hx, hx, hx, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · have h4 := hrow (hT.lt x hx)
    rw [hs] at h4
    unfold e a
    omega

end Cpx

/-- **The answer of the recursion is right**: different numbers of corners, and an answer for the complex. -/
theorem solveCpx_spec (h : Fresh K S d g) :
    (solveCpx (inputOf z K) S d).Nodup ∧ (∀ v ∈ solveCpx (inputOf z K) S d, v < K.length) ∧
      (S.reg g).Ans (Room.trueRule fun v => K.getD v (0, 0)) d (solveCpx (inputOf z K) S d).toFinset := by
  have hf := h.fine
  obtain ⟨f1, f2, f3, f4, -⟩ := Cpx.new_fine hf
  have hO : Cpx.Ok K (2 * size S.new) (S.new, d) :=
    ⟨⟨_, _, f1⟩, f2, by rw [f4]; exact h.root, f3, Cpx.size_small f1.toTab⟩
  have key : Cpx.Spec K (S.new, d) (solve (Cpx.step (inputOf z K)) (S.A.length ^ 3 + S.A.length + 4)
      (10 * (2 * size S.new + 2) ^ 2) (S.new, d) []) := by
    refine solve_right (Cpx.Ok K (2 * size S.new)) (Cpx.Spec K) (Cpx.cost (inputOf z K)) (fun q hq => ?_)
      (fun q hq => Cpx.ok_size hq) (fun q G hq hG => Cpx.spec_size hq hG) (fun q hq => Cpx.ends hq) hO ?_ []
    · have h1 : 1 ≤ q.1.A.length := by have := hq.three; omega
      exact (Nat.one_le_pow _ _ h1).trans (Nat.le_add_right _ _)
    · have h1 := S.new.rank_le (I := inputOf z K) (d := d)
      rw [f4] at h1
      show S.new.A.length ^ 3 + S.new.rank (inputOf z K) d ≤ _
      rw [f4]
      omega
  obtain ⟨h1, h2⟩ := Cpx.child_right hf key
  have hr : S.rule (fun v => K.getD v (0, 0)) = Room.trueRule fun v => K.getD v (0, 0) := by
    unfold Cpx.rule
    rw [h.o]
    exact ite_eq_right Bool.false_ne_true
  rw [hr] at h1
  refine ⟨List.nodup_dedup _, fun v hv => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := h2 v (List.mem_dedup.1 hv)
    exact h.names x hx
  · unfold solveCpx
    rwa [List.toFinset_dedup]

end Algorithm
