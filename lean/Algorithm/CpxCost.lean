module

public import Algorithm.Cpx

/-!
# The cost of a question: only numbers

Not needed to read the final theorem.  The number of all questions below a question `(S, d)`, itself
included, is at most `|A| ^ 3 + rank`, and `rank ≤ |A| + 4` (`rank_le`).  So a question that is asked, with
`y ≥ 3` darts, costs at most `y ^ 3 + 3 * y` (`cost_child`).  `cost_link`, `cost_cut`, `cost_small`, `cost_big`
are the inequalities for the steps that ask smaller questions.
-/

@[expose] public section

namespace Algorithm

/-! ### 1. Inequalities between numbers -/

/-- the step with one link: two parts with `b` and `c` darts -/
theorem cost_link {b c : ℕ} (hb : 3 ≤ b) (hc : 3 ≤ c) :
    (b ^ 3 + 3 * b) + (c ^ 3 + 3 * c) + 1 ≤ (b + c) ^ 3 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hc
  ring_nf
  nlinarith [Nat.zero_le (b * c), Nat.zero_le (b ^ 2 * c), Nat.zero_le (b * c ^ 2), Nat.zero_le (b ^ 2),
    Nat.zero_le (c ^ 2)]

/-- the sum of the costs is at most the cost of the sum -/
theorem sum_cubes (l : List ℕ) : (l.map fun y => y ^ 3 + 3 * y).sum ≤ l.sum ^ 3 + 3 * l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons]
    have h : (a + l.sum) ^ 3 = a ^ 3 + 3 * (a ^ 2 * l.sum) + 3 * (a * l.sum ^ 2) + l.sum ^ 3 := by ring
    have h1 := Nat.zero_le (a ^ 2 * l.sum)
    have h2 := Nat.zero_le (a * l.sum ^ 2)
    omega

/-- the cut step: the components have at most `f - 3` darts together -/
theorem cost_cut {f : ℕ} (l : List ℕ) (h : l.sum + 3 ≤ f) :
    (l.map fun y => y ^ 3 + 3 * y).sum + 1 ≤ f ^ 3 := by
  have h1 := sum_cubes l
  have h2 := Nat.pow_le_pow_left h 3
  generalize l.sum = s at h1 h2
  have h3 : (s + 3) ^ 3 = s ^ 3 + 9 * s ^ 2 + 27 * s + 27 := by ring
  have h4 := Nat.zero_le (s ^ 2)
  omega

/-- the replacement of a small fragment with `a` darts; the rest has `r` darts -/
theorem cost_small {a r : ℕ} (h6 : 6 ≤ a) (h : a ≤ r) :
    2 * (a ^ 3 + 3 * a) + ((r + 3) ^ 3 + 3 * (r + 3)) + 1 ≤ (a + r) ^ 3 + 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h6
  ring_nf
  nlinarith [Nat.zero_le (a * r), Nat.zero_le (a ^ 2 * r), Nat.zero_le (a * r ^ 2), Nat.zero_le (a ^ 2),
    Nat.zero_le (r ^ 2), Nat.zero_le (a ^ 3), Nat.zero_le (r ^ 3)]

/-- the replacement of a big fragment with `a` darts; the rest has `b` darts, without the triangles beside the
fragment at most `b - 3` -/
theorem cost_big {a b c : ℕ} (h3 : c + 3 ≤ b) (h : b + 1 ≤ a) :
    ((b + 3) ^ 3 + 3 * (b + 3)) + (a ^ 3 + 3 * a) + (c ^ 3 + 3 * c) + 1 ≤ (a + b) ^ 3 + 2 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  ring_nf
  nlinarith [Nat.zero_le (a * b), Nat.zero_le (a ^ 2 * b), Nat.zero_le (a * b ^ 2), Nat.zero_le (a ^ 2),
    Nat.zero_le (b ^ 2), Nat.zero_le (a ^ 3), Nat.zero_le (b ^ 3), Nat.zero_le (a * c), Nat.zero_le (b * c),
    Nat.zero_le (a ^ 2 * c), Nat.zero_le (a * c ^ 2), Nat.zero_le (b ^ 2 * c), Nat.zero_le (b * c ^ 2),
    Nat.zero_le (c ^ 2), Nat.zero_le (c ^ 3), Nat.zero_le (a * b * c)]

/-! ### 2. The rank -/

namespace Cpx

variable {I : Input} {S : Cpx} {d x : ℕ}

theorem grow_length (L : List ℕ) : (S.grow L).length ≤ S.A.length := List.length_filter_le _ _

/-- a component has at most all darts -/
theorem comp_length (hx : S.A ≠ []) : (S.comp x).length ≤ S.A.length := by
  unfold comp
  obtain ⟨m, hm⟩ : ∃ m, S.A.length = m + 1 :=
    ⟨S.A.length - 1, by have := List.length_pos_iff.2 hx; omega⟩
  conv_lhs => rw [hm]
  rw [Function.iterate_succ_apply']
  exact S.grow_length _

/-- a fragment has at most all darts -/
theorem part_length {y : ℕ} (hx : S.A ≠ []) : (S.part x y).length ≤ S.A.length :=
  comp_length (S := (S.unlink x).unlink y) hx

theorem least_le_length : S.least I d ≤ S.A.length + 1 := by
  unfold least
  cases h : (((S.sides I d).filter fun q => decide (q.1.length ≠ 3)).map fun q => q.1.length).min? with
  | none => simp
  | some m =>
    have h1 := List.min?_mem h
    obtain ⟨q, h2, rfl⟩ := List.mem_map.1 h1
    have h3 := (List.mem_filter.1 h2).1
    unfold sides at h3
    obtain ⟨x, h4, h5⟩ := List.mem_flatMap.1 h3
    obtain ⟨y, h6, h7⟩ := List.mem_flatMap.1 h5
    obtain ⟨j, h8, rfl⟩ := List.mem_map.1 h7
    exact (S.part_length (List.ne_nil_of_mem h4)).trans (Nat.le_succ _)

/-- **The rank is small** -/
theorem rank_le : S.rank I d ≤ S.A.length + 4 := by
  have h := S.least_le_length (I := I) (d := d)
  unfold rank
  split_ifs <;> omega

/-- **The cost of a question with at least three darts** -/
theorem cost_child (h3 : 3 ≤ S.A.length) : S.A.length ^ 3 + S.rank I d ≤ S.A.length ^ 3 + 3 * S.A.length := by
  have := S.rank_le (I := I) (d := d)
  omega

end Cpx

end Algorithm
