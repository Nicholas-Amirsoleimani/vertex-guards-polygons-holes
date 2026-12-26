module

public import Algorithm.Ways
public import Algorithm.Below

/-!
# The directions are right

Not needed to read the final theorem.  `keep_num`: the test finds the polygons that already run with the
region on their left.  `ways_ok` is all that the next files need: directed polygons `O` with the properties
of `IsRegion.exists_tiling`, and `sgL` is the table of their next corners.
-/

@[expose] public section

open Filter Topology

namespace Algorithm

open Corners

variable {h : ℕ} {C : Fin (h + 1) → Polygon}

theorem bnot_iff {b : Bool} {q : Prop} (h : b = true ↔ q) : (!b) = true ↔ ¬ q := by
  rw [← h, Bool.not_eq_true', Bool.not_eq_true]

theorem lX_num (a b : Cor C) : lX (input C) (num a) (num b) = true ↔ (pt C a).1 < (pt C b).1 :=
  num_ok.lX_iff a b

theorem tn_num (a b c d : Cor C) : tn (input C) (num a) (num b) (num c) (num d) = true ↔
    ToLeft (pt C a) (pt C b) (pt C c) (pt C d) := num_ok.tn_iff a b c d

theorem length_nxt : (nxtL (input C).1).length = (corners C).length := by
  rw [length_nxtL, sum_input, length_corners]

section
variable (hd : ∀ i j, i ≠ j → Disjoint (C i).carrier (C j).carrier)

theorem lo_num (v : Cor C) :
    lo (input C) (nxtL (input C).1) (num v) = num ((loops0 hd).lf v) := by
  unfold lo Loops.lf
  rw [nxt_num hd v, apply_ite num]
  exact if_congr (lX_num _ _) rfl rfl

theorem hi_num (v : Cor C) :
    hi (input C) (nxtL (input C).1) (num v) = num ((loops0 hd).rg v) := by
  unfold hi Loops.rg
  rw [nxt_num hd v, apply_ite num]
  exact if_congr (lX_num _ _) rfl rfl

theorem slant_num (v : Cor C) : slant (input C) (nxtL (input C).1) (num v) = true ↔
    ((loops0 hd).p v).1 ≠ ((loops0 hd).p ((loops0 hd).σ v)).1 := by
  unfold slant
  rw [nxt_num hd v, Bool.or_eq_true, lX_num, lX_num]
  exact lt_or_lt_iff_ne

theorem under_num (e g : Cor C) :
    under (input C) (nxtL (input C).1) (num e) (num g) = true ↔ (loops0 hd).Und e g := by
  have e0 : decide (num g = num e) = true ↔ g = e := by
    rw [decide_eq_true_iff]; exact num_ok.inj.eq_iff
  unfold under Loops.Und
  simp only [lo_num hd, hi_num hd, Bool.and_eq_true, Bool.or_eq_true, and_assoc, or_assoc]
  exact and_congr (lX_num _ _) (and_congr (bnot_iff (lX_num _ _)) (and_congr (lX_num _ _)
    (or_congr e0 (or_congr (tn_num _ _ _ _)
      (and_congr (bnot_iff (tn_num _ _ _ _)) (tn_num _ _ _ _))))))

open Classical in
theorem above_num (e : Cor C) : above (input C) (nxtL (input C).1) (num e) = true ↔
    (Finset.univ.filter ((loops0 hd).Und e)).card % 2 = 1 := by
  unfold above
  rw [decide_eq_true_iff, length_nxt, num_ok.length_filter _ _ fun g => under_num hd e g]

open Classical in
/-- `keep` finds the polygons that keep their direction. -/
theorem keep_num {s : Cor C → Bool} (hs : ∀ v, s ((loops0 hd).σ v) = s v)
    (h : ∀ e, ((loops0 hd).p e).1 ≠ ((loops0 hd).p ((loops0 hd).σ e)).1 →
      (((Finset.univ.filter ((loops0 hd).Und e)).card % 2 = 1 ↔
        ((loops0 hd).p e).1 < ((loops0 hd).p ((loops0 hd).σ e)).1) ↔ s e = true)) (v : Cor C) :
    keep (input C) (nxtL (input C).1) (polL (input C).1) v.1 = s v := by
  unfold keep
  cases hf : (List.range (nxtL (input C).1).length).find? fun e =>
      decide (gt (polL (input C).1) e = v.1) && slant (input C) (nxtL (input C).1) e with
  | none =>
    exfalso
    obtain ⟨j, hj⟩ := (C v.1).exists_slant
    refine List.find?_eq_none.1 hf (num (⟨v.1, j⟩ : Cor C))
      (List.mem_range.2 (by rw [length_nxt]; exact num_ok.lt _)) ?_
    rw [Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨pol_num _, (slant_num hd _).2 hj⟩
  | some k =>
    obtain ⟨e, rfl⟩ := num_ok.surj k (by
      rw [← length_nxt]; exact List.mem_range.1 (List.mem_of_find?_eq_some hf))
    have h1 := List.find?_some hf
    rw [Bool.and_eq_true, decide_eq_true_iff, pol_num] at h1
    have h2 : s e = s v := loops0_same hd s hs e v (Fin.ext h1.1)
    change (above (input C) (nxtL (input C).1) (num e) ==
      lX (input C) (num e) (gt (nxtL (input C).1) (num e))) = s v
    rw [nxt_num hd, ← h2, Bool.eq_iff_iff, beq_iff_eq, Bool.eq_iff_iff, above_num hd, lX_num]
    exact h e ((slant_num hd e).1 h1.2)

/-- The table of the next corner, with the region on the left. -/
theorem sgL_num {s : Cor C → Bool} (hs : ∀ v, s ((loops0 hd).σ v) = s v)
    (h : ∀ v : Cor C, keep (input C) (nxtL (input C).1) (polL (input C).1) v.1 = s v) (v : Cor C) :
    gt (sgL (input C)) (num v) = num (((loops0 hd).turn s hs).σ v) := by
  have h1 : num v < (nxtL (input C).1).length := by rw [length_nxt]; exact num_ok.lt v
  have h2 : (v.1 : ℕ) < (input C).1.length := by rw [length_input_fst]; exact v.1.2
  unfold sgL
  simp only
  rw [gt_table _ h1, pol_num, gt_table _ h2, h, Loops.turn_σ, nxt_num hd, prv_num hd]
  cases s v <;> simp

end

/-- **The polygons with the region on their left, and `sgL` is the table of their next corners.** -/
theorem ways_ok {P : Set Pt} (hR : IsRegion C P) : ∃ O : Loops (Cor C), O.p = pt C ∧
    (∀ v, (O.σ v).1 = v.1) ∧ O.Same (fun u v => u.1 = v.1) ∧
    (∀ᶠ x in Al, (x ∈ P → wind O.p (ind (O.W Finset.univ)) x = 1) ∧
      (x ∉ P → wind O.p (ind (O.W Finset.univ)) x = 0)) ∧
    Rim O.p (O.W Finset.univ) ∧ ∀ v, gt (sgL (input C)) (num v) = num (O.σ v) := by
  classical
  have hf : frontier P = (loops0 hR.disjoint).tr := by rw [loops0_tr, hR.boundary]
  obtain ⟨s, hs, hl⟩ := (loops0 hR.disjoint).exists_turn hR.regular hf
  have hw := ((loops0 hR.disjoint).turn s hs).region_wind (by rw [Loops.turn_tr, hf]) hl hR.compact
  refine ⟨(loops0 hR.disjoint).turn s hs, rfl, turn_fst _ s hs,
    Loops.turn_same _ s hs (loops0_same _), hw, Loops.rim _ (hw.mono fun x hx => ?_), ?_⟩
  · by_cases hxP : x ∈ P
    · exact .inr (hx.1 hxP)
    · exact .inl (hx.2 hxP)
  · exact sgL_num hR.disjoint hs (keep_num hR.disjoint hs fun e he => by
      convert (loops0 hR.disjoint).side_iff hl hw he)

end Algorithm
