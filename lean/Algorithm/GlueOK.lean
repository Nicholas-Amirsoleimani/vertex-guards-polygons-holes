module

public import Algorithm.Glue
public import Algorithm.CpxReg
public import Algorithm.EarsOK
public import Algorithm.Carry
public import Plane.Room

/-!
# The complexes are the pieces of the triangulation

Not needed to read the final theorem.  `Tab`: side number `z` is the side `φ z` of the tiling, and the tables
are right (`tab_ok`).  `part` finds the connected piece of a side (`part_ok`), the roots stand for the pieces,
each once (`roots_sum`).  So every complex in `starts` is a piece of the region (`carry_ok`), and it is a
fresh complex (`fresh_ok`).
-/

@[expose] public section

open Real

namespace Algorithm

open Corners

/-! ## The tables -/

/-- The sides of the triangles are numbered: side number `z < N` is `φ z`, and the tables fit. -/
structure Tab {V : Type} [Fintype V] [DecidableEq V] {p : V → Pt} {W : Finset (V × V)} (T : Tiling p W)
    (c : V → ℕ) (φ : ℕ → V × V) (N : ℕ) (U : List (ℕ × ℕ)) (nx lk : List ℕ) : Prop where
  lU : U.length = N
  lnx : nx.length = N
  llk : lk.length = N
  mem : ∀ z < N, φ z ∈ T.D
  inj : ∀ y < N, ∀ z < N, φ y = φ z → y = z
  surj : ∀ d ∈ T.D, ∃ z < N, φ z = d
  u : ∀ z < N, U.getD z (0, 0) = (c (φ z).1, c (φ z).2)
  nxlt : ∀ z < N, gi nx z < N
  nxs : ∀ z < N, φ (gi nx z) = T.rho (φ z)
  lklt : ∀ z < N, gi lk z < N
  lks : ∀ z < N, (φ z).swap ∈ T.D → φ (gi lk z) = (φ z).swap
  lk0 : ∀ z < N, (φ z).swap ∉ T.D → gi lk z = z

section
variable {V : Type} [Fintype V] [DecidableEq V] {p : V → Pt} {W : Finset (V × V)} {T : Tiling p W}
  {c : V → ℕ}

/-- **The tables of the list of the triangles are right.** -/
theorem tab_ok {L : List (V × V × V)} (hT : IsT T L) (hc : Function.Injective c) (e0 : V × V) :
    Tab T c (fun z => (L.flatMap sd).getD z e0) (3 * L.length) (dU (L.map (tc c)))
      (dN (L.map (tc c)).length) (dL (dU (L.map (tc c)))) := by
  have hF : (L.flatMap sd).length = 3 * L.length := length_flatMap' sd L fun _ _ => rfl
  have eU : dU (L.map (tc c)) = (L.flatMap sd).map fun d => (c d.1, c d.2) := by
    rw [dU, List.flatMap_map, List.map_flatMap]; rfl
  have lU : (dU (L.map (tc c))).length = 3 * L.length := by rw [eU, List.length_map, hF]
  have lN : (dN (L.map (tc c)).length).length = 3 * L.length := by
    have := length_flatMap' (fun i => [3 * i + 1, 3 * i + 2, 3 * i]) (m := 3)
      (List.range (L.map (tc c)).length) fun _ _ => rfl
    rw [List.length_range, List.length_map] at this
    rw [dN, List.length_map]; exact this
  -- side number `z` is the entry `z`
  have get : ∀ z (hz : z < 3 * L.length), (L.flatMap sd).getD z e0 =
      (L.flatMap sd)[z]'(by rw [hF]; exact hz) := fun z hz => List.getD_eq_getElem _ _ _
  have hmem : ∀ z < 3 * L.length, (L.flatMap sd).getD z e0 ∈ T.D := fun z hz => by
    rw [get z hz]; exact (hT.mem _).1 (List.getElem_mem _)
  have hinj : ∀ y < 3 * L.length, ∀ z < 3 * L.length,
      (L.flatMap sd).getD y e0 = (L.flatMap sd).getD z e0 → y = z := fun y hy z hz e => by
    rw [get y hy, get z hz] at e; exact (List.Nodup.getElem_inj_iff hT.nodup).1 e
  have hsurj : ∀ d ∈ T.D, ∃ z < 3 * L.length, (L.flatMap sd).getD z e0 = d := fun d hd => by
    obtain ⟨z, hz, e⟩ := List.mem_iff_getElem.1 ((hT.mem d).2 hd)
    rw [hF] at hz
    exact ⟨z, hz, by rw [get z hz]; exact e⟩
  have hu : ∀ z < 3 * L.length, (dU (L.map (tc c))).getD z (0, 0) =
      (c ((L.flatMap sd).getD z e0).1, c ((L.flatMap sd).getD z e0).2) := fun z hz => by
    rw [List.getD_eq_getElem _ _ (by rw [lU]; exact hz), get z hz]
    simp only [eU, List.getElem_map]
  -- the three sides of triangle `i`
  have split : ∀ z < 3 * L.length, ∃ i, i < L.length ∧ (z = 3 * i ∨ z = 3 * i + 1 ∨ z = 3 * i + 2) :=
    fun z hz => ⟨z / 3, by omega, by omega⟩
  have ent : ∀ i (hi : i < L.length), (L.flatMap sd).getD (3 * i) e0 = (L[i].1, L[i].2.1) ∧
      (L.flatMap sd).getD (3 * i + 1) e0 = (L[i].2.1, L[i].2.2) ∧
      (L.flatMap sd).getD (3 * i + 2) e0 = (L[i].2.2, L[i].1) := by
    intro i hi
    have g : ∀ j < 3, (L.flatMap sd)[3 * i + j]? = (sd L[i])[j]? := fun j hj =>
      flatMap_get' sd L (fun _ _ => rfl) hi hj
    refine ⟨?_, ?_, ?_⟩ <;> rw [List.getD_eq_getElem?_getD]
    · have g0 := g 0 (by norm_num)
      rw [Nat.add_zero] at g0; rw [g0]; rfl
    · rw [g 1 (by norm_num)]; rfl
    · rw [g 2 (by norm_num)]; rfl
  have entN : ∀ i < L.length, gi (dN (L.map (tc c)).length) (3 * i) = 3 * i + 1 ∧
      gi (dN (L.map (tc c)).length) (3 * i + 1) = 3 * i + 2 ∧
      gi (dN (L.map (tc c)).length) (3 * i + 2) = 3 * i := by
    intro i hi
    have g : ∀ j < 3, (dN (L.map (tc c)).length)[3 * i + j]? = [3 * i + 1, 3 * i + 2, 3 * i][j]? := by
      intro j hj
      have := flatMap_get' (fun i => [3 * i + 1, 3 * i + 2, 3 * i]) (m := 3)
        (List.range (L.map (tc c)).length) (fun _ _ => rfl) (p := i) (by simpa using hi) hj
      rwa [List.getElem_range] at this
    refine ⟨?_, ?_, ?_⟩ <;> rw [gi, List.getD_eq_getElem?_getD]
    · have g0 := g 0 (by norm_num)
      rw [Nat.add_zero] at g0; rw [g0]; rfl
    · rw [g 1 (by norm_num)]; rfl
    · rw [g 2 (by norm_num)]; rfl
  -- the search for the other side
  have test : ∀ y < 3 * L.length, ∀ z < 3 * L.length, (decide ((dU (L.map (tc c))).getD y (0, 0) =
      (((dU (L.map (tc c))).getD z (0, 0)).2, ((dU (L.map (tc c))).getD z (0, 0)).1)) = true ↔
      (L.flatMap sd).getD y e0 = ((L.flatMap sd).getD z e0).swap) := by
    intro y hy z hz
    rw [decide_eq_true_iff, hu y hy, hu z hz]
    constructor
    · intro e; exact Prod.ext (hc (congrArg Prod.fst e)) (hc (congrArg Prod.snd e))
    · intro e; rw [e]; rfl
  have hlk : ∀ z < 3 * L.length, (∃ y < 3 * L.length, gi (dL (dU (L.map (tc c)))) z = y ∧
      (L.flatMap sd).getD y e0 = ((L.flatMap sd).getD z e0).swap) ∨
      (gi (dL (dU (L.map (tc c)))) z = z ∧ ((L.flatMap sd).getD z e0).swap ∉ T.D) := by
    intro z hz
    rw [dL, gi_table _ (by rw [lU]; exact hz), lU]
    cases hf : (List.range (3 * L.length)).find? fun y => decide ((dU (L.map (tc c))).getD y (0, 0) =
      (((dU (L.map (tc c))).getD z (0, 0)).2, ((dU (L.map (tc c))).getD z (0, 0)).1)) with
    | none =>
      refine .inr ⟨rfl, fun h => ?_⟩
      obtain ⟨y, hy, e⟩ := hsurj _ h
      exact List.find?_eq_none.1 hf y (List.mem_range.2 hy) ((test y hy z hz).2 e)
    | some y =>
      have hy := List.mem_range.1 (List.mem_of_find?_eq_some hf)
      have h1 := List.find?_some hf
      exact .inl ⟨y, hy, rfl, (test y hy z hz).1 h1⟩
  refine ⟨lU, lN, by rw [dL, List.length_map, List.length_range, lU], hmem, hinj, hsurj, hu,
    fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hs => ?_, fun z hz hs => ?_⟩
  · obtain ⟨i, hi, h⟩ := split z hz
    obtain ⟨b1, b2, b3⟩ := entN i hi
    rcases h with rfl | rfl | rfl
    · rw [b1]; omega
    · rw [b2]; omega
    · rw [b3]; omega
  · obtain ⟨i, hi, h⟩ := split z hz
    obtain ⟨b1, b2, b3⟩ := entN i hi
    obtain ⟨a1, a2, a3⟩ := ent i hi
    obtain ⟨c1, c2, c3⟩ := hT.th _ (List.getElem_mem hi)
    rcases h with rfl | rfl | rfl
    · simp only [b1, a1, a2]; exact Prod.ext rfl c1.symm
    · simp only [b2, a2, a3]; exact Prod.ext rfl c2.symm
    · simp only [b3, a3, a1]; exact Prod.ext rfl c3.symm
  · rcases hlk z hz with ⟨y, hy, e, _⟩ | ⟨e, _⟩
    · rw [e]; exact hy
    · rw [e]; exact hz
  · rcases hlk z hz with ⟨y, _, e, h⟩ | ⟨_, h⟩
    · rw [e]; exact h
    · exact absurd hs h
  · rcases hlk z hz with ⟨y, hy, _, h⟩ | ⟨e, _⟩
    · exact absurd (h ▸ hmem y hy) hs
    · exact e

end

/-! ## The connected parts -/

/-- If a set inside `U` can only grow in a round, nothing changes any more after `U.card` rounds. -/
theorem iter_closed {α : Type} [DecidableEq α] {U : Finset α} {g : Finset α → Finset α}
    (h1 : ∀ A, g A ⊆ U) (h2 : ∀ A ⊆ U, A ⊆ g A) {A : Finset α} (hA : A ⊆ U) :
    g (g^[U.card] A) = g^[U.card] A := by
  have h0 : ∀ k, g^[k] A ⊆ U := by
    intro k
    cases k with
    | zero => exact hA
    | succ k => rw [Function.iterate_succ_apply']; exact h1 _
  have key : ∀ k, k ≤ (g^[k] A).card ∨ g (g^[k] A) = g^[k] A := by
    intro k
    induction k with
    | zero => exact .inl (Nat.zero_le _)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : g (g^[k] A) = g^[k] A
      · right; rw [h, h]
      · left
        have h3 : k ≤ (g^[k] A).card := ih.resolve_right h
        have h4 := Finset.card_lt_card ((h2 _ (h0 k)).ssubset_of_ne (Ne.symm h))
        omega
  rcases key U.card with h | h
  · have h3 : g^[U.card] A = U := Finset.eq_of_subset_of_card_le (h0 _) h
    exact Finset.Subset.antisymm (by rw [h3]; exact h1 _) (h2 _ (h0 _))
  · exact h

/-- one round on sets of numbers -/
def growF (nx lk : List ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.range nx.length).filter fun b => b ∈ A ∨ ∃ a ∈ A, gi nx a = b ∨ gi lk a = b

/-- the set that belongs to a table -/
def stF (N : ℕ) (M : List ℕ) : Finset ℕ := (Finset.range N).filter fun b => gt M b = 1

theorem mem_stF {N b : ℕ} {M : List ℕ} : b ∈ stF N M ↔ b < N ∧ gt M b = 1 := by
  rw [stF, Finset.mem_filter, Finset.mem_range]

theorem stF_grow (nx lk M : List ℕ) :
    stF nx.length (grow nx lk M) = growF nx lk (stF nx.length M) := by
  ext b
  rw [mem_stF, growF, Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hb => ?_
  have h1 : ((List.range nx.length).any fun a =>
      decide (gt M a = 1) && (decide (gi nx a = b) || decide (gi lk a = b))) = true ↔
      ∃ a, (a < nx.length ∧ gt M a = 1) ∧ (gi nx a = b ∨ gi lk a = b) := by
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff,
      and_assoc]
  have h3 : (b ∈ stF nx.length M ∨ ∃ a ∈ stF nx.length M, gi nx a = b ∨ gi lk a = b) ↔
      gt M b = 1 ∨ ∃ a, (a < nx.length ∧ gt M a = 1) ∧ (gi nx a = b ∨ gi lk a = b) := by
    simp only [mem_stF, hb, true_and]
  rw [h3, grow, gt_table _ hb]
  split_ifs with h2 <;> rw [h1] at h2
  · exact iff_of_true rfl h2
  · exact iff_of_false (by simp) h2

theorem stF_iter (nx lk M : List ℕ) (k : ℕ) :
    stF nx.length ((grow nx lk)^[k] M) = (growF nx lk)^[k] (stF nx.length M) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', stF_grow, ih]

theorem stF_start {N d : ℕ} (hd : d < N) :
    stF N ((List.range N).map fun b => if b = d then 1 else 0) = {d} := by
  ext b
  simp only [stF, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hb, h⟩
    rw [gt_table _ hb] at h
    by_contra h2
    rw [ite_eq_right h2] at h
    exact zero_ne_one h
  · rintro rfl
    exact ⟨hd, by rw [gt_table _ hd, ite_eq_left rfl]⟩

theorem mem_part {nx lk : List ℕ} {d b : ℕ} (hd : d < nx.length) :
    b ∈ part nx lk d ↔ b ∈ (growF nx lk)^[nx.length] {d} := by
  rw [← stF_start hd, ← stF_iter, mem_stF, part, List.mem_filter, List.mem_range, decide_eq_true_iff]
  rfl

section
variable {V : Type} [Fintype V] [DecidableEq V] {O : Loops V} {J : Finset V} {T : Tiling O.p (O.W J)}
  {c : V → ℕ} {φ : ℕ → V × V} {N : ℕ} {U : List (ℕ × ℕ)} {nx lk : List ℕ} {d b : ℕ}

/-- **`part` finds the piece of a side.** -/
theorem part_ok (H : Tab T c φ N U nx lk) (hd : d < N) :
    b ∈ part nx lk d ↔ b < N ∧ φ b ∈ T.comp (φ d) := by
  obtain rfl := H.lnx
  rw [mem_part hd]
  have h0 : ∀ k, d ∈ (growF nx lk)^[k] {d} := by
    intro k
    induction k with
    | zero => exact Finset.mem_singleton_self d
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hd, .inl ih⟩
  constructor
  · have key : ∀ k b, b ∈ (growF nx lk)^[k] {d} → b < nx.length ∧ φ b ∈ T.comp (φ d) := by
      intro k
      induction k with
      | zero =>
        intro b hb
        obtain rfl := Finset.mem_singleton.1 hb
        exact ⟨hd, Tiling.self_comp (H.mem _ hd)⟩
      | succ k ih =>
        intro b hb
        rw [Function.iterate_succ_apply', growF, Finset.mem_filter, Finset.mem_range] at hb
        obtain ⟨hb, h1 | ⟨a, ha, h1⟩⟩ := hb
        · exact ih b h1
        obtain ⟨ha1, ha2⟩ := ih a ha
        refine ⟨hb, ?_⟩
        rcases h1 with rfl | rfl
        · rw [H.nxs a ha1]; exact (Tiling.part_comp T _).rho _ ha2
        · by_cases hs : (φ a).swap ∈ T.D
          · rw [H.lks a ha1 hs]; exact (Tiling.part_comp T _).lk _ ha2 hs
          · rw [H.lk0 a ha1 hs]; exact ha2
    exact key _ b
  · rintro ⟨hb, h⟩
    have h1 := iter_closed (U := Finset.range nx.length) (g := growF nx lk)
      (fun A => Finset.filter_subset _ _) (fun A hA b hb => Finset.mem_filter.2 ⟨hA hb, .inl hb⟩)
      (A := {d}) (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hd))
    rw [Finset.card_range] at h1
    have h2 := h0 nx.length
    generalize (growF nx lk)^[nx.length] {d} = Q at h1 h2 ⊢
    have hQ : ∀ a ∈ Q, a < nx.length := fun a ha => by
      rw [← h1] at ha; exact Finset.mem_range.1 (Finset.mem_filter.1 ha).1
    have cl : ∀ a ∈ Q, ∀ b < nx.length, (gi nx a = b ∨ gi lk a = b) → b ∈ Q := fun a ha b hb h => by
      rw [← h1]; exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hb, .inr ⟨a, ha, h⟩⟩
    obtain ⟨b', hb', e⟩ : ∃ b' ∈ Q, φ b' = φ b := by
      refine Tiling.comp_ind (q := fun e => ∃ b' ∈ Q, φ b' = e) ⟨d, h2, rfl⟩ ?_ ?_ (φ b) h
      · rintro e _ ⟨a, ha, rfl⟩
        exact ⟨_, cl a ha _ (H.nxlt a (hQ a ha)) (.inl rfl), H.nxs a (hQ a ha)⟩
      · rintro e _ hs ⟨a, ha, rfl⟩
        exact ⟨_, cl a ha _ (H.lklt a (hQ a ha)) (.inr rfl), H.lks a (hQ a ha) hs⟩
    rw [← H.inj b' (hQ b' hb') b hb e]; exact hb'

theorem mem_roots (H : Tab T c φ N U nx lk) :
    d ∈ roots nx lk ↔ d < N ∧ ∀ e ∈ part nx lk d, d ≤ e := by
  rw [roots, List.mem_filter, List.mem_range, H.lnx, List.all_eq_true]
  simp only [decide_eq_true_iff]

/-- every piece has a root -/
theorem exists_root (H : Tab T c φ N U nx lk) {e : V × V} (he : e ∈ T.D) :
    ∃ d ∈ roots nx lk, T.comp (φ d) = T.comp e := by
  obtain ⟨z, hz, rfl⟩ := H.surj e he
  have hne : (part nx lk z).toFinset.Nonempty :=
    ⟨z, List.mem_toFinset.2 ((part_ok H hz).2 ⟨hz, Tiling.self_comp he⟩)⟩
  obtain ⟨h1, h2⟩ := (part_ok H hz).1 (List.mem_toFinset.1 ((part nx lk z).toFinset.min'_mem hne))
  have hc := Tiling.comp_eq h2
  refine ⟨_, (mem_roots H).2 ⟨h1, fun a ha => ?_⟩, hc⟩
  obtain ⟨h3, h4⟩ := (part_ok H h1).1 ha
  exact Finset.min'_le _ _ (List.mem_toFinset.2 ((part_ok H hz).2 ⟨h3, by rw [← hc]; exact h4⟩))

/-- **The roots stand for the pieces, each once.** -/
theorem roots_sum (H : Tab T c φ N U nx lk) (f : Finset (V × V) → ℕ) :
    ((roots nx lk).map fun d => f (T.comp (φ d))).sum = ∑ B ∈ T.pieces, f B := by
  have hinj : ∀ d ∈ roots nx lk, ∀ d' ∈ roots nx lk, T.comp (φ d) = T.comp (φ d') → d = d' := by
    intro d hd d' hd' e
    obtain ⟨h1, h2⟩ := (mem_roots H).1 hd
    obtain ⟨h1', h2'⟩ := (mem_roots H).1 hd'
    exact le_antisymm
      (h2 d' ((part_ok H h1).2 ⟨h1', by rw [e]; exact Tiling.self_comp (H.mem _ h1')⟩))
      (h2' d ((part_ok H h1').2 ⟨h1, by rw [← e]; exact Tiling.self_comp (H.mem _ h1)⟩))
  have himg : T.pieces = (roots nx lk).toFinset.image fun d => T.comp (φ d) := by
    ext B
    rw [Tiling.mem_pieces, Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨d, hd, h⟩ := exists_root H he
      exact ⟨d, List.mem_toFinset.2 hd, h⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨φ d, H.mem _ ((mem_roots H).1 (List.mem_toFinset.1 hd)).1, rfl⟩
  have hnd : (roots nx lk).Nodup := List.nodup_range.filter _
  rw [← List.sum_toFinset _ hnd, himg, Finset.sum_image]
  intro d hd d' hd' e
  simp only [Finset.mem_coe, List.mem_toFinset] at hd hd'
  exact hinj d hd d' hd' e

/-! ## The complexes -/

/-- the row of a side in the complex -/
theorem mk_ok (H : Tab T c φ N U nx lk) {z : ℕ} (hz : z < N) :
    (mkCpx nx lk U d).n z = gi nx z ∧ (mkCpx nx lk U d).l z = gi lk z ∧
      (mkCpx nx lk U d).v z = c (φ z).1 ∧ (mkCpx nx lk U d).u z = (c (φ z).1, c (φ z).2) ∧
      (mkCpx nx lk U d).e z = 0 ∧ (mkCpx nx lk U d).a z = 0 := by
  have h1 : (mkCpx nx lk U d).row z =
      (gi nx z, gi lk z, (U.getD z (0, 0)).1, U.getD z (0, 0), 0, 0) :=
    Cpx.row_range (by rw [H.lnx]; exact hz)
  rw [H.u z hz] at h1
  exact ⟨congrArg (fun r : Row => r.1) h1, congrArg (fun r : Row => r.2.1) h1,
    congrArg (fun r : Row => r.2.2.1) h1, congrArg (fun r : Row => r.2.2.2.1) h1,
    congrArg (fun r : Row => r.2.2.2.2.1) h1, congrArg (fun r : Row => r.2.2.2.2.2) h1⟩

theorem mem_mk (H : Tab T c φ N U nx lk) (hd : d < N) {x : ℕ} :
    x ∈ (mkCpx nx lk U d).A ↔ x < N ∧ φ x ∈ T.comp (φ d) := part_ok H hd

/-- the other side of a link, or the side itself -/
theorem Tab.two (H : Tab T c φ N U nx lk) {z : ℕ} (hz : z < N) :
    ((φ z).swap ∈ T.D ∧ φ (gi lk z) = (φ z).swap) ∨ ((φ z).swap ∉ T.D ∧ gi lk z = z) := by
  by_cases h : (φ z).swap ∈ T.D
  · exact .inl ⟨h, H.lks z hz h⟩
  · exact .inr ⟨h, H.lk0 z hz h⟩

theorem Tab.lk2 (H : Tab T c φ N U nx lk) {z : ℕ} (hz : z < N) : gi lk (gi lk z) = z := by
  rcases H.two hz with ⟨h1, h2⟩ | ⟨_, h2⟩
  · have h3 := H.lklt z hz
    have h4 := H.lks _ h3 (by rw [h2, Prod.swap_swap]; exact H.mem z hz)
    exact H.inj _ (H.lklt _ h3) z hz (by rw [h4, h2, Prod.swap_swap])
  · rw [h2, h2]

/-- **The complex of `d` is the piece of `d`**, with numbers for the sides and for the corners. -/
theorem carry_ok (H : Tab T c φ N U nx lk) (hc : Function.Injective c) (hd : d < N) :
    (T.reg (T.comp (φ d))).Carry ((mkCpx nx lk U d).reg fun z => T.ang (φ z) / π) φ c := by
  have hP := Tiling.part_comp T (φ d)
  have hA : ∀ x, x ∈ ((mkCpx nx lk U d).reg fun z => T.ang (φ z) / π).A ↔
      x < N ∧ φ x ∈ T.comp (φ d) := fun x => List.mem_toFinset.trans (part_ok H hd)
  have en : ∀ x < N, ((mkCpx nx lk U d).reg fun z => T.ang (φ z) / π).nx x = gi nx x :=
    fun x hx => (mk_ok H hx).1
  have el : ∀ x < N, ((mkCpx nx lk U d).reg fun z => T.ang (φ z) / π).lk x = gi lk x :=
    fun x hx => (mk_ok H hx).2.1
  refine
  { cinj := hc
    inj := fun x hx y hy e => H.inj x ((hA x).1 hx).1 y ((hA y).1 hy).1 e
    map := fun x hx => ((hA x).1 hx).2
    onto := fun y hy => ?_
    nxA := fun x hx => ?_
    nx := fun x hx => ?_
    link := fun x hx => ?_
    lk := fun x hx => ?_
    lk2 := fun x hx => ?_
    org := fun x hx => (mk_ok H ((hA x).1 hx).1).2.2.1
    ang := fun x _ => rfl
    dm := fun x hx => (mk_ok H ((hA x).1 hx).1).2.2.2.2.1
    am := fun x hx => (mk_ok H ((hA x).1 hx).1).2.2.2.2.2 }
  · obtain ⟨z, hz, rfl⟩ := H.surj y (hP.sub hy)
    exact ⟨z, (hA z).2 ⟨hz, hy⟩, rfl⟩
  · obtain ⟨h1, h2⟩ := (hA x).1 hx
    rw [en x h1]
    exact (hA _).2 ⟨H.nxlt x h1, by rw [H.nxs x h1]; exact hP.rho _ h2⟩
  · have h1 := ((hA x).1 hx).1
    rw [en x h1]; exact H.nxs x h1
  · obtain ⟨h1, h2⟩ := (hA x).1 hx
    rw [Tiling.reg_link hP, Reg.Link, el x h1]
    rcases H.two h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have h5 := hP.lk _ h2 h3
      refine ⟨fun _ => ⟨h2, h5⟩, fun _ => ⟨hx, (hA _).2 ⟨H.lklt x h1, by rw [h4]; exact h5⟩, fun h6 => ?_⟩⟩
      exact Tiling.swap_ne (hP.sub h2) (h4.symm.trans (congrArg φ h6))
    · exact ⟨fun h => absurd h4 h.2.2, fun h => absurd (hP.sub h.2) h3⟩
  · have h1 := ((hA x).1 hx.1).1
    have h2 := hx.2.2
    rw [el x h1] at h2 ⊢
    rcases H.two h1 with ⟨_, h4⟩ | ⟨_, h4⟩
    · exact h4
    · exact absurd h4 h2
  · have h1 := ((hA x).1 hx).1
    rw [el x h1, el _ (H.lklt x h1)]; exact H.lk2 h1

/-- in a piece every vertex has its own name -/
theorem reg_exact {B : Finset (V × V)} (hI : ∀ v, O.σ v ∈ J ↔ v ∈ J) (hr : Rim O.p (O.W J))
    (hB : T.Part B) : (T.reg B).Exact := by
  intro x y hx hy e
  obtain ⟨_, h1⟩ := O.mem_W.1 ((Tiling.reg_wall hI hr hB).1 hx)
  obtain ⟨_, h2⟩ := O.mem_W.1 ((Tiling.reg_wall hI hr hB).1 hy)
  have e : x.1 = y.1 := e
  exact Prod.ext e (by rw [h1, h2, e])

/-- **Every complex at the start is fresh.** -/
theorem fresh_ok {K : List Pt} (hN : Num K O.p c) (H : Tab T c φ N U nx lk)
    (hI : ∀ v, O.σ v ∈ J ↔ v ∈ J) (hr : Rim O.p (O.W J)) {ln : V → ℕ} (hf : ∀ v, ln (O.σ v) = ln v)
    (hf' : O.Same fun u v => ln u = ln v) (hd : d < N) :
    Fresh K (mkCpx nx lk U d) d fun z => T.ang (φ z) / π := by
  have hC := carry_ok H hN.inj hd
  have hB : T.comp (φ d) ∈ T.pieces := Tiling.mem_pieces.2 ⟨_, H.mem d hd, rfl⟩
  have ltN : ∀ z ∈ (mkCpx nx lk U d).A, z < N := fun z hz => ((mem_mk H hd).1 hz).1
  -- the names of the three vertices of the triangle of `z`
  have nm : ∀ z < N, (mkCpx nx lk U d).v z = c (φ z).1 ∧
      (mkCpx nx lk U d).v ((mkCpx nx lk U d).n z) = c (φ z).2 ∧
      (mkCpx nx lk U d).v ((mkCpx nx lk U d).p z) = c (T.th (φ z)) := by
    intro z hz
    have h1 := H.nxlt z hz
    have h2 := H.nxlt _ h1
    have e1 : (mkCpx nx lk U d).n z = gi nx z := (mk_ok H hz).1
    have e2 : (mkCpx nx lk U d).p z = gi nx (gi nx z) := by
      change (mkCpx nx lk U d).n ((mkCpx nx lk U d).n z) = _
      rw [e1]; exact (mk_ok H h1).1
    refine ⟨(mk_ok H hz).2.2.1, ?_, ?_⟩
    · rw [e1, (mk_ok H h1).2.2.1, H.nxs z hz]; rfl
    · rw [e2, (mk_ok H h2).2.2.1, H.nxs _ h1, H.nxs z hz, Tiling.rho2 (H.mem z hz)]
  exact
  { root := (mem_mk H hd).2 ⟨hd, Tiling.self_comp (H.mem d hd)⟩
    nodup := List.nodup_range.filter _
    o := rfl
    lt := fun z hz => by
      have h1 : (mkCpx nx lk U d).T.length = N := by simp [mkCpx, H.lnx]
      rw [h1]; exact ltN z hz
    dir := fun z hz => by
      obtain ⟨n1, n2, _⟩ := nm z (ltN z hz)
      rw [n1, n2]; exact (mk_ok H (ltN z hz)).2.2.2.1
    pos := fun z hz => by
      obtain ⟨n1, n2, n3⟩ := nm z (ltN z hz)
      rw [n1, n2, n3, hN.get, hN.get, hN.get]
      exact T.pos _ (H.mem z (ltN z hz))
    names := fun z hz => by rw [(nm z (ltN z hz)).1]; exact hN.lt _
    am := fun z hz => (mk_ok H (ltN z hz)).2.2.2.2.2
    ok := by
      obtain ⟨o, hP⟩ := Tiling.piece_ok hI hr ln hf hf' hB
      exact hC.ok ⟨ln, o, hP⟩
    exact := hC.exact' (reg_exact hI hr (Tiling.piece_part hB))
    g := fun z hz => by
      obtain ⟨n1, n2, n3⟩ := nm z (ltN z hz)
      rw [n1, n2, n3, hN.get, hN.get, hN.get]; rfl }

end

end Algorithm
