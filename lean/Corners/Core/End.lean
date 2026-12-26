module

public import Corners.Core.Outer
public import Corners.Core.Rigid
public import Corners.Core.Cap

/-! # The end of the proof

Section 11 and Theorem 2.8 (`K : KStatement`).

**The structure theorem** (`round`). Let `S` be a complex with exact names and the weight `3 k + 2`. Then one of three
things is true (`Big d X`: `X` is a nontrivial fragment of `S` or of its mirror image, `Swap`: it can be replaced):

* after at most two flips a reduction applies;
* after at most two flips there is a nontrivial fragment that is smaller than all of `S`;
* a smallest nontrivial fragment of `S` can be replaced.

The second case occurs less than `S.A.card` times in a row. For the proof let no reduction apply after at most two flips
(`M : Min 2 r S d k`), and suppose that there is no nontrivial fragment after at most two flips.

1. So every fragment without the root `d` is trivial, in all complexes that are reached (`Caps`); this is
  Proposition 6.2.
2. So every loaded triangle is a fragment M_j of a hub, and every vertex is the apex of a plain triangle or
  the end of a loaded wall (`Min.no_free`, Lemma 11.1).
3. So there is no critical pair in `S` (`Min.no_fflag` and `Min.no_dflag`, Lemma 11.2).
4. So the sum of the charges of `S` is at most 2 (`Min.phi_DD_le`). But `S` has three convex vertices, and
  each of them has a charge of at least 1 (`Min.false`).

So there are nontrivial fragments, and a smallest one can be replaced (`MinSide.swap`).

**The theorem.** The steps are right (`Red.solve`, `Swap.solve`) and make the complex smaller. So there are
answers for all complexes, by induction on the number of triangles (`answers`), and `K` follows. -/

@[expose] public section

noncomputable section

namespace Corners

theorem nxt_self {I : Finset ℕ} {i : ℕ} (h : Nxt I i i) : ∀ l ∈ I, l = i := by
  intro l hl
  rcases h.2.2 with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact absurd h1 (lt_irrefl i)
  · exact le_antisymm (h1 l hl) (h2 l hl)

namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c x y : D} {k ν : ℕ}
  {X : Finset D} {κ : Gate D}

/-! ## 1. Every fragment without `d` is trivial -/

/-- **A smallest nontrivial fragment can be replaced**: it is not a Z and it is inner, by Section 8;
so it is rigid by Proposition 9.2 -/
theorem MinSide.swap (h : MinSide (ν + 2) r S d X x y κ) (M : Min (ν + 2) r S d k) : S.Swap d X x y := by
  have hκ := h.not_jin M
  have hi := h.inner M hκ
  have h0 := h.minS
  rw [hκ] at h0
  obtain ⟨c₁, c₂, hr⟩ := h0.rigid M hi
  exact ⟨κ, c₁, c₂, h.side, hκ, h.big, hi, hr⟩

/-- every fragment that does not contain `d` is a single triangle, in all complexes that are reached from `S` or from
its mirror image by at most `ν` flips -/
def Caps (ν : ℕ) (r : Rule V) (S : Reg D V) (d : D) : Prop :=
  ∀ (T : Reg D V) (X : Finset D) (x y : D) (κ : Gate D), ReachN r d S ν T ∨ ReachN r.mir d S.mir ν T →
    T.Side d X x y κ → X.card = 3

theorem Caps.here (h : Caps ν r S d) (H : S.Side d X x y κ) : X.card = 3 := h _ _ _ _ _ (Or.inl (.refl ν)) H

theorem Caps.reach1 {T : Reg D V} (h : Caps (ν + 1) r S d) (M : Min (ν + 1) r S d k) (hT : ReachN r d S 1 T) :
    Caps ν r T d := by
  obtain ⟨ln, o, hP⟩ := M.ok
  exact fun U X x y κ hU => h U X x y κ (hU.imp hT.cons (hT.mir hP M.no_am).cons)

theorem Caps.mir (h : Caps ν r S d) : Caps ν r.mir S.mir d := by
  intro U X x y κ hU
  rw [Rule.mir_mir, mir_mir] at hU
  exact h U X x y κ hU.symm

/-! ## 2. No exceptions -/

/-- the fragments M_j of a hub `z` are trivial; they lie between two consecutive plain triangles with the apex
`z` in the fan of `z`. For the fragment Q is not trivial, so it contains `d`, and the others do not -/
theorem Min.inner_caps (M : Min ν r S d k) (hK : Caps ν r S d) (z : V) (m : ℕ) (ρ : ℕ → D) (i j : ℕ) (R : S.Row z m ρ)
    (hv : 2 ≤ S.v0 z) (hn : Nxt (S.pst m ρ) i j) (hij : i < j) :
    (S.lobe ρ (S.pst m ρ) ∅ (ρ (i + 1))).card = 3 := by
  have C := R.cut M
  have W := M.chain R (by omega)
  obtain ⟨a, ha, hm⟩ := exists_last_post ⟨i, hn.1⟩
  obtain ⟨b, hb⟩ := exists_nxt ha
  have hba : b ≤ a := hm b hb.2.1
  have h1 : d ∈ S.lobe ρ (S.pst m ρ) ∅ (ρ (a + 1)) := by
    by_contra hd
    have H := Side.of_chain M R hv hb hd
    have h2 := (H.cap M (hK.here H)).2.2.2.2.1
    rw [R.org_eq (W.nb a ha).2.1] at h2
    have h3 := (W.inn_iff M C hb).1 h2
    omega
  refine hK.here (Side.of_chain M R hv hn fun hd => ?_)
  have h3 := W.eq_of_mem M C hn.1 ha hd h1
  have h4 := hm j hn.2.1
  omega

/-- **Lemma 11.1**: every loaded wall belongs to a trivial fragment M_j of a hub, and every
vertex is the apex of a plain triangle or the end of a loaded wall -/
theorem Min.no_free (M : Min (ν + 1) r S d k) (hK : Caps (ν + 1) r S d) :
    (∀ q ∈ S.A, 0 < S.dm q → S.CapWish q) ∧ ∀ x ∈ S.A, ¬ S.Idle (S.org x) :=
  M.first_count_all fun z m ρ i j R hv hn hij => M.inner_caps hK z m ρ i j R hv hn hij

/-! ## 3. No critical pairs -/

/-- the target of a critical pair is the apex of a plain triangle -/
theorem Min.target_pos (M : Min (ν + 1) r S d k) (hK : Caps (ν + 1) r S d) (f : S.FFlag d c ∨ S.DFlag d c) :
    1 ≤ S.v0 (S.target c) := by
  by_contra h0
  have hw := (M.flag_jn f).1
  exact (M.no_free hK).2 _ (M.glued.pvA (hw.nbA M)) (M.target_idle f (by omega))

/-- the wall `frt c` of the triangle beside the junction `J` is not loaded; Lemma 11.1 -/
theorem Min.frt_no_wish (M : Min (ν + 1) r S d k) (hK : Caps (ν + 1) r S d) (hc : S.WT c) (hj : S.Jn (S.nb c)) :
    ¬ 0 < S.dm (S.frt c) := by
  intro hw
  have h := M.glued
  have hbA := hc.nbA M
  have l1 := hj _ (pv_mem_tri (S := S) (x := S.nb c))
  have e1 : S.nx (S.frt c) = S.lk (S.pv (S.nb c)) := h.nx_pv l1.2.1
  have e2 : S.nx (S.lk (S.nx (S.frt c))) = S.nb c := by
    rw [e1, h.lk2 _ l1.1, h.nx_pv hbA]
  have hf : S.frt c ∈ S.A := h.pvA l1.2.1
  have h1 := ((M.no_free hK).1 _ hf hw).2.1
  rw [e2] at h1
  exact h1.1.1.2 (hj _ mem_tri_self)

/-- **Lemma 11.2 for flippable pairs.** After the flip the target is a hub. The fragment on the
side of the new junction is not trivial, so it contains `d`. So the fragment on the other side is trivial, and
its loaded wall is `frt c`, a contradiction -/
theorem Min.no_fflag (M : Min (ν + 1) r S d k) (hK : Caps (ν + 1) r S d) (f : S.FFlag d c) : False := by
  have M' := f.min M
  have hK' := hK.reach1 M (f.reachN M)
  have ht := f.turned M
  have hdm : (S.flip r (S.pv c)).dm = S.dm := rfl
  have hv := M.target_pos hK (Or.inl f)
  generalize S.flip r (S.pv c) = T at M' hK' ht hdm
  have h' := M'.glued
  have hcA : c ∈ T.A := ht.wt.1.1.1
  obtain ⟨m, ρ, R⟩ := M'.exists_row (h'.pvA hcA)
  have ev : T.org (T.pv c) = S.target c := ht.apex
  have hv2 : 2 ≤ T.v0 (T.org (T.pv c)) := by
    rw [ev, ht.up]
    omega
  have C := R.cut M'
  have W := M'.chain R (by omega)
  obtain ⟨i, hi, ei⟩ := R.index (h'.pvA hcA) rfl
  have hiI : i ∈ T.pst m ρ := mem_pst.2 ⟨hi, by
    rw [ei, h'.nx_pv hcA]
    exact ht.wt.1⟩
  have hi1 := W.nb i hiI
  -- the fragment on the side of the junction contains `d`
  obtain ⟨j, hn⟩ := exists_nxt hiI
  have e1 : ρ (i + 1) = T.ob c := by
    rw [(R.step i hi1.2.1).2, ei]
    show T.lk (T.pv (T.pv c)) = T.lk (T.nx c)
    rw [h'.pv_pv hcA]
  have hd1 : d ∈ T.lobe ρ (T.pst m ρ) ∅ (ρ (i + 1)) := by
    by_contra hd
    have H := Side.of_chain M' R hv2 hn hd
    have hw := (H.cap M' (hK'.here H)).2.2.1
    rw [e1] at hw
    exact hw.2 (ht.jn _ nx_mem_tri)
  -- the fragment on the other side is trivial
  obtain ⟨l, hl⟩ := exists_prv hiI
  have hli : l ≠ i := by
    intro e
    rw [e] at hl
    have h1 : (T.pst m ρ).card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      rw [nxt_self hl a ha, nxt_self hl b hb]
    rw [R.v0_eq] at hv2
    omega
  have hd2 : d ∉ T.lobe ρ (T.pst m ρ) ∅ (ρ (l + 1)) := fun hd =>
    hli (W.eq_of_mem M' C hl.1 hiI hd hd1)
  have H := Side.of_chain M' R hv2 hl hd2
  obtain ⟨_, ey, _, hdm1, _, _⟩ := H.cap M' (hK'.here H)
  -- its loaded wall is `frt c`
  have hs := R.step (i - 1) (by omega)
  have l1 : T.Link (T.pv (ρ (i - 1))) := hs.1
  have e2 : ρ i = T.lk (T.pv (ρ (i - 1))) := by
    have h1 := hs.2
    rw [show i - 1 + 1 = i by omega] at h1
    exact h1
  have e3 : T.nb c = T.pv (ρ (i - 1)) := by
    show T.lk (T.pv c) = _
    rw [← ei, e2, h'.lk2 _ l1.1]
  have hxA : ρ (l + 1) ∈ T.A := H.ts.1 H.x_mem.1
  have e4 : S.frt c = T.nx (ρ (l + 1)) := by
    rw [← ht.frt, e3, ey, h'.pv_pv hxA]
  refine M.frt_no_wish hK f.wt (f.jn M).1 ?_
  rw [← hdm, e4, hdm1]
  exact Nat.one_pos

/-- **Lemma 11.2 for reflex pairs.** The fragment Z contains the junction `J`, so it is not
trivial and contains `d`. So the fragment A is trivial, and its loaded wall is `frt c`, a contradiction -/
theorem Min.no_dflag (M : Min (ν + 1) r S d k) (hK : Caps (ν + 1) r S d) (f : S.DFlag d c) : False := by
  classical
  have h := M.glued
  have hv := M.target_pos hK (Or.inr f)
  have hbA := f.wt.nbA M
  obtain ⟨m, ρ, R⟩ := M.exists_row (h.pvA hbA)
  have R : S.Row (S.target c) m ρ := R
  obtain ⟨j, hj, hjJ⟩ := f.wt.place M R
  have C := f.cut M R hj hjJ
  have W := f.windows M R hj hjJ
  have hjI : j ∈ insert j (S.pst m ρ) := Finset.mem_insert_self _ _
  have hne : ¬ Nxt (insert j (S.pst m ρ)) j j := by
    intro hs
    rw [R.v0_eq] at hv
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hv
    have e := nxt_self hs i (Finset.mem_insert_of_mem hi)
    rw [e] at hi
    exact f.not_pst M R hj hjJ hi
  -- `d` lies in `Z`
  obtain ⟨l, hn⟩ := exists_nxt hjI
  have hl : l ≠ j := fun e => hne (e ▸ hn)
  have hd1 : d ∈ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)) := by
    by_contra hd
    have H := Side.of_flag_in M f R hj hjJ hn hl hd
    have h1 := (H.cap M.mir (hK.mir.here H)).2.2.2.2.2
    rw [Gate.jins_jin] at h1
    omega
  -- `A` is trivial
  obtain ⟨i, hi⟩ := exists_prv hjI
  have hij : i ≠ j := fun e => hne (e ▸ hi)
  have hd2 : d ∉ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (i + 1)) := fun hd =>
    hij (W.eq_of_mem M C hi.1 hjI hd hd1)
  have H := Side.of_flag_out M f R hj hjJ hi hij hd2
  obtain ⟨_, ey, _, hdm1, _, _⟩ := H.cap M (hK.here H)
  have hxA : ρ (i + 1) ∈ S.A := H.ts.1 H.x_mem.1
  have e4 : S.frt c = S.nx (ρ (i + 1)) := by
    show S.pv (S.lk (S.pv (S.nb c))) = _
    rw [ey, h.pv_pv hxA]
  refine M.frt_no_wish hK f.wt f.jn ?_
  rw [e4, hdm1]
  exact Nat.one_pos

/-! ## 4. The count for all of `S` -/

/-- **Without critical pairs, φ(S) + r(S) is at most 2**: only the triangle of `d` contributes. If it is not
reflex, it contributes at most one for each of its two links; if it is reflex, at most one for each of its two
neighbors -/
theorem Min.phi_DD_le (M : Min ν r S d k) (h1 : ∀ c, ¬ S.FFlag d c ∧ ¬ S.mir.FFlag d c)
    (h2 : ∀ c, ¬ S.DFlag d c ∧ ¬ S.mir.DFlag d c) : S.phi S.A + S.DD S.A ≤ 2 := by
  classical
  have h := M.glued
  have jw : ∀ x, S.Jn x → ¬ S.HasWT x := by
    rintro x hj ⟨c, hc, hw⟩
    exact hw.1.1.2 (hj c hc)
  -- if the triangle of `d` is plain, it has only one wall
  have one : ∀ c c', c ∈ S.tri d → c' ∈ S.tri d → S.WT c → S.WT c' → c' = c := by
    intro c c' hc hc' w w'
    rw [← h.tri_eq M.hd hc] at hc'
    rcases mem_tri.1 hc' with e | e | e
    · exact e
    · rw [e] at w'
      exact absurd w.2.1 w'.1.1.2
    · rw [e] at w'
      exact absurd w.2.2 w'.1.1.2
  have k1 : ∀ y ∈ S.A, S.HasWT y → S.Flp y →
      ∃ c ∈ S.tri d, S.WT c ∧ (y = S.nx c ∨ y = S.pv c) := by
    rintro y hy ⟨c, hc, w⟩ f
    have hy' := h.mem_tri_symm hy hc
    have hyc : y ≠ c := by
      intro e
      rw [e] at f
      exact w.1.1.2 f.1
    have hy2 : y = S.nx c ∨ y = S.pv c := (mem_tri.1 hy').resolve_left hyc
    refine ⟨c, h.mem_tri_symm w.1.1.1 ?_, w, hy2⟩
    by_contra hd
    obtain ⟨t1, t2⟩ := M.turn_flag w hd
    rcases hy2 with e | e
    · rw [e] at f
      exact (h1 c).2 (t2 f)
    · rw [e] at f
      exact (h1 c).1 (t1 f)
  have k2 : ∀ c, S.Dou S.A c → S.HasWT (S.nb c) ∨ S.HasWT (S.ob c) → c ∈ S.tri d := by
    rintro c ⟨w, m1, m2, _, _⟩ hw
    refine h.mem_tri_symm w.1.1.1 ?_
    by_contra hd
    rcases M.two_marks w hd m1 m2 with f | f | ⟨⟨j1, _⟩, j2, _⟩
    · exact (h2 c).1 f
    · exact (h2 c).2 f
    · exact hw.elim (jw _ j1) (jw _ j2)
  by_cases hD : ∃ c ∈ S.tri d, S.WT c ∧ S.Mk (S.pv c) ∧ S.Mk (S.ob c)
  · obtain ⟨c, hc, w, m1, m2⟩ := hD
    have z1 : ∀ s : Finset D, (∀ y ∈ s, y ∈ S.A ∧ S.HasWT y ∧ S.Flp y) → s.card ≤ 0 := by
      intro s hs
      by_contra h0
      obtain ⟨y, hy⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero fun e => h0 (le_of_eq e))
      obtain ⟨a1, a2, f⟩ := hs y hy
      obtain ⟨c', hc', w', e⟩ := k1 y a1 a2 f
      rw [one c c' hc hc' w w'] at e
      rcases e with e | e
      · rw [e] at f
        exact f.2.2 m2
      · rw [e] at f
        exact f.2.1 m1
    have z2 : ∀ s : Finset D,
        (∀ c' ∈ s, S.Dou S.A c' ∧ (S.HasWT (S.nb c') ∨ S.HasWT (S.ob c'))) → s.card ≤ 1 := by
      intro s hs
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      obtain ⟨a1, a2⟩ := hs a ha
      obtain ⟨b1, b2⟩ := hs b hb
      exact one b a (k2 b b1 b2) (k2 a a1 a2) b1.1 a1.1
    have e1 : S.phi S.A ≤ 0 := z1 _ fun y hy => by
      obtain ⟨a1, a2, _, a3⟩ := Finset.mem_filter.1 hy
      exact ⟨a1, a2, a3⟩
    have e2 : S.DD S.A ≤ 1 + 1 := by
      refine add_le_add (z2 _ fun c' hc' => ?_) (z2 _ fun c' hc' => ?_)
      · obtain ⟨_, a1, a2⟩ := Finset.mem_filter.1 hc'
        exact ⟨a1, Or.inl a2⟩
      · obtain ⟨_, a1, a2⟩ := Finset.mem_filter.1 hc'
        exact ⟨a1, Or.inr a2⟩
    omega
  · have z1 : ∀ s : Finset D, (∀ y ∈ s, y ∈ S.A ∧ S.HasWT y ∧ S.Flp y) → s.card ≤ 2 := by
      intro s hs
      rcases Finset.eq_empty_or_nonempty s with e | ⟨y, hy⟩
      · rw [e, Finset.card_empty]
        omega
      · obtain ⟨a1, a2, f⟩ := hs y hy
        obtain ⟨c, hc, w, _⟩ := k1 y a1 a2 f
        have h3 : s ⊆ {S.nx c, S.pv c} := by
          intro y' hy'
          obtain ⟨b1, b2, f'⟩ := hs y' hy'
          obtain ⟨c', hc', w', e⟩ := k1 y' b1 b2 f'
          rw [one c c' hc hc' w w'] at e
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact e
        exact (Finset.card_le_card h3).trans Finset.card_le_two
    have z2 : ∀ s : Finset D,
        (∀ c' ∈ s, S.Dou S.A c' ∧ (S.HasWT (S.nb c') ∨ S.HasWT (S.ob c'))) → s.card ≤ 0 := by
      intro s hs
      by_contra h0
      obtain ⟨c', hc'⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero fun e => h0 (le_of_eq e))
      obtain ⟨a1, a2⟩ := hs c' hc'
      exact hD ⟨c', k2 c' a1 a2, a1.1, a1.2.1, a1.2.2.1⟩
    have e1 : S.phi S.A ≤ 2 := z1 _ fun y hy => by
      obtain ⟨a1, a2, _, a3⟩ := Finset.mem_filter.1 hy
      exact ⟨a1, a2, a3⟩
    have e2 : S.DD S.A ≤ 0 + 0 := by
      refine add_le_add (z2 _ fun c' hc' => ?_) (z2 _ fun c' hc' => ?_)
      · obtain ⟨_, a1, a2⟩ := Finset.mem_filter.1 hc'
        exact ⟨a1, Or.inl a2⟩
      · obtain ⟨_, a1, a2⟩ := Finset.mem_filter.1 hc'
        exact ⟨a1, Or.inr a2⟩
    omega

/-- **Some fragment is not trivial**: otherwise `S` has three convex vertices, each of them has a charge of at
least 1, and no charge is negative; but the sum of all charges is at most 2 -/
theorem Min.false (M : Min (ν + 1) r S d k) (hK : Caps (ν + 1) r S d) : False := by
  classical
  have h := M.glued
  have hA := h.tset_A
  obtain ⟨ln, o, hP⟩ := M.ok
  obtain ⟨a, ha, b, hb, c, hc, n1, n2, n3, ta, tb, tc⟩ :=
    hP.convex3 fun x y hx hy e _ => M.exact x y hx hy e
  have hn : ∀ v, v ∈ S.names ln o → v ∈ S.nms S.A := by
    intro v hv
    obtain ⟨z, hz, _, e⟩ := mem_names.1 hv
    exact mem_nms.2 ⟨z, hz, e⟩
  have one : ∀ v, v ∈ S.names ln o → S.tot v < 1 → 1 ≤ S.net S.A v := fun v hv tv =>
    (M.net_convex hA (hn v hv) tv).2.2
  have hs := M.net_sum hA
  have e1 : (S.exits S.A).card = 0 := by
    rw [Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨_, h2, h3⟩ := mem_exits.1 hx
    exact h3 h2.2.1
  have e2 : S.lam S.A = 0 := by
    refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun x hx => ?_)
    obtain ⟨_, _, h2, h3⟩ := Finset.mem_filter.1 hx
    exact h3 h2.2.1
  have h3 := M.phi_DD_le (fun c => ⟨fun f => M.no_fflag hK f, fun f => M.mir.no_fflag hK.mir f⟩)
    fun c => ⟨fun f => M.no_dflag hK f, fun f => M.mir.no_dflag hK.mir f⟩
  have i1 : a ∉ ({b, c} : Finset V) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e)
    · exact n1 e
    · exact n2 e
  have i2 : b ∉ ({c} : Finset V) := by
    rw [Finset.mem_singleton]
    exact n3
  have h5 : ({a, b, c} : Finset V) ⊆ S.nms S.A := by
    intro v hv
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with e | e | e
    · rw [e]
      exact hn a ha
    · rw [e]
      exact hn b hb
    · rw [e]
      exact hn c hc
  have h6 : ∑ v ∈ ({a, b, c} : Finset V), S.net S.A v ≤ ∑ v ∈ S.nms S.A, S.net S.A v :=
    Finset.sum_le_sum_of_subset_of_nonneg h5 fun v _ _ => M.net_nonneg hA v
  rw [Finset.sum_insert i1, Finset.sum_insert i2, Finset.sum_singleton, hs, e1, e2] at h6
  have o1 := one a ha ta
  have o2 := one b hb tb
  have o3 := one c hc tc
  have h7 : (S.phi S.A : ℤ) + (S.DD S.A : ℤ) ≤ 2 := by exact_mod_cast h3
  push_cast at h6
  linarith

/-- **There are nontrivial fragments, and a smallest one can be replaced**, or after at most two flips there is a
smaller one -/
theorem Min.round (M : Min 2 r S d k) :
    (∃ T X, ReachN r d S 2 T ∧ T.Big d X ∧ ∀ X', S.Big d X' → X.card < X'.card) ∨
      ∃ X x y, (S.Swap d X x y ∨ S.mir.Swap d X x y) ∧ ∀ X', S.Big d X' → X.card ≤ X'.card := by
  classical
  obtain ⟨ln, o, hP⟩ := M.ok
  have hex : ∃ n T X, ReachN r d S 2 T ∧ T.Big d X ∧ X.card = n := by
    by_contra h0
    refine M.false fun T X x y κ hT H => ?_
    by_contra hne
    rcases hT with hT | hT
    · exact h0 ⟨_, T, X, hT, ⟨hne, x, y, κ, Or.inl H⟩, rfl⟩
    · exact h0 ⟨_, T.mir, X, hT.of_mir hP M.no_am, ⟨hne, x, y, κ, Or.inr (by rwa [mir_mir])⟩, rfl⟩
  obtain ⟨T, X, hT, hX, e⟩ := Nat.find_spec hex
  have least : ∀ U Y, ReachN r d S 2 U → U.Big d Y → X.card ≤ Y.card := fun U Y hU hY =>
    e ▸ Nat.find_min' hex ⟨U, Y, hU, hY, rfl⟩
  by_cases h1 : ∃ X', S.Big d X' ∧ X'.card ≤ X.card
  · obtain ⟨X', ⟨hne, x, y, κ, H⟩, hle⟩ := h1
    have key : ∀ U Y, ReachN r d S 2 U → U.Big d Y → X'.card ≤ Y.card := fun U Y hU hY => hle.trans (least U Y hU hY)
    have key' : ∀ (U : Reg D V) (Y : Finset D) (x' y' : D) (κ' : Gate D),
        ReachN r d S 2 U ∨ ReachN r.mir d S.mir 2 U → U.Side d Y x' y' κ' → Y.card < X'.card → Y.card = 3 := by
      intro U Y x' y' κ' hU hs hc
      by_contra h3
      refine absurd hc (not_lt.2 ?_)
      rcases hU with hU | hU
      · exact key U Y hU ⟨h3, x', y', κ', Or.inl hs⟩
      · exact key U.mir Y (hU.of_mir hP M.no_am) ⟨h3, x', y', κ', Or.inr (by rwa [mir_mir])⟩
    refine Or.inr ⟨X', x, y, ?_, fun Y hY => key S Y (.refl 2) hY⟩
    rcases H with H | H
    · exact Or.inl (MinSide.swap (ν := 0) ⟨H, hne, key'⟩ M)
    · refine Or.inr (MinSide.swap (ν := 0) (r := r.mir) ⟨H, hne, fun U Y x' y' κ' hU => key' U Y x' y' κ' ?_⟩ M.mir)
      rw [Rule.mir_mir, mir_mir] at hU
      exact hU.symm
  · exact Or.inl ⟨T, X, hT, hX, fun X' hX' => not_le.1 fun h => h1 ⟨X', hX', h⟩⟩

/-- **The structure theorem**, for every complex with exact names and the weight `3 k + 2`: a reduction applies after at
most two flips, or there is a smaller nontrivial fragment after at most two flips, or a smallest nontrivial fragment can
be replaced -/
theorem round (r : Rule V) (hS : S.OK) (hE : S.Exact) (hd : d ∈ S.A) (hv : S.val6 = 18 * k + 6) :
    (∃ T, ReachN r d S 2 T ∧ T.Red d k) ∨
      (∃ T X, ReachN r d S 2 T ∧ T.Big d X ∧ ∀ X', S.Big d X' → X.card < X'.card) ∨
      ∃ X x y, (S.Swap d X x y ∨ S.mir.Swap d X x y) ∧ ∀ X', S.Big d X' → X.card ≤ X'.card := by
  by_cases h : ∃ T, ReachN r d S 2 T ∧ T.Red d k
  · exact Or.inl h
  · exact Or.inr (Min.of_far hS hE hd hv fun T h1 h2 => h ⟨T, h1, h2⟩).round

/-! ## 5. All answers -/

/-- the replacement in `S` or in its mirror image gives an answer for `S` -/
theorem Min.swap_ans (M : Min ν r S d k) (h : S.Swap d X x y ∨ S.mir.Swap d X x y) (ih : Smaller D V S.A.card) :
    ∃ G, S.Ans r d G := by
  have M0 := M.mono (Nat.zero_le ν)
  rcases h with h | h
  · exact h.solve M0 ih
  · obtain ⟨G, hG⟩ := h.solve M0.mir ih
    exact ⟨G, hG.of_mir M.ok M.exact M.no_am M.hd⟩

/-- **One round of the program**: answers for all smaller complexes give an answer for `S`, if there is one for the
complexes after at most two flips that have a smaller nontrivial fragment -/
theorem round_ans (hS : S.OK) (hE : S.Exact) (hd : d ∈ S.A) (hv : S.val6 = 18 * k + 6)
    (ih : Smaller D V S.A.card) (hm : ∀ T X, ReachN r d S 2 T → T.Big d X → (∀ X', S.Big d X' → X.card < X'.card) →
      ∃ G, T.Ans r d G) : ∃ G, S.Ans r d G := by
  by_cases h : ∃ T, ReachN r d S 2 T ∧ T.Red d k
  · obtain ⟨T, h1, h2⟩ := h
    have h1 := h1.reach
    obtain ⟨G, hG⟩ := h2.solve (r := r) (h1.ok hS) (h1.exact hS hE) (by rwa [h1.A]) (h1.val6.trans hv) (by rwa [h1.A])
    exact ⟨G, hG.of_reach hS hE h1⟩
  · have M : Min 2 r S d k := .of_far hS hE hd hv fun T h1 h2 => h ⟨T, h1, h2⟩
    rcases M.round with ⟨T, X, h1, h2, h3⟩ | ⟨X, x, y, h1, -⟩
    · obtain ⟨G, hG⟩ := hm T X h1 h2 h3
      exact ⟨G, hG.of_reach hS hE h1.reach⟩
    · exact M.swap_ans h1 ih

/-- the rounds come to an end, since the smallest nontrivial fragment gets smaller -/
theorem rounds_ans (n : ℕ) : ∀ {S : Reg D V}, S.OK → S.Exact → d ∈ S.A → S.val6 = 18 * k + 6 → Smaller D V S.A.card →
    (∃ X, S.Big d X ∧ X.card ≤ n) → ∃ G, S.Ans r d G := by
  induction n with
  | zero =>
    rintro S hS hE hd hv ih ⟨X, h1, h2⟩
    exact round_ans hS hE hd hv ih fun T Y _ _ h => absurd (h X h1) (by omega)
  | succ n hn =>
    rintro S hS hE hd hv ih ⟨X, h1, h2⟩
    refine round_ans hS hE hd hv ih fun T Y h3 h4 h => ?_
    have h3 := h3.reach
    refine hn (h3.ok hS) (h3.exact hS hE) (by rwa [h3.A]) (h3.val6.trans hv) (by rwa [h3.A]) ⟨Y, h4, ?_⟩
    have := h X h1
    omega

/-- answers for all smaller complexes give an answer for `S` -/
theorem full_ans (hS : S.OK) (hE : S.Exact) (hd : d ∈ S.A) (hv : S.val6 = 18 * k + 6) (ih : Smaller D V S.A.card) :
    ∃ G, S.Ans r d G := by
  refine round_ans hS hE hd hv ih fun T X h1 h2 _ => ?_
  have h1 := h1.reach
  exact rounds_ans X.card (h1.ok hS) (h1.exact hS hE) (by rwa [h1.A]) (h1.val6.trans hv) (by rwa [h1.A]) ⟨X, h2, le_rfl⟩

/-- the same for every weight: at most two demands on one wall are added first -/
theorem fill_ans (hS : S.OK) (hE : S.Exact) (hd : d ∈ S.A) (ih : Smaller D V S.A.card) : ∃ G, S.Ans r d G := by
  obtain ⟨ln, o, hP⟩ := id hS
  obtain ⟨w, hw, -⟩ := hP.name_has_wall hd
  obtain ⟨b, hb⟩ := hS.glued.six_dvd
  obtain ⟨m, k, hm, hk⟩ : ∃ m k, m ≤ 2 ∧ S.val6 + 6 * m = 18 * k + 6 := by
    rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with h | h | h
    · exact ⟨1, b / 3, by omega, by omega⟩
    · exact ⟨0, b / 3, by omega, by omega⟩
    · exact ⟨2, b / 3 + 1, by omega, by omega⟩
  have hv : (S.more (wishAt w m) fun _ => 0).val6 = 18 * k + 6 := (val6_wish hw.1).trans hk
  obtain ⟨G, hG⟩ := full_ans (r := r) (S := S.more (wishAt w m) fun _ => 0)
    ⟨ln, o, hP.more (fun z _ h => by rw [wishAt_eq h]; exact hw.2) fun _ _ h => absurd h (Nat.lt_irrefl 0)⟩
    hE hd hv ih
  exact ⟨G, hG.less (by rw [wishAt_sum hw.1]; exact hm) hv⟩

/-- **There are answers for all complexes** -/
theorem answers (n : ℕ) : ∀ (V : Type), Smaller D V n := by
  induction n with
  | zero => exact fun V r P _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro V r P hP hc e he
    classical
    obtain ⟨S, hS, hE, hA, -, hq⟩ := hP.names
    obtain ⟨G, hG⟩ := fill_ans (r := r.comap P.org) (d := e) hS hE (by rwa [hA]) fun r' P' h1 h2 =>
      ih D r' P' h1 (by rw [hA] at h2; omega)
    refine ⟨G.image P.org, ?_⟩
    have h1 := hG.push
    rwa [hq] at h1

end Reg

/-- **Theorem 2.8**: for every complex `S`, every rule for the flips, and every root `d`,
allowed flips lead to a complex with a good set of at most `k` vertices, if the weight of `S` is at most
`3 k + 2` -/
theorem K : KStatement := by
  intro D V _ r S hS d hd k hk
  obtain ⟨G, hG⟩ := Reg.answers (S.A.card + 1) V r S hS (Nat.lt_succ_self _) d hd
  obtain ⟨T, h1, h2⟩ := hG.got
  exact ⟨T, h1, G, hG.card_le hk, h2⟩

end Corners
