module

public import Plane.Placed

/-!
# The same complex with other sides and other names

Not needed to read the final theorem.  `S.Carry S' f c`: the region `S'` is the region `S` once more; `f` is a
bijection from the sides of `S'` to the sides of `S`, and `c` gives the vertices new names.  Then `S'` is a
complex if `S` is one (`Carry.ok`), with the same weight (`Carry.val6`), with exact names (`Carry.exact'`),
and at the same place in the plane (`Carry.placed`).
-/

@[expose] public section

namespace Corners
namespace Reg

structure Carry {D V D' V' : Type} (S : Reg D V) (S' : Reg D' V') (f : D' → D) (c : V → V') : Prop where
  cinj : Function.Injective c
  inj : ∀ x ∈ S'.A, ∀ y ∈ S'.A, f x = f y → x = y
  map : ∀ x ∈ S'.A, f x ∈ S.A
  onto : ∀ y ∈ S.A, ∃ x ∈ S'.A, f x = y
  nxA : ∀ x ∈ S'.A, S'.nx x ∈ S'.A
  nx : ∀ x ∈ S'.A, f (S'.nx x) = S.nx (f x)
  link : ∀ x ∈ S'.A, (S'.Link x ↔ S.Link (f x))
  lk : ∀ x, S'.Link x → f (S'.lk x) = S.lk (f x)
  lk2 : ∀ x ∈ S'.A, S'.lk (S'.lk x) = x
  org : ∀ x ∈ S'.A, S'.org x = c (S.org (f x))
  ang : ∀ x ∈ S'.A, S'.ang x = S.ang (f x)
  dm : ∀ x ∈ S'.A, S'.dm x = S.dm (f x)
  am : ∀ x ∈ S'.A, S'.am x = S.am (f x)

namespace Carry

variable {D V D' V' : Type} [DecidableEq D] [DecidableEq D'] {S : Reg D V} {S' : Reg D' V'}
  {f : D' → D} {c : V → V'} {ln : V → ℕ} {ln' : V' → ℕ}

/-! ## Sums -/

theorem img (h : S.Carry S' f c) : S'.A.image f = S.A := by
  ext y
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact h.map x hx
  · exact h.onto y

theorem sum (h : S.Carry S' f c) {M : Type*} [AddCommMonoid M] {g : D → M} {g' : D' → M}
    (hg : ∀ x ∈ S'.A, g' x = g (f x)) : ∑ x ∈ S'.A, g' x = ∑ y ∈ S.A, g y := by
  rw [← h.img, Finset.sum_image fun x hx y hy e => h.inj x hx y hy e]
  exact Finset.sum_congr rfl hg

theorem sum_filter (h : S.Carry S' f c) {M : Type*} [AddCommMonoid M] {q : D → Prop} {q' : D' → Prop}
    [DecidablePred q] [DecidablePred q'] (hq : ∀ x ∈ S'.A, (q' x ↔ q (f x))) {g : D → M} {g' : D' → M}
    (hg : ∀ x ∈ S'.A, g' x = g (f x)) : ∑ x ∈ S'.A with q' x, g' x = ∑ y ∈ S.A with q y, g y := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine h.sum fun x hx => ?_
  by_cases h1 : q' x
  · rw [ite_eq_left h1, ite_eq_left ((hq x hx).1 h1), hg x hx]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 ((hq x hx).2 h2)]

theorem card_filter (h : S.Carry S' f c) {q : D → Prop} {q' : D' → Prop}
    [DecidablePred q] [DecidablePred q'] (hq : ∀ x ∈ S'.A, (q' x ↔ q (f x))) :
    (S'.A.filter q').card = (S.A.filter q).card := by
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
  exact h.sum_filter hq fun _ _ => rfl

theorem card (h : S.Carry S' f c) : S'.A.card = S.A.card := by
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
  exact h.sum fun _ _ => rfl

theorem wall (h : S.Carry S' f c) {x : D'} (hx : x ∈ S'.A) : S'.Wall x ↔ S.Wall (f x) :=
  ⟨fun h1 => ⟨h.map x hx, fun h2 => h1.2 ((h.link x hx).2 h2)⟩,
    fun h1 => ⟨hx, fun h2 => h1.2 ((h.link x hx).1 h2)⟩⟩

theorem cardW (h : S.Carry S' f c) : S'.W.card = S.W.card :=
  h.card_filter fun x hx => not_congr (h.link x hx)

/-- the weight is the same -/
theorem val6 (h : S.Carry S' f c) : S'.val6 = S.val6 := by
  unfold Reg.val6
  rw [h.card, h.cardW, h.sum h.dm, h.sum h.am]

/-! ## The laws of a complex -/

theorem pvA (h : S.Carry S' f c) {x : D'} (hx : x ∈ S'.A) : S'.pv x ∈ S'.A := h.nxA _ (h.nxA x hx)

theorem pv (h : S.Carry S' f c) {x : D'} (hx : x ∈ S'.A) : f (S'.pv x) = S.pv (f x) := by
  rw [Reg.pv, h.nx _ (h.nxA x hx), h.nx x hx]; rfl

theorem dst (h : S.Carry S' f c) {x : D'} (hx : x ∈ S'.A) : S'.dst x = c (S.dst (f x)) := by
  rw [Reg.dst, h.org _ (h.nxA x hx), h.nx x hx]; rfl

theorem glued (h : S.Carry S' f c) (hG : S.Glued) : S'.Glued where
  nxA := h.nxA
  nx3 x hx := by
    have h1 := h.nxA x hx
    have h2 := h.nxA _ h1
    refine h.inj _ (h.nxA _ h2) _ hx ?_
    rw [h.nx _ h2, h.nx _ h1, h.nx _ hx]; exact hG.nx3 _ (h.map x hx)
  nx1 x hx e := hG.nx1 _ (h.map x hx) (by rw [← h.nx x hx, e])
  lk2 := h.lk2
  ends x hx := by
    rw [h.org _ hx.2.1, h.lk x hx, h.dst hx.1, hG.ends _ ((h.link x hx.1).1 hx)]
  dmW x hx h1 h2 := hG.dmW _ (h.map x hx) (by rw [← h.dm x hx]; exact h1) ((h.link x hx).1 h2)
  amW x hx h1 h2 := hG.amW _ (h.map x hx) (by rw [← h.am x hx]; exact h1) ((h.link x hx).1 h2)

theorem conn (h : S.Carry S' f c) (hC : S.Conn) : S'.Conn := by
  refine ⟨?_, fun B hB hne => Finset.Subset.antisymm hB.1.1 fun y hy => ?_⟩
  · obtain ⟨y, hy⟩ := hC.1
    obtain ⟨x, hx, -⟩ := h.onto y hy
    exact ⟨x, hx⟩
  · have h1 : B.image f = S.A := by
      refine hC.2 _ ⟨⟨fun z hz => ?_, fun z hz => ?_⟩, fun z hz hl => ?_⟩ (hne.image f) <;>
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz <;> have hxA := hB.1.1 hx
      · exact h.map x hxA
      · rw [← h.nx x hxA]; exact Finset.mem_image_of_mem f (hB.1.2 x hx)
      · have h2 := (h.link x hxA).2 hl
        rw [← h.lk x h2]; exact Finset.mem_image_of_mem f (hB.2 x hx h2)
    have h2 := h.map y hy
    rw [← h1] at h2
    obtain ⟨x, hx, e⟩ := Finset.mem_image.1 h2
    rw [← h.inj x (hB.1.1 hx) y hy e]; exact hx

theorem tot (h : S.Carry S' f c) (v : V) : S'.tot (c v) = S.tot v := by
  classical
  rw [Reg.tot_eq, Reg.tot_eq]
  exact h.sum_filter (fun x hx => by rw [h.org x hx, h.cinj.eq_iff]) h.ang

theorem tot_lt (h : S.Carry S' f c) (hS : ∀ v, S.tot v < 2) (w : V') : S'.tot w < 2 := by
  classical
  by_cases h1 : ∃ v, c v = w
  · obtain ⟨v, rfl⟩ := h1; rw [h.tot]; exact hS v
  · have h2 : ∑ x ∈ S'.A with S'.org x = w, S'.ang x = 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_eq_zero fun x hx => ite_eq_right fun h3 => h1 ⟨S.org (f x), ?_⟩
      rw [← h3, h.org x hx]
    rw [Reg.tot_eq, h2]; norm_num

theorem labels (h : S.Carry S' f c) (hl : ∀ v, ln' (c v) = ln v) : S'.labels ln' = S.labels ln := by
  ext i
  rw [Reg.mem_labels, Reg.mem_labels]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨f x, h.map x hx, by rw [h.org x hx, hl]⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := h.onto y hy
    exact ⟨x, hx, by rw [h.org x hx, hl]⟩

theorem exc (h : S.Carry S' f c) (hl : ∀ v, ln' (c v) = ln v) (i : ℕ) : S'.exc ln' i = S.exc ln i := by
  unfold Reg.exc
  refine h.sum_filter (fun x hx => by rw [h.org x hx, hl]) fun x hx => ?_
  rw [h.ang x hx]
  congr 1
  exact if_congr (h.link x hx) rfl rfl

theorem piece (h : S.Carry S' f c) (hl : ∀ v, ln' (c v) = ln v) {o : ℕ} (hP : S.Piece ln o) :
    S'.Piece ln' o where
  toGlued := h.glued hP.toGlued
  conn := h.conn hP.conn
  wall x hx := by
    rw [h.dst hx.1, h.org x hx.1, hl, hl]; exact hP.wall _ ((h.wall hx.1).1 hx)
  flat := by rw [h.card, h.cardW, h.labels hl]; exact hP.flat
  pos x hx := by rw [h.ang x hx]; exact hP.pos _ (h.map x hx)
  sum1 x hx := by
    rw [h.ang x hx, h.ang _ (h.nxA x hx), h.ang _ (h.pvA hx), h.nx x hx, h.pv hx]
    exact hP.sum1 _ (h.map x hx)
  lt2 := h.tot_lt hP.lt2
  hole i hi hio := by
    rw [h.exc hl]; exact hP.hole i (by rw [← h.labels hl]; exact hi) hio

/-- **`S'` is a complex, too.** -/
theorem ok (h : S.Carry S' f c) (hS : S.OK) : S'.OK := by
  obtain ⟨ln, o, hP⟩ := hS
  exact ⟨Function.extend c ln fun _ => 0, o, h.piece (fun v => h.cinj.extend_apply ln _ v) hP⟩

theorem exact' (h : S.Carry S' f c) (hE : S.Exact) : S'.Exact := fun x y hx hy e =>
  h.inj x hx.1 y hy.1 (hE _ _ ((h.wall hx.1).1 hx) ((h.wall hy.1).1 hy)
    (h.cinj (by rw [← h.org x hx.1, ← h.org y hy.1]; exact e)))

/-- **`S'` fills the same part of the plane.** -/
theorem placed (h : S.Carry S' f c) {pt : V → Pt} {pt' : V' → Pt} (hp : ∀ v, pt' (c v) = pt v)
    {Q : Set Pt} (hS : Room.Placed pt S Q) : Room.Placed pt' S' Q := by
  have e : ∀ x ∈ S'.A, pt' (S'.org x) = pt (S.org (f x)) ∧ pt' (S'.dst x) = pt (S.dst (f x)) ∧
      pt' (S'.org (S'.pv x)) = pt (S.org (S.pv (f x))) := fun x hx =>
    ⟨by rw [h.org x hx, hp], by rw [h.dst hx, hp], by rw [h.org _ (h.pvA hx), h.pv hx, hp]⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨e1, e2, e3⟩ := e x hx
    rw [e1, e2, e3]; exact hS.pos _ (h.map x hx)
  · obtain ⟨e1, e2, e3⟩ := e x hx
    rw [h.ang x hx, e1, e2, e3]; exact hS.angle _ (h.map x hx)
  · rw [← hS.fill, ← h.img, Finset.set_biUnion_finset_image]
    refine Set.iUnion₂_congr fun x hx => ?_
    obtain ⟨e1, e2, e3⟩ := e x hx
    rw [Room.tr, Room.tr, e1, e2, e3]

end Carry
end Reg
end Corners
