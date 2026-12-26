module

public import Mathlib.Data.List.GetD
public import Algorithm.Ask
public import Algorithm.Checks
public import Plane.Turned

/-!
# Numbers of corners

Not needed to read the final theorem.  The corner `j` of the polygon `i` has the number `off C i + j`.  From
the numbers of corners `z` alone one gets the tables of the next corner (`nxtL`), of the corner before
(`prvL`), and of the number of the polygon (`polL`).  `Num K p c`: the corners `v` with the places `p v`
have the numbers `c v` in the list `K`.
-/

@[expose] public section

namespace Algorithm

open Corners

/-! ## Tables -/

/-- Blocks of the lengths `z`: entry `j` of block `p` is the start of the block plus `f N j`, where `N` is
the length of the block. -/
def blk (f : ℕ → ℕ → ℕ) (z : List ℕ) : List ℕ :=
  (List.range z.length).flatMap fun p =>
    (List.range (gt z p)).map fun j => (z.take p).sum + f (gt z p) j

/-- The next corner of the same polygon. -/
def nxtL (z : List ℕ) : List ℕ := blk (fun N j => if j + 1 = N then 0 else j + 1) z

/-- The corner before of the same polygon. -/
def prvL (z : List ℕ) : List ℕ := blk (fun N j => if j = 0 then N - 1 else j - 1) z

/-- The number of the polygon of a corner. -/
def polL (z : List ℕ) : List ℕ :=
  (List.range z.length).flatMap fun p => (List.range (gt z p)).map fun _ => p

@[fun_prop] theorem poly_nxtL : Poly nxtL := by poly [nxtL, blk]
@[fun_prop] theorem poly_prvL : Poly prvL := by poly [prvL, blk]
@[fun_prop] theorem poly_polL : Poly polL := by poly [polL]

/-! ## Entries of lists -/

section Lists
variable {α β : Type*} {l l' : List ℕ} {i j n : ℕ}

theorem gt_eq (h : i < l.length) : gt l i = l[i] := List.getD_eq_getElem _ _ h

theorem gt_out (h : l.length ≤ i) : gt l i = 0 := List.getD_eq_default _ _ h

theorem gt_mem (h : i < l.length) : gt l i ∈ l := gt_eq h ▸ List.getElem_mem h

theorem gt_le {B : ℕ} (h : ∀ a ∈ l, a ≤ B) (i : ℕ) : gt l i ≤ B := by
  by_cases hi : i < l.length
  · exact h _ (gt_mem hi)
  · rw [gt_out (not_lt.1 hi)]; exact Nat.zero_le _

theorem ext_gt (h : l.length = l'.length) (h' : ∀ i < l.length, gt l i = gt l' i) : l = l' := by
  refine List.ext_getElem h fun i h1 h2 => ?_
  rw [← gt_eq h1, ← gt_eq h2]; exact h' i h1

/-- An entry of a table. -/
theorem gt_table (f : ℕ → ℕ) (h : i < n) : gt ((List.range n).map f) i = f i := by
  rw [gt_eq (by simpa using h)]; simp

theorem gt_table_out (f : ℕ → ℕ) (h : n ≤ i) : gt ((List.range n).map f) i = 0 :=
  gt_out (by simpa using h)

theorem gt_map (f : α → ℕ) (l : List α) (h : i < l.length) : gt (l.map f) i = f l[i] := by
  rw [gt_eq (by simpa using h)]; simp

/-- Entry `j` of the block `p`, if every element of a list makes a block. -/
theorem flatMap_get (g : α → List β) : ∀ (l : List α) (p : ℕ) (hp : p < l.length) {j : ℕ},
    j < (g l[p]).length →
      (l.flatMap g)[((l.take p).map fun a => (g a).length).sum + j]? = (g l[p])[j]?
  | [], p, hp, _, _ => absurd hp (by simp)
  | a :: l, 0, _, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_left (by simpa using hj)]; simp
  | a :: l, p + 1, hp, j, hj => by
    have h := flatMap_get g l p (by simpa using hp) (j := j) (by simpa using hj)
    rw [List.flatMap_cons, List.getElem?_append_right (by simp; omega)]
    simp only [List.getElem_cons_succ]
    rw [← h]
    congr 1
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
    omega

/-- The same for blocks of equal length `m`. -/
theorem flatMap_get' (g : α → List β) {m : ℕ} (l : List α) (hm : ∀ a ∈ l, (g a).length = m)
    {p : ℕ} (hp : p < l.length) (hj : j < m) : (l.flatMap g)[m * p + j]? = (g l[p])[j]? := by
  have h1 : ((l.take p).map fun a => (g a).length) = List.replicate p m := by
    refine List.eq_replicate_iff.2 ⟨by simp [hp.le], fun b hb => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact hm a (List.mem_of_mem_take ha)
  have h := flatMap_get g l p hp (j := j) (by rw [hm _ (List.getElem_mem hp)]; exact hj)
  rwa [h1, List.sum_replicate, smul_eq_mul, Nat.mul_comm] at h

theorem length_flatMap' (g : α → List β) {m : ℕ} (l : List α) (hm : ∀ a ∈ l, (g a).length = m) :
    (l.flatMap g).length = m * l.length := by
  rw [List.length_flatMap, List.map_congr_left hm]
  simp [Nat.mul_comm]

theorem gi_table (f : ℕ → ℕ) (h : i < n) : gi ((List.range n).map f) i = f i := by
  rw [gi, List.getD_eq_getElem _ _ (by simpa using h)]; simp

theorem gi_eq (h : i < l.length) : gi l i = l[i] := List.getD_eq_getElem _ _ h

end Lists

/-! ## Lengths, and the entries of the blocks -/

theorem length_blk (f : ℕ → ℕ → ℕ) (z : List ℕ) : (blk f z).length = z.sum := by
  have h : (List.range z.length).map (gt z) = z := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact gt_eq h2
  simp only [blk, List.length_flatMap, List.length_map, List.length_range]
  exact congrArg List.sum h

@[simp] theorem length_nxtL (z : List ℕ) : (nxtL z).length = z.sum := length_blk _ z
@[simp] theorem length_prvL (z : List ℕ) : (prvL z).length = z.sum := length_blk _ z

theorem length_polL (z : List ℕ) : (polL z).length = z.sum := by
  have h := length_blk (fun _ _ => 0) z
  simpa only [blk, polL, List.length_flatMap, List.length_map, List.length_range] using h

/-- Entry `j` of block `p`. -/
theorem blk_get (f : ℕ → ℕ → ℕ) (z : List ℕ) {p j : ℕ} (hp : p < z.length) (hj : j < gt z p) :
    gt (blk f z) ((z.take p).sum + j) = (z.take p).sum + f (gt z p) j := by
  have h := flatMap_get
    (fun p => (List.range (gt z p)).map fun j => (z.take p).sum + f (gt z p) j)
    (List.range z.length) p (by simpa using hp) (j := j) (by simpa using hj)
  have h1 : (((List.range z.length).take p).map fun a =>
      ((List.range (gt z a)).map fun j => (z.take a).sum + f (gt z a) j).length) = z.take p := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_take,
      List.getElem_range]
    exact gt_eq _
  rw [h1] at h
  rw [gt_def, List.getD_eq_getElem?_getD, blk, h]
  simp [hj]

/-- Entry `j` of block `p` of the table `polL`. -/
theorem polL_get (z : List ℕ) {p j : ℕ} (hp : p < z.length) (hj : j < gt z p) :
    gt (polL z) ((z.take p).sum + j) = p := by
  have h := flatMap_get (fun p => (List.range (gt z p)).map fun _ => p)
    (List.range z.length) p (by simpa using hp) (j := j) (by simpa using hj)
  have h1 : (((List.range z.length).take p).map fun a =>
      ((List.range (gt z a)).map fun _ => a).length) = z.take p := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_take,
      List.getElem_range]
    exact gt_eq _
  rw [h1] at h
  rw [gt_def, List.getD_eq_getElem?_getD, polL, h]
  simp [hj]

/-! ## Numbers of corners -/

section Numbers
variable {h : ℕ} (C : Fin (h + 1) → Polygon)

/-- The number of the first corner of `C i`. -/
def off (i : Fin (h + 1)) : ℕ := ∑ i' with i' < i, (C i').N

/-- The number of the corner `j` of `C i`. -/
def cnr (i : Fin (h + 1)) (j : ZMod (C i).N) : ℕ := off C i + j.val

variable {C}

/-- The corner with the number `cnr C i j` is the corner `j` of `C i`. -/
theorem corners_cnr (i : Fin (h + 1)) (j : ZMod (C i).N) :
    (corners C)[cnr C i j]? = some ((C i).corner j) := by
  rw [cnr, off, corners_get C i (ZMod.val_lt j), ZMod.natCast_zmod_val]

theorem cnr_lt (i : Fin (h + 1)) (j : ZMod (C i).N) : cnr C i j < ∑ i, (C i).N := by
  rw [← length_corners]
  exact (List.getElem?_eq_some_iff.1 (corners_cnr i j)).1

theorem input_fst : (input C).1 = (List.finRange (h + 1)).map fun i => (C i).N := rfl

theorem sum_input : (input C).1.sum = ∑ i, (C i).N := by rw [input_fst, Fin.sum_univ_def]

/-- The blocks of the polygons follow each other. -/
theorem off_add_le {i i' : Fin (h + 1)} (hi : i < i') : off C i + (C i).N ≤ off C i' := by
  have h1 : (C i).N + off C i =
      ∑ x ∈ insert i (Finset.univ.filter fun x => x < i), (C x).N := by
    rw [Finset.sum_insert (by simp)]; rfl
  rw [add_comm, h1]
  refine Finset.sum_le_sum_of_subset fun x hx => ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with rfl | hx
  · exact hi
  · exact hx.trans hi

/-- Different corners have different numbers. -/
theorem cnr_inj {i i' : Fin (h + 1)} {j : ZMod (C i).N} {j' : ZMod (C i').N}
    (e : cnr C i j = cnr C i' j') : (⟨i, j⟩ : Σ i, ZMod (C i).N) = ⟨i', j'⟩ := by
  have key : ∀ {i i' : Fin (h + 1)} (j : ZMod (C i).N) (j' : ZMod (C i').N), i < i' →
      cnr C i j < cnr C i' j' := by
    intro i i' j j' hi
    have h1 := off_add_le (C := C) hi
    have h2 := ZMod.val_lt j
    unfold cnr; omega
  rcases lt_trichotomy i i' with h1 | h1 | h1
  · exact absurd e (key j j' h1).ne
  · subst h1
    have h2 : j = j' := ZMod.val_injective _ (by unfold cnr at e; omega)
    rw [h2]
  · exact absurd e (key j' j h1).ne'

/-- Every number below `n` is the number of a corner. -/
theorem cnr_surj {k : ℕ} (hk : k < ∑ i, (C i).N) : ∃ i j, cnr C i j = k := by
  classical
  let f : (Σ i, ZMod (C i).N) → Fin (∑ i, (C i).N) := fun e => ⟨cnr C e.1 e.2, cnr_lt _ _⟩
  have hf : Function.Injective f := fun e e' h => cnr_inj (congrArg Fin.val h)
  have hb := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by
    rw [Fintype.card_sigma, Fintype.card_fin]
    exact Finset.sum_congr rfl fun i _ => ZMod.card _⟩
  obtain ⟨e, he⟩ := hb.2 ⟨k, hk⟩
  exact ⟨e.1, e.2, congrArg Fin.val he⟩

theorem getD_cnr (i : Fin (h + 1)) (j : ZMod (C i).N) :
    (corners C).getD (cnr C i j) (0, 0) = (C i).corner j := by
  rw [List.getD_eq_getElem?_getD, corners_cnr]; rfl

theorem length_input_fst : (input C).1.length = h + 1 := by simp [input_fst]

theorem gt_input_fst (i : Fin (h + 1)) : gt (input C).1 i = (C i).N := by
  rw [input_fst, gt_map _ _ (by simpa using Nat.le_of_lt_succ i.2)]; simp

theorem sum_take_input (i : Fin (h + 1)) : ((input C).1.take i).sum = off C i := by
  rw [input_fst, ← List.map_take,
    ← List.sum_toFinset _ ((List.nodup_finRange _).sublist (List.take_sublist _ _)), off]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_take_iff_getElem, List.getElem_finRange]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simp only [List.length_finRange, lt_inf_iff] at ha
    simpa [Fin.lt_def] using ha.1
  · intro hx; exact ⟨x.1, by simpa using hx, by simp⟩

/-- An entry of a table made of the blocks of the polygons. -/
theorem blk_cnr (f : ℕ → ℕ → ℕ) (i : Fin (h + 1)) (j : ZMod (C i).N) :
    gt (blk f (input C).1) (cnr C i j) = off C i + f (C i).N j.val := by
  have h1 := blk_get f (input C).1 (p := i) (j := j.val) (by rw [length_input_fst]; exact i.2)
    (by rw [gt_input_fst]; exact ZMod.val_lt j)
  rwa [sum_take_input, gt_input_fst] at h1

theorem val_succ {N : ℕ} [NeZero N] (j : ZMod N) :
    (j + 1).val = if j.val + 1 = N then 0 else j.val + 1 := by
  have h1 := ZMod.val_lt j
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  split_ifs with h2
  · rw [h2, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- The table of the next corner. -/
theorem nxt_ok (i : Fin (h + 1)) (j : ZMod (C i).N) :
    gt (nxtL (input C).1) (cnr C i j) = cnr C i (j + 1) := by
  rw [nxtL, blk_cnr, cnr, val_succ]

/-- The table of the previous corner. -/
theorem prv_ok (i : Fin (h + 1)) (j : ZMod (C i).N) :
    gt (prvL (input C).1) (cnr C i j) = cnr C i (j - 1) := by
  rw [prvL, blk_cnr, cnr]
  have h1 := val_succ (j - 1)
  rw [sub_add_cancel] at h1
  have h2 := ZMod.val_lt (j - 1)
  split_ifs at h1 ⊢ <;> omega

/-! ## The corners as one finite type -/

/-- The number of a corner. -/
def num (v : Cor C) : ℕ := cnr C v.1 v.2

/-- The corners `v` with the places `p v` have the numbers `c v` in the list `K`. -/
structure Num {V : Type} (K : List Pt) (p : V → Pt) (c : V → ℕ) : Prop where
  inj : Function.Injective c
  lt : ∀ v, c v < K.length
  surj : ∀ k < K.length, ∃ v, c v = k
  get : ∀ v, K.getD (c v) (0, 0) = p v

theorem num_ok : Num (corners C) (pt C) (num : Cor C → ℕ) where
  inj := fun ⟨_, _⟩ ⟨_, _⟩ e => cnr_inj e
  lt v := by rw [length_corners]; exact cnr_lt v.1 v.2
  surj k hk := by
    rw [length_corners] at hk
    obtain ⟨i, j, e⟩ := cnr_surj hk
    exact ⟨⟨i, j⟩, e⟩
  get v := getD_cnr v.1 v.2

/-- The table of the next corner. -/
theorem nxt_num (hd : ∀ i j, i ≠ j → Disjoint (C i).carrier (C j).carrier) (v : Cor C) :
    gt (nxtL (input C).1) (num v) = num ((loops0 hd).σ v) := nxt_ok v.1 v.2

/-- The table of the corner before. -/
theorem prv_num (hd : ∀ i j, i ≠ j → Disjoint (C i).carrier (C j).carrier) (v : Cor C) :
    gt (prvL (input C).1) (num v) = num ((loops0 hd).σ.symm v) := by
  obtain ⟨w, rfl⟩ := (loops0 hd).σ.surjective v
  rw [Equiv.symm_apply_apply]
  change gt (prvL (input C).1) (cnr C w.1 (w.2 + 1)) = cnr C w.1 w.2
  rw [prv_ok, add_sub_cancel_right]

/-- The table of the numbers of the polygons. -/
theorem pol_num (v : Cor C) : gt (polL (input C).1) (num v) = v.1 := by
  have h1 := polL_get (input C).1 (p := v.1) (j := v.2.val) (by rw [length_input_fst]; exact v.1.2)
    (by rw [gt_input_fst]; exact ZMod.val_lt v.2)
  rwa [sum_take_input] at h1

end Numbers

section Count
variable {V : Type} {K : List Pt} {p : V → Pt} {c : V → ℕ}

/-- Counting numbers is counting corners. -/
theorem Num.length_filter [Fintype V] (hN : Num K p c) (f : ℕ → Bool) (q : V → Prop) [DecidablePred q]
    (h : ∀ v, f (c v) = true ↔ q v) :
    ((List.range K.length).filter f).length = (Finset.univ.filter q).card := by
  classical
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), ← Finset.card_image_of_injective _ hN.inj]
  congr 1
  ext k
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨v, rfl⟩ := hN.surj k h1
    exact ⟨v, (h v).1 h2, rfl⟩
  · rintro ⟨v, h1, rfl⟩
    exact ⟨hN.lt v, (h v).2 h1⟩

/-! ### What the three questions say about the corners -/

variable {z : List ℕ}

theorem Num.lX_iff (hN : Num K p c) (a b : V) :
    lX (inputOf z K) (c a) (c b) = true ↔ (p a).1 < (p b).1 := by
  rw [lX_input (hN.lt a) (hN.lt b), hN.get, hN.get]

theorem Num.lY_iff (hN : Num K p c) (a b : V) :
    lY (inputOf z K) (c a) (c b) = true ↔ (p a).2 < (p b).2 := by
  rw [lY_input (hN.lt a) (hN.lt b), hN.get, hN.get]

theorem Num.tn_iff (hN : Num K p c) (a b a' b' : V) :
    tn (inputOf z K) (c a) (c b) (c a') (c b') = true ↔ ToLeft (p a) (p b) (p a') (p b') := by
  rw [tn_input (hN.lt a) (hN.lt b) (hN.lt a') (hN.lt b'), hN.get, hN.get, hN.get, hN.get]

/-- The turn of the triangle `a b d`. -/
theorem Num.tri_iff (hN : Num K p c) (a b d : V) :
    tn (inputOf z K) (c a) (c b) (c a) (c d) = true ↔ 0 < ccw (p a) (p b) (p d) :=
  (hN.tn_iff a b a d).trans toLeft_ccw

end Count

end Algorithm
