module

public import Algorithm.Ask
public import Algorithm.Stack
public import Corners.Dir.Fan

/-!
# The recursion on tables: all functions

Not needed to read the final theorem.  A complex is a list of darts in use and one table with a row for
every dart.  The recursion sees coordinates only through `tn` (the answers of `turn`), in `Cpx.left`.
The functions follow the definitions of `Corners/Core` word for word (`CpxReg.lean` shows it), and they
always try everything: only "polynomial" counts, not the time.

`step` says what to do for one question `(S, d)`, a complex with its root.  There are four kinds of steps:
`linkStep` (a link that cuts the complex into two parts), `cutStep` (some triangles are taken out, their
guards are known), `swapStep` (a fragment is replaced by one triangle), and a move to another complex on
the same darts (at most two flips, and perhaps the mirror image) that is closer to one of the three others.
-/

@[expose] public section

namespace Algorithm

open Corners
open Corners.Dir (rev)

/-! ### 1. The data -/

/-- The row of a dart `x`: the next side of its triangle, its partner, the name of the vertex where it
starts, its direction (two corners), the demands on the wall `x`, the demands at the start of `x`. -/
abbrev Row : Type := ℕ × ℕ × ℕ × (ℕ × ℕ) × ℕ × ℕ

/-- The row of a dart that is not in the table. -/
def blank (x : ℕ) : Row := (x, x, x, (0, 0), 0, 0)

/-- A complex: the darts in use; the rows of all darts `0, 1, …`; is it the mirror image of a complex
in the plane? -/
structure Cpx where
  A : List ℕ
  T : List Row
  o : Bool

namespace Cpx

/-- the three fields, for the measure of the size -/
def toTuple (S : Cpx) : List ℕ × List Row × Bool := (S.A, S.T, S.o)

theorem toTuple_injective : Function.Injective toTuple := by
  rintro ⟨⟩ ⟨⟩ h; simpa [toTuple] using h

instance : Enc Cpx := Enc.of toTuple toTuple_injective

variable (I : Input) (S : Cpx)

def row (x : ℕ) : Row := S.T.getD x (blank x)
/-- the next side of the triangle -/
def n (x : ℕ) : ℕ := (S.row x).1
/-- the partner -/
def l (x : ℕ) : ℕ := (S.row x).2.1
/-- the name of the start -/
def v (x : ℕ) : ℕ := (S.row x).2.2.1
/-- the direction: from the first corner to the second one -/
def u (x : ℕ) : ℕ × ℕ := (S.row x).2.2.2.1
/-- the demands on the wall `x` -/
def e (x : ℕ) : ℕ := (S.row x).2.2.2.2.1
/-- the demands at the start of the wall `x` -/
def a (x : ℕ) : ℕ := (S.row x).2.2.2.2.2
/-- the side before `x` -/
def p (x : ℕ) : ℕ := S.n (S.n x)
/-- the name of the end -/
def w (x : ℕ) : ℕ := S.v (S.n x)

/-! ### 2. Reading -/

def link (x : ℕ) : Bool := decide (x ∈ S.A ∧ S.l x ∈ S.A ∧ S.l x ≠ x)
def wall (x : ℕ) : Bool := decide (x ∈ S.A ∧ ¬ S.link x)
def tri (x : ℕ) : List ℕ := [x, S.n x, S.p x]
/-- `Reg.val6` -/
def val : ℕ :=
  S.A.length + 3 * (S.A.filter fun x => S.wall x).length + 6 * (S.A.map fun x => S.e x).sum +
    12 * (S.A.map fun x => S.a x).sum
def k : ℕ := S.val / 18

/-- **The only question to the input**: does the direction `r` lie to the left of the direction `q`?  In
the mirror image the two change their places. -/
def left (q r : ℕ × ℕ) : Bool := if S.o then tn I r.1 r.2 q.1 q.2 else tn I q.1 q.2 r.1 r.2

/-- A fan begins with the dart `x` and ends with the side `y`: are its angles together less than 180
degrees? -/
def angle (x y : ℕ) : Bool := S.left I (S.u x) (rev (S.u y))

def isMk (x : ℕ) : Bool := decide (S.link x ∧ ¬ S.angle I (S.n (S.l x)) (S.p x))
def flp (x : ℕ) : Bool :=
  decide (S.link x ∧ S.angle I (S.n (S.l x)) (S.p x) ∧ S.angle I (S.n x) (S.p (S.l x)))
def leaf (x : ℕ) : Bool := decide (x ∈ S.A ∧ ((S.tri x).filter fun y => S.link y).dedup.length ≤ 1)
def front (x : ℕ) : Bool := decide (∃ y ∈ S.tri x, 0 < S.e y)
/-- the flip of `x` is possible and allowed (`Reg.Flp`, `Reg.Free`) -/
def may (d x : ℕ) : Bool :=
  decide (S.flp I x ∧ ∀ y ∈ [x, S.l x], d ∉ S.tri y ∧ ¬ S.front y ∧ ¬ S.leaf y)

/-! ### 3. New complexes -/

/-- the same darts in the table, with new rows -/
def put (A : List ℕ) (f : ℕ → Row) : Cpx := ⟨A, (List.range S.T.length).map f, S.o⟩

/-- `Reg.res` -/
def res (B : List ℕ) : Cpx := ⟨B, S.T, S.o⟩

/-- `S.A \ Q` -/
def out (Q : List ℕ) : List ℕ := S.A.filter fun x => decide (x ∉ Q)

/-- `Reg.s1`: this dart becomes `w → z` -/
def s1 (s : ℕ) : ℕ := if S.o then S.l s else s
/-- `Reg.s2`: this dart becomes `z → w` -/
def s2 (s : ℕ) : ℕ := if S.o then s else S.l s

/-- `Reg.flip` -/
def flip (s : ℕ) : Cpx := S.put S.A fun x =>
  (if x = S.n (S.l s) then S.s1 s else if x = S.s1 s then S.p s else if x = S.p s then S.n (S.l s) else
    if x = S.n s then S.s2 s else if x = S.s2 s then S.p (S.l s) else if x = S.p (S.l s) then S.n s else S.n x,
   S.l x,
   if x = S.s1 s then S.v (S.p (S.l s)) else if x = S.s2 s then S.v (S.p s) else S.v x,
   if x = S.s1 s then ((S.u (S.p (S.l s))).1, (S.u (S.p s)).1) else
    if x = S.s2 s then ((S.u (S.p s)).1, (S.u (S.p (S.l s))).1) else S.u x,
   S.e x, S.a x)

/-- does `S.n` have a cycle of length 3 (or 1) at `x`? (`tw3`, `inv3`) -/
def cyc (x : ℕ) : Bool := decide (S.n (S.n (S.n x)) = x)

/-- `Reg.mir` -/
def mir : Cpx := ⟨S.A, (List.range S.T.length).map fun x =>
  (if S.cyc x then S.n (S.n x) else S.n x, S.l x, if S.cyc x then S.v (S.n x) else S.v x, rev (S.u x), S.e x,
    if S.cyc x then S.a (S.n x) else S.a x), !S.o⟩

/-- `Reg.res` and `Reg.more`: the part `B`, with one more demand on every wall in the list `W` and at the
start of every wall in the list `V` -/
def ask (B W V : List ℕ) : Cpx := S.put B fun x =>
  (S.n x, S.l x, S.v x, S.u x, S.e x + W.count x, S.a x + V.count x)

/-- the wall where the fan of `x` begins -/
def home (x : ℕ) : ℕ := (fun y => if S.link y then S.n (S.l y) else y)^[S.A.length] x

/-- **Exact names**: a vertex gets the number of the wall that starts there -/
def renew : Cpx := S.put S.A fun x => (S.n x, S.l x, S.home x, S.u x, S.e x, S.a x)

/-- at most two more demands on one wall, so that the weight is 2 modulo 3 -/
def fill : Cpx :=
  S.ask S.A (List.replicate (((S.val + 11) / 18 * 18 + 6 - S.val) / 6) ((S.A.find? fun x => S.wall x).getD 0)) []

/-- **A new question**: exact names, and a weight that is 2 modulo 3 -/
def new : Cpx := S.renew.fill
def sub (B W V : List ℕ) : Cpx := (S.ask B W V).new

/-! ### 4. Components -/

/-- `Reg.unlink` -/
def unlink (s : ℕ) : Cpx := S.put S.A fun x =>
  (S.n x, if x = s ∨ x = S.l s then x else S.l x, S.v x, S.u x, S.e x, S.a x)
def grow (L : List ℕ) : List ℕ := S.A.filter fun y => decide (∃ z ∈ L, y = z ∨ y = S.n z ∨ y = S.l z)
/-- `Reg.cmp` -/
def comp (x : ℕ) : List ℕ := (fun L => S.grow L)^[S.A.length] [x]
def comps : List (List ℕ) := (S.A.map fun x => S.comp x).dedup

/-! ### 5. The reductions -/

def hit (G : List ℕ) (x : ℕ) : Bool := decide (∃ y ∈ S.tri x, S.v y ∈ G)
/-- `Reg.Sure` -/
def sure (d : ℕ) (Q G : List ℕ) (y : ℕ) : Bool :=
  decide ((y ∈ Q ∧ S.hit G y) ∨ (y ∈ S.A ∧ y ∉ Q ∧ (d ∈ S.tri y ∨ (S.res (S.out Q)).leaf y)))
/-- `Reg.CutOK` -/
def cutOK (d : ℕ) (Q G : List ℕ) : Bool :=
  decide (∀ x ∈ Q, x ∈ S.A ∧ S.n x ∈ Q ∧
    (S.hit G x ∨ (d ∉ S.tri x ∧ ¬ S.leaf x ∧
      ((∃ y ∈ S.tri x, S.flp I y ∧ S.sure d Q G (S.l y)) ∨
        ∃ y ∈ S.tri x, S.isMk I y ∧ S.isMk I (S.l (S.p y)) ∧ S.sure d Q G (S.l y) ∧ S.sure d Q G (S.l (S.p y))))) ∧
    (0 < S.e x → S.v x ∈ G ∨ S.w x ∈ G) ∧ (0 < S.a x → S.v x ∈ G))
/-- the copies of the vertices of `G` in the part `Y`; `Reg.cops` is their number -/
def cops (Y G : List ℕ) : List ℕ := Y.filter fun x => decide ((S.res Y).wall x ∧ S.v x ∈ G)
def share (Y G : List ℕ) : ℕ := ((S.res Y).val + 12 * (S.cops Y G).length + 6) / 18
/-- `Reg.Cheap` -/
def cheap (Q G : List ℕ) : Bool :=
  decide (((S.res (S.out Q)).comps.map fun Y => S.share Y G).sum + G.length ≤
    S.k + ((S.res (S.out Q)).comps.map fun Y => (S.cops Y G).length).sum)
/-- `Reg.full` -/
def full (z : ℕ) : List ℕ := S.A.filter fun x => decide (∃ y ∈ S.tri x, S.v y = z ∧
  ((S.wall (S.n y) ∧ S.e (S.n y) = 0) ∨ 0 < S.e y ∨ 0 < S.e (S.p y)))

/-- one triangle, and every set of its vertices -/
def ones : List (List ℕ × List ℕ) := S.A.flatMap fun c =>
  [[], [S.v c], [S.w c], [S.v (S.p c)], [S.v c, S.w c], [S.v c, S.v (S.p c)], [S.w c, S.v (S.p c)],
    [S.v c, S.w c, S.v (S.p c)]].map fun G => (S.tri c, G.dedup)
/-- `Reg.Tries` -/
def tries : List (List ℕ) := S.A.flatMap fun c => [S.tri c, S.full (S.v c)] ++
  if S.link c then [S.tri c ++ S.tri (S.l c) ++ S.full (S.v (S.p (S.l c)))] else []
/-- all sets of at most two names -/
def pairs : List (List ℕ) := [] :: S.A.flatMap fun x => S.A.map fun y => [S.v x, S.v y].dedup
def cuts : List (List ℕ × List ℕ) := S.ones ++ S.tries.flatMap fun Q => S.pairs.map fun G => (Q, G)
/-- the first cut step that is right and cheap -/
def cut (d : ℕ) : Option (List ℕ × List ℕ) :=
  S.cuts.find? fun q => decide (q.1 ≠ [] ∧ S.cutOK I d q.1 q.2 ∧ S.cheap q.1 q.2)

/-- the part on the side of `x`, if the link `x` is undone -/
def half (x : ℕ) : List ℕ := (S.unlink x).comp x
/-- a link that is the only one between two parts; the weight of the part of `x` is not 1 modulo 3 -/
def bridge : Option ℕ :=
  S.A.find? fun x => decide (S.link x ∧ S.l x ∉ S.half x ∧ (S.res (S.half x)).val % 18 ≠ 0)

/-- `Reg.Red0` -/
def red (d : ℕ) : Bool := S.bridge.isSome || (S.cut I d).isSome

/-! ### 6. Fragments -/

/-- `Reg.WT` -/
def wt (c : ℕ) : Bool := decide (S.wall c ∧ S.e c = 0 ∧ S.link (S.n c) ∧ S.link (S.p c))
/-- `Reg.Jn` -/
def jn (x : ℕ) : Bool := decide (∀ y ∈ S.tri x, S.link y)
/-- `Reg.DFlag` -/
def dflag (d c : ℕ) : Bool :=
  decide (S.wt c ∧ d ∉ S.tri c ∧ S.isMk I (S.p c) ∧ S.isMk I (S.l (S.n c)) ∧ S.jn (S.l (S.p c)) ∧
    d ∉ S.tri (S.l (S.p c)) ∧ ¬ (S.jn (S.l (S.n c)) ∧ d ∉ S.tri (S.l (S.n c))))
/-- `Reg.Inn` -/
def inn (X : List ℕ) (z : ℕ) : Bool := decide (∀ q ∈ X, S.wall q → S.v q ≠ z ∧ S.w q ≠ z)

/-- The kind of a fragment as two numbers: `(0, _)` is `Gate.wall`, `(1, c)` is `Gate.jout c`, all others
are `Gate.jin c`. -/
def behind (d : ℕ) (X : List ℕ) (y : ℕ) (j : ℕ × ℕ) : Bool :=
  if j.1 = 0 then S.wt (S.n (S.l y)) else
  if j.1 = 1 then decide (S.dflag I d j.2 ∧ j.2 ∉ X ∧ y = S.l (S.p (S.l (S.p j.2)))) else
    decide (S.mir.dflag I d j.2 ∧ j.2 ∈ X ∧ y = S.n (S.l (S.n j.2)))

/-- `Reg.Side` -/
def isSide (d : ℕ) (X : List ℕ) (x y : ℕ) (j : ℕ × ℕ) : Bool :=
  decide ((∀ q ∈ X, q ∈ S.A ∧ S.n q ∈ X) ∧ d ∉ X ∧ (∀ q ∈ [x, y], q ∈ X ∧ S.link q ∧ S.l q ∉ X) ∧
    (∀ q ∈ X, S.link q → S.l q ∈ X ∨ q = x ∨ q = y) ∧ x ≠ y ∧ S.w y = S.v x ∧
    (∀ q ∈ X, S.wall q ∧ S.e q = 0 → S.v (S.p q) ≠ S.v x) ∧ S.wt (S.p (S.l x)) ∧ S.behind I d X y j ∧
    (S.res X).val % 18 = (if j.1 = 2 then 6 else 0) + if S.inn X (S.v x) then 0 else 6)

/-- the part on the side of `x`, if the links `x` and `y` are undone -/
def part (x y : ℕ) : List ℕ := ((S.unlink x).unlink y).comp x
def kinds : List (ℕ × ℕ) := (0, 0) :: S.A.flatMap fun c => [(1, c), (2, c)]
/-- all fragments: the part `X`, its two links `x` and `y`, its kind -/
def sides (d : ℕ) : List (List ℕ × ℕ × ℕ × ℕ × ℕ) := S.A.flatMap fun x => S.A.flatMap fun y =>
  (S.kinds.filter fun j => S.isSide I d (S.part x y) x y j).map fun j => (S.part x y, x, y, j)

/-! ### 7. The replacement -/

/-- the wall that starts at `z` -/
def fst (z : ℕ) : ℕ := (S.A.find? fun q => decide (S.wall q ∧ S.v q = z)).getD 0
/-- the wall that ends at `z` -/
def lst (z : ℕ) : ℕ := (S.A.find? fun q => decide (S.wall q ∧ S.w q = z)).getD 0
/-- the vertex `z` is convex -/
def conv (z : ℕ) : Bool := S.angle I (S.fst z) (S.lst z)
/-- the convex vertices of the part `X` -/
def convs (X : List ℕ) : List ℕ := (X.map fun q => S.v q).dedup.filter fun z => (S.res X).conv I z
/-- `Reg.IsRigid` -/
def rigid (X : List ℕ) (x y : ℕ) : Bool :=
  decide ((S.convs I X).length = 3 ∧ S.v x ∈ S.convs I X ∧
    (S.w x ∈ S.convs I X ∨ S.angle I (S.n x) (S.lst (S.w x))) ∧
    (S.v y ∈ S.convs I X ∨ S.angle I (S.fst (S.v y)) (S.p y)))
/-- `Reg.Swap` -/
def swaps (d : ℕ) : List (List ℕ × ℕ × ℕ × ℕ × ℕ) := (S.sides I d).filter fun q =>
  decide (q.1.length ≠ 3 ∧ q.2.2.2.1 ≠ 2 ∧ S.inn q.1 (S.v q.2.1) ∧ S.rigid I q.1 q.2.1 q.2.2.1)

/-- `CapDir`: the direction of the wall of the new triangle -/
def capDir (X : List ℕ) (x y : ℕ) : ℕ × ℕ :=
  if S.angle I ((S.res X).fst (S.w x)) x then S.u ((S.res X).fst (S.w x)) else
  if S.angle I y ((S.res X).lst (S.v y)) then S.u ((S.res X).lst (S.v y)) else ((S.u x).2, (S.u y).1)
/-- `Reg.capReg`: the triangle `(x, S.n x, y)` in place of `X` -/
def cap (X : List ℕ) (x y : ℕ) : Cpx :=
  S.put (S.A.filter fun z => decide (z ∉ X ∨ z = x ∨ z = S.n x ∨ z = y)) fun z =>
    (if z = x then S.n x else if z = S.n x then y else if z = y then x else S.n z, S.l z, S.v z,
      if z = S.n x then S.capDir I X x y else S.u z,
      if z = S.n x then 1 else if z = x ∨ z = y then 0 else S.e z, if z = x ∨ z = S.n x ∨ z = y then 0 else S.a z)
/-- `Reg.capE` -/
def capE (x y : ℕ) : List ℕ :=
  S.tri (S.l x) ++ S.tri (S.l y) ++ if S.jn (S.l y) then S.tri (S.l (S.n (S.l y))) else []

/-! ### 8. The moves and the rank -/

/-- the complexes in `L`, and those with one more flip -/
def more (d : ℕ) (L : List Cpx) : List Cpx :=
  L ++ L.flatMap fun T => (T.A.filter fun x => T.may I d x).map fun x => T.flip x
/-- at most two flips (`ReachN`) -/
def flips (d : ℕ) : List Cpx := more I d (more I d [S])
def moves (d : ℕ) : List Cpx := (S.flips I d).flatMap fun T => [T, T.mir]

/-- the number of darts of the smallest fragment that is not a single triangle -/
def least (d : ℕ) : ℕ :=
  (((S.sides I d).filter fun q => decide (q.1.length ≠ 3)).map fun q => q.1.length).min?.getD (S.A.length + 1)
/-- **What every move makes smaller** -/
def rank (d : ℕ) : ℕ :=
  if S.red I d then 0 else if (S.moves I d).any fun T => T.red I d then 1 else
  if S.swaps I d ≠ [] then 2 else 3 + S.least I d

/-! ### 9. One step -/

/-- the root of the part `B` -/
def root (d : ℕ) (B : List ℕ) : ℕ := if d ∈ B then d else B.headD 0
/-- the answer number `i`, in the names of `S` -/
def old (as : List (List ℕ)) (i : ℕ) : List ℕ := (as.getD i []).map fun z => S.v z
/-- ask the questions `qs`, one after the other, then answer `s` -/
def go (qs : List (Cpx × ℕ)) (as : List (List ℕ)) (s : List ℕ) : Option (Cpx × ℕ) × List ℕ := (qs[as.length]?, s)

/-- the number of demands on the link -/
def linkM (x : ℕ) : ℕ := if (S.res (S.half x)).val % 18 = 6 then 0 else 1
/-- the wall of the part of `x` where the vertex begins that lies in the first answer -/
def linkW (x : ℕ) (G : List ℕ) : ℕ := (S.res (S.half x)).home (if S.v x ∈ G then x else S.n x)
def linkStep (d x : ℕ) (as : List (List ℕ)) : Option (Cpx × ℕ) × List ℕ :=
  go [(S.sub (S.out (S.half x)) (List.replicate (S.linkM x) (S.l x)) [], root d (S.out (S.half x))),
      (S.sub (S.half x) [] (List.replicate (S.linkM x) (S.linkW x (S.old as 0))), root d (S.half x))]
    as (S.old as 0 ++ S.old as 1).dedup

def cutStep (d : ℕ) (Q G : List ℕ) (as : List (List ℕ)) : Option (Cpx × ℕ) × List ℕ :=
  go ((S.res (S.out Q)).comps.map fun Y => (S.sub Y [] (S.cops Y G), root d Y))
    as (G ++ as.flatten.map fun z => S.v z).dedup

/-- the question for what is left without `X` and the triangles behind it, if anything is left -/
def rests (d : ℕ) (X : List ℕ) (x y : ℕ) : List (Cpx × ℕ) :=
  if S.out (X ++ S.capE x y) = [] then [] else
    [(S.sub (S.out (X ++ S.capE x y)) [] [], root d (S.out (X ++ S.capE x y)))]
/-- the smaller of the two parts comes first, and at most twice.  `qx`, `qy`: `X` with a demand on `x`, on
`y`; `q0`: the replacement; the vertex `S.v x` in the answer for `X` makes the replacement superfluous -/
def swapStep (d : ℕ) (X : List ℕ) (x y : ℕ) (as : List (List ℕ)) : Option (Cpx × ℕ) × List ℕ :=
  if 2 * X.length ≤ S.A.length then
    if S.v x ∈ S.old as 0 then
      go ((S.sub X [x] [], y) :: S.rests d X x y) as (S.old as 0 ++ S.old as 1).dedup
    else if S.v x ∈ S.old as 1 then
      go ((S.sub X [x] [], y) :: (S.sub X [y] [], x) :: S.rests d X x y) as (S.old as 1 ++ S.old as 2).dedup
    else
      go [(S.sub X [x] [], y), (S.sub X [y] [], x), ((S.cap I X x y).new, d)] as
        ((if S.w x ∈ S.old as 2 then S.old as 0 else S.old as 1) ++ S.old as 2).dedup
  else
    go (((S.cap I X x y).new, d) ::
        (if S.w x ∈ S.old as 0 then (S.sub X [x] [], y) else (S.sub X [y] [], x)) ::
        if S.v x ∈ S.old as 1 then S.rests d X x y else []) as
      (if S.v x ∈ S.old as 1 then S.old as 1 ++ S.old as 2 else S.old as 0 ++ S.old as 1).dedup

/-- **What to do for the question `(S, d)`**, if `as` are the answers so far -/
def step (I : Input) (q : Cpx × ℕ) (as : List (List ℕ)) : Option (Cpx × ℕ) × List ℕ :=
  match q.1.bridge with
  | some x => q.1.linkStep q.2 x as
  | none => match q.1.cut I q.2 with
    | some c => q.1.cutStep q.2 c.1 c.2 as
    | none =>
      if q.1.rank I q.2 = 2 then match (q.1.swaps I q.2).head? with
        | some t => q.1.swapStep I q.2 t.1 t.2.1 t.2.2.1 as
        | none => (none, [])
      else match (q.1.moves I q.2).find? fun T => decide (T.rank I q.2 < q.1.rank I q.2) with
        | some T => go [(T, q.2)] as (as.getD 0 [])
        | none => (none, [])

end Cpx

/-- **The guards** for the complex `S` with the root `d`, as numbers of corners -/
def solveCpx (I : Input) (S : Cpx) (d : ℕ) : List ℕ :=
  ((solve (Cpx.step I) (S.A.length ^ 3 + S.A.length + 4) (10 * (2 * size S.new + 2) ^ 2) (S.new, d) []).map
    fun z => S.v z).dedup

end Algorithm
