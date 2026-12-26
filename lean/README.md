# Vertex guards in polygons with holes in Lean 4: a complete formal proof

**Theorem** (`Challenge.lean`, `vertex_guards_polygon_with_holes`). Let P be a closed region of the plane bounded by h + 1 pairwise
disjoint simple polygons with n corners altogether. Then at most (n + h) / 3, rounded down, of these corners see all of P.
(Conjecture 5.1 in O'Rourke's book of 1987, usually attributed to T. Shermer.)

**Theorem** (`Challenge.lean`, `vertex_guards_in_polynomial_time`). Such corners can be computed in polynomial time: there are one program for a random access machine and
two numbers c and d such that for every such P the program finds them in at most c · n^d steps. It gets the number h + 1 and the numbers of corners of the polygons
(the corners are numbered along each polygon, one polygon after the other) and may ask three questions: which of two corners has the smaller abscissa, which of two corners has the smaller height, and,
for corners u, v, u', v', whether det(v - u, v' - u') is positive. Every instruction, every test, and every question is one step, whatever the coordinates are,
and the program learns nothing else about the coordinates. No number above c · n^d may appear.
(The paper proves O(n²) steps for its method, Theorem 12.1; Lean does not check that bound.)

* **Complete:** no `sorry` outside `Challenge.lean`, no `native_decide`, no axiom of its own. Axioms used: `propext`, `Classical.choice`, `Quot.sound` (Lean's three standard ones).
* **To read the statements** only `Challenge.lean` is needed (about 240 lines; the first 95 are enough for the first theorem, the rest defines the machine). The same definitions are in `Plane/Statement.lean` and `Algorithm/Machine.lean`, where the proofs use them.
* **Checked:** the files as they are here were built from nothing, Lean's separate checker (`leanchecker`) replayed them, and the axioms were printed (26 December 2026, on a Mac and on Linux); the output of the build is in `build.log`.
  The first theorem: a separate Claude session that had seen only the definitions and the statement compared them with the words. A second one, which had not written the proof either, derived two more versions of the theorem,
  with definitions of its own, from the final theorem, and proved exactly which sets satisfy the hypotheses. That was on 23 December 2026. Since then the combinatorial half of the proof (`Corners/Core/`) was reworked for the second theorem; the statement is the same.
  The second theorem: a separate Claude session that had written neither the machine nor the proof read its statement line by line, and derived from it a version for polygons with holes
  in which the run of a program and the input are defined in another way (the list of the instructions is the same), on 26 December 2026.
  All this is described in `AUDIT.md`; the Lean files are in the folder `Audit/`. These checks were made with Claude (Anthropic). No human expert has read the formal proof yet.

| file or folder | content |
|---|---|
| `Challenge.lean` | the two statements, with a deliberate `sorry` in place of each proof |
| `Solution.lean` | the same statements, proved from `Corners/Main.lean` and `Algorithm/Final.lean` |
| `comparator.json` | tells `lake comparator` to check that statements and proofs agree and which axioms are allowed |
| `formalization.yaml` | sources, earlier work, how the proof was made, limits, state of review |
| `Plane/` | the geometry: every region of the theorem has a triangulation without new corners; its triangles, glued along their sides, belong to the class of the other half; a flip keeps the region covered; triangles with a guard at a corner, and supported triangles, are seen (Section 3 of the paper) |
| `Corners/Core/` | the combinatorial half (`Corners.K` in `End.lean`): a statement about finitely many triangles glued along sides, with an angle at every corner. No points and no plane occur in it. Every complex is solved with answers for smaller ones (Sections 2 and 4 to 11 of the paper) |
| `Corners/Main.lean` | the two halves joined: the first theorem, `Corners.art_gallery_corner_guards` |
| `Corners/Dir/` | directions in place of angles: a sum of angles is compared with 180 degrees by one question about two directions (compare Section 12.1 of the paper) |
| `Algorithm/Machine.lean` | the machine, its input and output, and the statement about polynomial time |
| `Algorithm/` | the proof as a program: a small language with counted costs and its translation into programs of the machine, the triangulation, and the recursion on the glued triangles |
| `Algorithm/Final.lean` | the parts joined: the second theorem, `Algorithm.polynomial` |
| `AUDIT.md`, `Audit/` | do the statements say what the words say? More versions of the theorems with other definitions, a proof of exactly which sets are regions, and tests |

**Build.** Lean `v4.37.1`, Mathlib `v4.37.1`: `lake exe cache get`, then `lake build` (a few minutes after the download). To replay: `lake env leanchecker Corners Plane Algorithm Solution`.
To compare statements and proofs: `lake comparator`, in a fresh clone in which nothing has been built (Linux, with `bubblewrap`). All files use Lean's module system.

**What it does not say.** Lean proves the theorems, but by a route that differs in places from the written proof (Section 13 of the paper lists the main differences): the text of the paper
itself is not checked by Lean. If P is connected, h is the number of holes; that a connected region always consists of one outer polygon and h holes is not proved in Lean.
If P is not connected, h means "number of boundary polygons minus one". Holes that touch each other or the outer boundary are outside the theorems.
That some polygons need this many guards is known from the literature and not part of the Lean proof.
The second theorem says that a program exists. The proof builds it, but it is not meant to be run, and c and d are not worked out. It is neither the program in the folder `algorithm/` of this repository
nor the method of Section 12 step by step: it goes through plain lists, tries many sets of triangles, and makes all tests again after every flip. So Lean does not verify Section 12 or the folder `algorithm/`.
The coordinates are real numbers. Nothing is said about the time in terms of the digits of integer coordinates.

## How the Lean files are ordered

The proof of the first theorem has two halves. `Corners/Core/` proves a statement about glued triangles (`KStatement`, Theorem 2.8 of the paper). `Plane/` derives the theorem about polygons from it.
`Algorithm/` uses both halves for the second theorem. To see the whole before the details, read in this order:

1. `Challenge.lean`: the theorems. `Plane/Statement.lean` has the same definitions of polygon and region, and the first theorem under the name `MainStatement`; `Algorithm/Machine.lean` has the machine, and the second theorem under the name `PolynomialStatement`.
2. `Corners/Main.lean`: the last line of the proof of the first theorem, `main_of_K K`.
3. `Corners/Core/Defs.lean`: the words of the combinatorial half. The comment at the top translates the names in the code into the words of the paper. The main definitions are `Reg` (triangles glued along sides), `Reg.Piece` (a complex), `Reg.flip`, `Reg.Good` (a good set) and `Reg.Kf` (what is proved for one complex).
4. `KStatement`, the last definition in `Corners/Core/K.lean`.
5. `Plane/Final.lean`: `main_of_K`, from `KStatement` to polygons.
6. `Corners/Core/Red.lean`: the steps that lead to smaller complexes, and `Corners/Core/End.lean`: the last steps of the proof of `KStatement`. The comment at the top of `End.lean` shows what the files before it are for.
7. `Algorithm/Final.lean`: the function `guards`, which puts the parts of the program together, and the proof that it finds the right corners (`guards_ok`).

Every file begins with a comment that says what it proves and, where there is one, names the lemma of the paper. In every table, each file uses only files that stand before it, and files of these folders:
`Plane/` uses `Corners/Core/Defs.lean`, `Corners/Dir/` uses `Corners/Core/` and `Plane/`, and `Algorithm/` uses all three.

**`Corners/Core/`**, in the order of Sections 2 and 4 to 11 of the paper. The paper takes a smallest counterexample and shows that there is none. The formal proof shows that, after some flips,
one of a few steps leads from every complex to smaller ones, and that answers for these can be put together; the program makes the same steps. From `Small.lean` on, `S` is nearly always a complex to which none of the first steps, the *reductions*, applies (`Min`).

| files | what they prove, and under which names | in the paper |
|---|---|---|
| `Defs`, `Reg` | definitions; how weights add up when a region is cut (`val6_split`) | Definitions 2.1 and 2.7, equation (2.3) |
| `Lines`, `PieceA`, `PieceB` | boundary curves (`euler_le`, `cut_parity`); the sum of the turnings (`Piece.gauss`); a connected part of a complex is a complex (`Piece.part`); there are at least three convex vertices (`Piece.convex3`) | Lemmas 2.2, 2.3, 2.4, 5.2 |
| `Flip` | a flip gives a complex again (`Piece.flip`) with the same weight (`val6_flip`) | Lemma 2.6 |
| `K` | the statement `KStatement`; flips in a part are flips of the whole (`Kf.lift`) | Theorem 2.8, the statement |
| `Row`, `Mirror` | the fan of a vertex (`Piece.exists_row`); the mirror image, for "by symmetry" (`Kf.of_mir`) | Lemma 4.5(c) |
| `Ans`, `Red`, `Comps` | what an answer for a complex is (`Ans`); the reductions (`Red`): one triangle, a part with at most one link to the rest, or a cut step, in which some triangles are taken out and some vertices become guards; the components that are left | |
| `Small`, `RowMin` | first properties of a complex to which no reduction applies (`Base.two_exits`, `Base.no_am`, `Min.no_double`) | Lemmas 4.2, 4.4, 4.5, Corollary 4.3 |
| `Sound` | the reductions are right: answers for the smaller complexes give an answer for the whole (`Got.glue`, `Ans.cut`, `Red.solve`) | Lemma 4.1; the cut step stands in place of Lemma 4.6 |
| `Posts`, `Run`, `Windows`, `Lobes`, `Count`, `Fan`, `Values`, `Chain` | a fan is taken out: if this step is not a reduction, the number of components is known (`Count.card`), and their places in the fan, too (`Min.windows`); the plain triangles with a common apex and the components between them (`Min.chain`, `Min.one_line`) | Proposition 5.3, Corollary 5.4, Lemma 5.5; the count stands in place of Lemma 5.1 |
| `Drop`, `Flag`, `FlagB` | one plain triangle is taken out (`Base.T1`, `Base.T2`); critical pairs (`FFlag`, `DFlag`), their targets (`DFlag.windows`), and the triangle behind them (`Min.behind`) | Lemma 4.7, Definition 4.8, Proposition 5.6, Lemma 5.8 |
| `SideDefs`, `SideLobe`, `SideIn`, `SideFacts`, `SideCap` | fragments (`Side`) and their first properties; the smallest fragment that is not trivial (`MinSide`) | Corollary 5.7, Lemmas 6.1 and 6.3 |
| `SideWords`, `SideChain`, `SideCount`, `SideAll`, `SideFlip`, `SideTurn`, `SideTwo`, `SideFlag`, `SideMin`, `Side` | the smallest fragment that is not trivial (`MinS`: of `S` or of its mirror image): its exceptions, flips in it, and critical pairs in it (`MinSide.first_count`, `MinSide.flip`, `MinSide.inside`); `Side` sums up what the later files use | Lemmas 4.9, 6.4, 6.5, 6.6, 6.7, 11.1 |
| `NetDefs`, `NetCount`, `NetMir`, `NetInner`, `NetPay`, `Net` | charges (`net`): none is negative (`Min.net_nonneg`), their sum (`Min.net_sum`), convex vertices (`MinS.pay`) | Section 7 |
| `OuterTwo`, `OuterA`, `OuterJin`, `OuterB`, `OuterC`, `OuterD`, `Outer` | the smallest fragment is not a Z (`MinSide.not_jin`), and it is inner (`MinSide.inner`) | Section 8 |
| `RigidDefs`, `RigidGate`, `RigidTurn`, `RigidLink`, `RigidBeta`, `RigidBetaD`, `RigidFA`, `RigidFB`, `RigidIdle`, `Rigid` | it is rigid (`MinS.rigid`) | Section 9 |
| `CapDefs`, `CapRest`, `CapReg`, `CapOk`, `CapLift`, `CapBack`, `CapLean`, `CapGlue`, `CapSolve`, `CapAlone`, `Cap` | the replacement: a rigid fragment is replaced by one triangle, and answers for the smaller complexes give an answer for the whole (`Swap.solve`) | Section 10 |
| `End` | after at most two flips there is a reduction or a smaller fragment that is not trivial, or a fragment can be replaced (`round`); no critical pair is left (`Min.no_fflag`, `Min.no_dflag`); answers for all complexes, by induction on the number of triangles (`answers`); the theorem (`K`) | Proposition 6.2, Section 11, Theorem 2.8 |
| `Steps` | the same steps as the program makes them: the questions are complexes, they are smaller, and the answers fit together (`cut_ok`, `link_right`, `Swap.lt`) | |

**`Plane/`**, Section 3 of the paper. The Jordan curve theorem is not used; its place is taken by a count of the edges below a point.

| files | what they prove, and under which names | in the paper |
|---|---|---|
| `Statement` | `Polygon`, `IsRegion`, `MainStatement` | Theorem 1.2, the statement |
| `Tri`, `Plane`, `Wind` | signed area (`ccw`); "almost all points"; the signed number of edges below a point (`wind`) | |
| `Near`, `Rim`, `Next`, `Peel`, `Overlap`, `Step`, `PeelRim`, `Tiling`, `Faces`, `Sides` | triangles are cut off one after the other until nothing is left (`Rim.exists_ear`, `Rim.peel`, `Rim.tiling`); how the triangles meet (`Tiling.meet`) | Lemma 3.1, proved in another way |
| `Loops`, `Turned`, `Region`, `Triangulation` | the polygons are directed so that the region is on the left (`IsRegion.loops`); every region has a triangulation (`room_has_triangulation`) | Lemma 3.1 |
| `Right`, `Planar`, `Angle`, `Corner`, `Part`, `Count`, `Pieces`, `Number` | the number of triangles, the angle of the region at a corner, and the connected components (`count_pieces`) | conditions (C1) to (C3) of Definition 2.1 |
| `Kinds`, `Holes`, `Room` | the outer polygon and the holes, and the angles along them; each component of a triangulated region is a complex (`piece_ok`) | Lemma 3.2 |
| `Turn`, `Keep`, `Quad`, `Placed`, `Sight` | after a flip the triangles still lie in the plane and cover the same region (`Placed.turn`); a good set sees every point (`Placed.sees`) | Lemmas 3.2 and 3.3 |
| `Final` | `main_of_K` | Theorem 1.2 follows from Theorem 2.8 |

**`Corners/Dir/`**. The program adds no angles. Every side of a triangle has a direction, given by two corners, and the question whether a determinant is positive decides whether a sum of angles is less than 180 degrees.

| files | what they prove, and under which names | in the paper |
|---|---|---|
| `Fan` | the test for consecutive triangles around a vertex (`Dirs.fan_lt`); flips, parts, and mirror images keep the directions (`HasDirs.flip`) | compare Lemma 12.2(a) |
| `Cap` | the triangle that replaces a rigid fragment gets directions that fit (`HasDirs.cap`) | compare Lemma 12.2(b) |

**`Algorithm/`**. The program follows the formal proof and not Section 12 of the paper. Only "polynomial" counts here, so it always takes the simplest way and never the fastest one.

| files | what they prove, and under which names | in the paper |
|---|---|---|
| `Machine`, `Checks` | the machine (`Prog`, `Run`), its input and output (`start`, `GoodOutput`), and the statement `PolynomialStatement`; checks of these words (`Run.unique`, `Run.bounded`, `toLeft_iff`), and the second theorem implies the first (`main_of_polynomial`) | compare Theorem 12.1: c · n^d in place of O(n²), two more questions (abscissa, height), and the direction of the polygons is not given |
| `Code`, `MachineLemmas`, `Compile` | a small language for functions on numbers, pairs, and lists, with counted costs (`Code`, `Poly`), and its translation into programs of the machine (`compile_makes`) | |
| `PolyLemmas1`, `PolyLemmas2`, `PolyLemmas3`, `PolyLemmas4`, `PolyLemmas`, `PolyExamples` | which functions have a polynomial cost (`Poly`), and a tactic, `poly`, that puts these lemmas together | |
| `Stack`, `StackExamples` | recursion, carried out with a stack (`Poly.solve`, `solve_right`) | |
| `Reduce` | it is enough to find a function of polynomial cost that picks the right corners (`polynomial_of`) | |
| `Ask`, `Number`, `Below`, `Ways`, `WaysOK` | the three questions; the numbers of the corners; on which side of each polygon the region lies (`ways_ok`) | |
| `Ears`, `EarsOK` | the triangulation: triangles are cut off one after the other (`triang`, `triang_ok`) | Lemma 3.1 |
| `Cpx`, `CpxPoly` | complexes as tables, and the recursion that solves them (`Cpx.step`, `solveCpx`); its cost is polynomial (`solveCpx_poly`) | compare Section 12 |
| `Glue`, `Carry`, `CpxReg`, `GlueOK` | the triangles are glued, and every component of the region becomes a complex (`carry_ok`, `fresh_ok`); the tests on the tables are the definitions of `Corners/Core/` (`Cpx.reg`) | Lemma 3.2 |
| `CpxCost`, `CpxComp`, `CpxNew`, `CpxRed`, `CpxSwap`, `CpxMove`, `SolveCpx` | the steps of the recursion: their costs (`Cpx.cost`), the reductions (`Cpx.red_of`), the replacement (`Cpx.swap_ends`), and the flips (`Cpx.exists_move`); the recursion gives an answer (`solveCpx_spec`) | compare Section 12 |
| `Final` | the parts joined (`guards`, `guards_ok`); the second theorem (`polynomial`) | compare Theorem 12.1 |
