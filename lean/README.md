# Vertex guards in polygons with holes in Lean 4: a complete formal proof

**Theorem** (`Challenge.lean`, `vertex_guards_polygon_with_holes`). Let P be a closed region of the plane bounded by h + 1 pairwise
disjoint simple polygons with n corners altogether. Then at most (n + h) / 3, rounded down, of these corners see all of P.
(Conjecture 5.1 in O'Rourke's book of 1987, usually attributed to T. Shermer.)

* **Complete:** no `sorry` outside `Challenge.lean`, no `native_decide`, no axiom of its own. Axioms used: `propext`, `Classical.choice`, `Quot.sound` (Lean's three standard ones).
* **To read the statement** only `Challenge.lean` is needed (about 90 lines; definitions of polygon and region, and the theorem). The same definitions are in `Plane/Statement.lean`, where the proof uses them.
* **Checked** on 23 December 2026: built from source, exit code 0; Lean's separate checker (`leanchecker`) replayed every module of the copy of that time, exit code 0 (Mathlib's compiled files were trusted).
  A separate Claude session that had seen only the definitions and the statement compared them with the words. A second one, which had not written the proof either, derived two more versions of the theorem,
  with definitions of its own, from the final theorem, and proved exactly which sets satisfy the hypotheses (`AUDIT.md`, folder `Audit/`). It used the compiled files. Since the first build the comments were revised, and one part of the core (`RigidIdle.lean`, now with `RigidFA.lean` and `RigidFB.lean`) was exchanged for another proof of the same lemmas.
  The files as they are here were built from nothing and replayed on 23 December 2026, on a Mac and on Linux, and the axioms were printed again; the output of the build is in `build.log`. These checks were made with Claude (Anthropic).
  No human expert has read the formal proof yet.

| file or folder | content |
|---|---|
| `Challenge.lean` | the statement, with a deliberate `sorry` in place of the proof |
| `Solution.lean` | the same statement, proved from `Corners/Main.lean` |
| `comparator.json` | tells `lake comparator` to check that the two statements agree and which axioms are allowed |
| `formalization.yaml` | sources, earlier work, how the proof was made, limits, state of review |
| `Plane/` | the geometry: every region of the theorem has a triangulation without new corners; its triangles, glued along their sides, belong to the class of the other half; a flip keeps the region covered; triangles with a guard at a corner, and supported triangles, are seen (Section 3 of the paper) |
| `Corners/Core/` | the combinatorial half (`Corners.K` in `End.lean`): a statement about finitely many triangles glued along sides, with an angle at every corner. No points and no plane occur in it. Proved with a smallest counterexample (Sections 2 and 4 to 11 of the paper) |
| `Corners/Main.lean` | the two halves joined: the final theorem `Corners.art_gallery_corner_guards` |
| `AUDIT.md`, `Audit/` | does the statement say what the words say? Two more versions of the theorem with other definitions, a proof of exactly which sets are regions, and tests |

**Build.** Lean `v4.37.1`, Mathlib `v4.37.1`: `lake exe cache get`, then `lake build` (about two minutes on a recent laptop, after the download). To replay: `lake env leanchecker Corners Plane Solution`.
To compare statement and proof: `lake comparator`, in a fresh clone in which nothing has been built (Linux, with `bubblewrap`). All files use Lean's module system.

**What it does not say.** Lean proves the theorem, but by a route that differs in places from the written proof (Section 12 of the paper lists the main differences): the text of the paper
itself is not checked by Lean. If P is connected, h is the number of holes; that a connected region always consists of one outer polygon and h holes is not proved in Lean.
If P is not connected, h means "number of boundary polygons minus one". Holes that touch each other or the outer boundary are outside the theorem.
That some polygons need this many guards is known from the literature and not part of the Lean proof.

## How the Lean files are ordered

The proof has two halves. `Corners/Core/` proves a statement about glued triangles (`KStatement`, Theorem 2.8 of the paper). `Plane/` derives the theorem about polygons from it.
To see the whole before the details, read in this order:

1. `Challenge.lean`: the theorem. `Plane/Statement.lean` has the same definitions, and the theorem under the name `MainStatement`.
2. `Corners/Main.lean`: the last line of the proof, `main_of_K K`.
3. `Corners/Core/Defs.lean`: the words of the first half. The comment at the top translates the names in the code into the words of the paper. The main definitions are `Reg` (triangles glued along sides), `Reg.Piece` (a complex), `Reg.flip`, `Reg.Good` (a good set) and `Reg.Kf` (what is proved for one complex).
4. `KStatement`, the last definition in `Corners/Core/K.lean`.
5. `Plane/Final.lean`: `main_of_K`, from `KStatement` to polygons.
6. `Corners/Core/End.lean`: the last steps of the proof of `KStatement`. It shows what the files before it are for.

Every file begins with a comment that says what it proves and, where there is one, names the lemma of the paper. In both tables, each file uses only files that stand before it (`Plane/` also uses `Defs.lean`).

**`Corners/Core/`**, in the order of Sections 2 and 4 to 11 of the paper. From `Small.lean` on, `S` is nearly always a smallest counterexample (`Min`).

| files | what they prove, and under which names | in the paper |
|---|---|---|
| `Defs`, `Reg` | definitions; how weights add up when a region is cut (`val6_split`) | Definitions 2.1 and 2.7, equation (2.3) |
| `Lines`, `PieceA`, `PieceB` | boundary curves (`euler_le`, `cut_parity`); the sum of the turnings (`Piece.gauss`); a connected part of a complex is a complex (`Piece.part`); there are at least three convex vertices (`Piece.convex3`) | Lemmas 2.2, 2.3, 2.4, 5.2 |
| `Flip` | a flip gives a complex again (`Piece.flip`) with the same weight (`val6_flip`) | Lemma 2.6 |
| `K` | the statement `KStatement`; flips in a part are flips of the whole (`Kf.lift`) | Theorem 2.8, the statement |
| `Small`, `Serve` | first properties of a smallest counterexample (`Min.solve`, `Min.two_exits`, `Min.no_double`); guards for a group of parts (`Min.serve`) | Lemmas 4.1 to 4.6 |
| `Row`, `Mirror`, `RowMin`, `Groups` | the fan of a vertex (`Piece.exists_row`); the mirror image, for "by symmetry" (`Kf.of_mir`); `Groups` is `Min.serve_all` in another form | Lemmas 4.5(c) and 4.6 |
| `Posts`, `Run`, `Cut`, `Windows`, `Lobes`, `Values`, `Chain` | a fan is taken out: the plain triangles with a common apex and the components between them (`Min.step`, `Min.chain`, `Min.one_line`) | Lemma 5.1, Proposition 5.3, Corollary 5.4, Lemma 5.5 |
| `Drop`, `Flag`, `FlagB` | one plain triangle is taken out (`Min.T1`, `Min.T2`); critical pairs (`FFlag`, `DFlag`), their targets (`DFlag.windows`), and the triangle behind them (`Min.behind`) | Lemma 4.7, Definition 4.8, Proposition 5.6, Lemma 5.8 |
| `SideDefs`, `SideLobe`, `SideIn`, `SideFacts`, `SideCap` | fragments (`Side`) and their first properties; the smallest fragment that is not trivial (`MinSide`) | Corollary 5.7, Lemmas 6.1 and 6.3 |
| `SideChain`, `SideCount`, `SideFlip`, `SideWords`, `SideTurn`, `SideTwo`, `SideFlag`, `SideAll`, `SideMin`, `Side` | the smallest fragment that is not trivial (`MinS`: of `S` or of its mirror image): its exceptions, flips in it, and critical pairs in it (`MinSide.first_count`, `MinSide.flip`, `MinSide.inside`); `Side` sums up what the later files use | Lemmas 4.9, 6.4, 6.5, 6.6, 6.7, 11.1 |
| `NetDefs`, `NetCount`, `NetMir`, `NetInner`, `NetPay`, `Net` | charges (`net`): none is negative (`Min.net_nonneg`), their sum (`Min.net_sum`), convex vertices (`MinS.pay`) | Section 7 |
| `OuterTwo`, `OuterA`, `OuterJin`, `OuterB`, `OuterC`, `OuterD`, `Outer` | the smallest fragment is not a Z (`MinSide.not_jin`), and it is inner (`MinSide.inner`) | Section 8 |
| `RigidDefs`, `RigidGate`, `RigidTurn`, `RigidLink`, `RigidBeta`, `RigidBetaD`, `RigidFA`, `RigidFB`, `RigidIdle`, `Rigid` | it is rigid (`MinS.rigid`) | Section 9 |
| `CapDefs`, `CapRest`, `CapReg`, `CapOk`, `CapLift`, `CapBack`, `CapLean`, `CapGlue`, `CapSolve`, `CapAlone`, `Cap` | a rigid fragment can be replaced by one triangle, which is a contradiction (`MinSide.cap_false`) | Section 10 |
| `End` | every fragment without the root is trivial (`Min.sides_cap`); no critical pair is left (`Min.no_fflag`, `Min.no_dflag`); the theorem (`K`) | Proposition 6.2, Section 11, Theorem 2.8 |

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
