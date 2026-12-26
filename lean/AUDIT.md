# Audit of the formal statements

Lean checks that a proof is correct. It cannot check that a formal statement says what the words of the theorem say. This file is about that question only.
Sections 1 to 6 are about the first theorem (at most (n + h) / 3 corners see all of P), Section 7 is about the second one (such corners can be computed in polynomial time).
Here, as in most of the Lean files on polygons, "corner" is the word for a vertex of a polygon.

**Verdict: faithful, with remarks.** Both formal statements say what the words say. The remarks in Section 6 and at the end of Section 7 are about wording and scope.
Nothing was found in which a formal statement is weaker than the words.

**Who made it.** There were two audits of the first theorem, both on 23 December 2026. Both were made by Claude (Anthropic), a language model, in two separate sessions that had not
written the proof. The first session read only the file with the statement. The second session formed its opinion from the same file before it read the report of
the first. Then it wrote definitions of its own and proved in Lean three things that the first audit had left to arguments by hand: that every polygon with holes
satisfies the hypotheses, which sets satisfy them, and an example with slanted edges. This text joins the two reports. It was also written by Claude.
The second theorem was added on 26 December 2026. Its statement was read on that day by one more session of Claude, which had written neither the machine nor the proof (Section 7).
**No human expert has read the formal proof or this audit.**

**What was audited.** For the first theorem, the statement `Corners.MainStatement` in `Plane/Statement.lean`. The final theorem `Corners.art_gallery_corner_guards` in `Corners/Main.lean` has exactly this type.
`Challenge.lean` has the same definitions and the same statement; there the theorem is called `vertex_guards_polygon_with_holes`. For the second theorem, the statement `Algorithm.PolynomialStatement` in `Algorithm/Machine.lean`;
`Algorithm.polynomial` in `Algorithm/Final.lean` has exactly this type, and in `Challenge.lean` the theorem is called `vertex_guards_in_polynomial_time`. `Plane/Statement.lean` and `Challenge.lean` import only
Mathlib, and `Algorithm/Machine.lean` imports only `Plane/Statement.lean`, so nothing in the other files can change their meaning.

SHA-256 of the released files:

* `Plane/Statement.lean`: `e8263d3499efce270f95b3d06c81da0556afd59306b4390a97393f4d8f8ae1ee`
* `Corners/Main.lean`: `3e41239c53986f164db38d5aef29fe56121e48f1d1f039a0ade25d09520e1b1c`
* `Algorithm/Machine.lean`: `bca47525dad7665cc429d455468784bad4d2becbf0698ab21fc1c65182f0e605`
* `Challenge.lean`: `d289d059f6f45b66d95d90ac36df2ff327ad6671d2ef5c924896252e8a3f64bd`

## 1. What the first statement says

> Let P be a compact set in the plane that is the closure of its interior and whose boundary is the union of h + 1 pairwise disjoint simple polygons with n corners
> altogether. Corners of 180 degrees are allowed and counted. Then there is a set of at most floor((n + h) / 3) corners of these polygons such that every point x of P is joined to one of
> them by a segment that lies in P.

| Lean | In words | Against the usual meaning |
|---|---|---|
| `Pt := ℝ × ℝ` | the plane | equal. Mathlib's distance on `ℝ × ℝ` is not the Euclidean one, but only segments and open, closed, and bounded sets are used here, and these are the usual ones (proved in `Audit/OwnPolygon.lean` and `Audit/OwnTheoremA.lean`) |
| `Polygon.N`, `pos` | the number of corners, not 0 | without "not 0", `ZMod 0` would be the whole numbers, that is, an endless chain |
| `corner : ZMod N → Pt` | the corners, numbered around a circle; after the last one comes the first | equal. Both directions are allowed |
| `ne_next` | an edge has two different ends | equal |
| `consecutive` | two edges in a row have only their common corner in common | equal. A corner of 180 degrees is allowed; an edge that runs back over the one before it is not |
| `simple` | edges that are not neighbors have no common point | with the two conditions above: a simple closed polygon |
| small `N` | `N` is at least 3, and the corners are different points | proved: `Polygon.three_le`, `Polygon.corner_injective` in `Audit/Example.lean`. If `N = 3`, the corners do not lie on a line, because two edges would overlap (by hand) |
| `edge`, `carrier` | the segment between two corners; the closed curve | equal |
| `IsRegion.disjoint` | two different polygons have no common point | equal to "pairwise disjoint". Polygons that touch in one point are excluded |
| `IsRegion.compact` | P is bounded and closed | equal to "bounded", since "closed" follows from the next line |
| `IsRegion.regular` | P is the closure of its interior | equal |
| `IsRegion.boundary` | the boundary of P is the union of the h + 1 polygons | equal. None of them is named as the outer one |
| connected | not asked for | more general (Section 6, remark 1) |
| `∃ i j, g = (C i).corner j` | every guard is a corner of one of the polygons, those of the holes included | equal |
| `G.card ≤ ((∑ i, (C i).N) + h) / 3` | there are at most floor((n + h) / 3) guards | equal. `/` is division of natural numbers, rounded down; h is added once |
| `segment ℝ g x ⊆ P` | the closed segment from g to x lies in P | equal. It may touch the boundary and pass through corners |
| `∀ x ∈ P, ∃ g ∈ G, ...` | the guards together see every point of P, also those on the boundary | equal |

Corners of different polygons of a region are different points (`IsRegion.corner_ne` in `Audit/Example.lean`). So n counts points, and no corner is counted twice.
No general position is assumed: three or more corners may lie on a line.

The paper defines a polygon with h holes as a bounded, connected set P that is the closure of its interior and whose boundary consists of h + 1 pairwise disjoint simple polygons, an outer
polygon and h holes inside it. By this definition every such P satisfies `IsRegion`. So the main theorem of the paper is a special case of the formal statement.

## 2. The first statement with other definitions

The second session wrote two more versions of the theorem. Their definitions do not use those of `Plane/Statement.lean`. Both versions start from `Own.Poly` in
`Audit/OwnPolygon.lean`, a simple polygon as in a textbook: n ≥ 3 different points; neighboring edges meet only in their common corner, other edges do not meet.

**Version A** (`OwnA.Statement` in `Audit/OwnTheoremA.lean`) has the same content as `MainStatement`, but everything is written out: segments as points (1 - t) g + t x, interior, closure,
boundary, and "bounded" with Euclidean disks, the bound as the floor of the real number (n + h) / 3, and a guard as a pair (polygon k, corner i).

**Version B** (`OwnB.Statement` in `Audit/OwnTheoremB.lean`) builds the region. There are a simple outer polygon and h simple polygons, the holes. Every hole lies strictly inside the outer polygon, the holes do not
meet, and none lies inside another one. P consists of the points on or inside the outer polygon that are not strictly inside a hole. Nothing is said about closure, interior, or
boundary. "Inside" means: the point is not on the polygon, and the horizontal ray from it to the right crosses an odd number of edges, where the lower end of an edge counts, the upper end does not, and
horizontal edges never count. In `OwnB.StatementJ` (`Audit/OwnJordan.lean`), "inside" means instead: the point is not on the polygon, and the connected component of the plane without the polygon that contains it is
bounded.

What is proved without the final theorem:

| Name | What it says |
|---|---|
| `Own.Poly.toPkg`, `Own.ofPkg` | every `Own.Poly` is a `Corners.Polygon`, and every `Corners.Polygon` is an `Own.Poly`, with the same number of corners, the same corners, and the same curve |
| `OwnA.region_iff` | for polygons with the same curves, "region" in version A and `IsRegion` are equivalent |
| `OwnA.statement_of_main`, `OwnA.main_of_statement` | version A follows from `MainStatement`, and `MainStatement` follows from version A |
| `OwnB.Room.isRegion` | every P of version B satisfies `IsRegion` |
| `OwnB.statement_of_main` | version B follows from `MainStatement` |
| `OwnB.inside_iff_enclosed` | Jordan's theorem for polygons: the two meanings of "inside" agree |

From these and from the final theorem follow `OwnA.statement_true` (version A), `OwnB.statement_true` (version B), and `OwnB.statement_jordan` (version B with the second meaning of "inside").

Two cautions. First, `OwnA.statement_iff_main` says that version A and `MainStatement` are equivalent. As a bare "if and only if" between two true statements this would say nothing; its content is in the proofs, which rest on `toPkg`, `ofPkg`,
and `region_iff` and do not use the final theorem. Second, version B is only a consequence. `MainStatement` was not derived from it, since `MainStatement` also allows regions that are not connected.

`OwnB.Room.isRegion` is the direction that matters most. It says that the hypotheses of the formal theorem leave out no polygon with holes in the sense of version B.

## 3. Exactly which sets are regions

`OwnB.isRegion_iff` (`Audit/SameClass.lean`): `IsRegion C P` holds if and only if the polygons are pairwise disjoint and P consists of the points that lie on one of them or inside an odd number of
them. `OwnB.exists_unique_region`: every family of h + 1 pairwise disjoint polygons bounds exactly one region. So apart from "pairwise disjoint" the hypotheses ask nothing of the polygons.
They may be nested to any depth or lie side by side.

## 4. Tests

| Test | Name |
|---|---|
| no polygon has one or two corners | `Polygon.three_le` (`Audit/Example.lean`) |
| the square [0,1] x [0,1] is a region: n = 4, h = 0 | `square_isRegion` (`Audit/Example.lean`) |
| the square [0,3] x [0,3] without the open square (1,2) x (1,2) is a region: n = 8, h = 1 | `ring_isRegion` (`Audit/Example.lean`) |
| the triangle (0,0), (1,0), (0,1) is a region: n = 3, h = 0; the theorem gives at most one guard | `triangle_isRegion`, `triangle_one_guard` |
| a square with an additional corner of 180 degrees is a region: n = 5, h = 0 | `flat_isRegion` |
| the square of side 12 with the triangular hole (3,3), (9,6), (6,9) is a region: n = 4 + 3, h = 1; no edge of the hole is horizontal or vertical | `ring_isRegion` (`Audit/Tests.lean`) |
| the same with the triangular island (5,5), (7,6), (6,7) in the hole is a region: three polygons, h = 2, although there is only one hole | `island_isRegion` |
| every polygon together with its inside is a region with h = 0 | `solid_isRegion` |
| the polygons alone, without the inside, are never a region | `curves_alone` |
| for the square with the triangular hole no single corner sees everything | `no_single_corner` |
| for the same region the theorem gives two guards, floor((7 + 1) / 3) = 2; so the bound is attained there | `ring_two_guards` |

The tests without a file name are in `Audit/Tests.lean`.

## 5. Axioms and other checks

- **Build.** The audited copy was built from the sources together with the files of the second audit on 23 December 2026, without an error. This was done separately; the second session itself used the compiled files of `Plane` and `Corners`.
  `Audit/Example.lean` was not part of this build; the first session had compiled it on its own.
- **Axioms.** `Audit/Axioms.lean` prints the axioms of the final theorem and of the main theorems of Sections 2 to 4 except those in `Audit/Example.lean`. In the audited copy the answer was the same for each of them:
  `propext`, `Classical.choice`, `Quot.sound`, the three standard axioms of Lean. The first session got the same answer for `Audit/Example.lean`.
  `Audit/AlgorithmAxioms.lean` prints the axioms of the second theorem (Section 7).
- **Text search** over all Lean files here, with the comments left out, repeated on 26 December 2026: `sorry` occurs only in `Challenge.lean`, twice, once in place of each proof, and stands there on purpose. There is no `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`,
  `opaque`, or `notation`. `macro`, `syntax`, and `elab` occur only in `Algorithm/PolyLemmas.lean` and `Algorithm/MachineLemmas.lean`, which define three small tactics (Section 7, remark 7). The only `set_option` is a search limit in `Corners/Core/Lines.lean`.
- **Lean's separate checker** (`leanchecker`) accepted the compiled files of the audited copy: all modules of `Plane` and `Corners` and those of the second audit except `Audit/Axioms.lean`, which contains no proofs. Mathlib's compiled files were trusted.

**What changed on 23 December 2026, after the two audits.** The comments in all files were revised. The code of `Plane/Statement.lean`, of `Corners/Main.lean`, and of the nine files in `Audit/` was not changed; a program compared the texts without the comments, character by
character. The same holds for the rest of `Plane` and `Corners` with one exception: the file `Corners/Core/RigidIdle.lean` was replaced by another proof of the same lemmas, which needs the two files
`RigidFA.lean` and `RigidFB.lean`. `Challenge.lean` and `Solution.lean` were written separately from the audits. The definitions in `Challenge.lean` have the same
text as those in `Plane/Statement.lean`, comments aside, and so has the statement, with `Pt` written out as `ℝ × ℝ`.

The files of that day were built from nothing, `Audit/Example.lean` included, on a Mac and on Linux; both builds ended with exit code 0. The axioms were printed again: the three standard ones. `leanchecker` replayed 118 modules on both machines with exit code 0: all of `Corners` and `Plane`, `Solution`, and `Audit` without `Axioms`, which only prints.
On the same day, `lake comparator` accepted `Solution.lean` against `Challenge.lean` on Linux, in its sandbox ("Your solution is okay!"). The proof was accepted by all three kernels it uses: con-ron, nanoda, and Lean's own.

**What changed on 26 December 2026.** The second theorem was added, and for it the proof of the first one was reworked in `Corners/Core/`. The earlier proof took a smallest counterexample, as the paper does.
Now every complex is solved with answers for smaller ones, because the program needs these steps. A program compared the 2,223 theorems, lemmas, definitions, structures, and instances of the earlier files with the new ones, as text and without the comments:

- The nine files in `Audit/` from 23 December, `Plane/Statement.lean`, and `Corners/Main.lean` have not changed at all, not even in the comments. The definitions and the first theorem in `Challenge.lean` have not changed either.
- In `Plane/`, all 450 names and statements are the same. Three files (`Peel`, `Tiling`, `Turned`) have a few more, and some proofs there are cut into smaller lemmas.
- In `Corners/Core/`, 175 of 1,575 names are gone, and 274 have another statement or definition. In 244 of these 274 the only change is one more number, the number of flips after which no reduction applies. In 161 further lemmas
  the statement has the same text, but an assumption that is written once for several lemmas (a line `variable`) has changed. All of these are inner lemmas and definitions. The main statement of this half, `KStatement`, the theorem `K`, and all definitions that `KStatement` uses are the same.

The files as they are here were built and replayed once more; the results are in Section 7.

## 6. Remarks

1. **P need not be connected.** So h is "the number of polygons minus one". If P is connected, this is the number of holes. If not, it is the number of holes plus the number of components minus one (by hand). The test
   `island_isRegion` is an example: P consists of two disjoint parts and has one hole, and h = 2. For such a P the theorem is a further true statement. With "h + 1 polygons" the words are right as they stand; with "h holes" one has to add "connected".
2. **The converse is not in Lean.** It is not proved there that a connected P with `IsRegion C P` always consists of one outer polygon and h holes inside it, that is, that it is a region of version B. This well-known fact matters only for the words "the
   number of holes" in remark 1. The theorem with "h + 1 polygons" and version B do not depend on it. The proof of the theorem contains a related fact about triangulations (`one_outer` in `Plane/Kinds.lean`), but this is not the same statement.
3. **Polygons that touch are outside the theorem**, even if they touch in one point: hole and hole, or hole and outer polygon. An outer polygon that touches itself, and holes that are a segment or a point, are also outside. The words exclude all of this, too.
4. **Corners of 180 degrees** are allowed. They count in n, and a guard may stand at one.
5. **"At most" is meant.** The set of guards may be smaller than the bound. The theorem says that such a set exists. How to find one is the subject of the second theorem (Section 7). It does not say that the bound is needed for every n and h.

## 7. The second theorem: guards in polynomial time (26 December 2026)

**Verdict: faithful.** `vertex_guards_in_polynomial_time` says: there are one program and numbers c, d, chosen before h and P, such that for every
region P the program stops after at most c n^d steps and has then written at most floor((n + h) / 3) numbers of corners that together see all of P.

| Lean (`Algorithm/Machine.lean`, repeated in `Challenge.lean`) | In words | Against the usual meaning |
|---|---|---|
| `∃ p c d, ∀ h C P` | one program and one pair of constants for all inputs | the order that is needed |
| `Prog` | eleven instructions: constant, +, -, read, write, three questions about corners, "first p, then q", if, while | a random access machine; no multiplication, and no instruction that does more than one step of work |
| `Run K W p s s' t` | p, started in s, stops in s' after exactly t steps | every instruction and every test costs 1; "first p, then q" costs what p and q cost together. `Run.unique`: result and number of steps are determined |
| `W` | no number above W appears (`Run.bounded`) | with W = c n^d: words of O(log n) bits. The numbers at the start are at most n (`start_le`), and n is at most c n^d if c and d are at least 1; this may be assumed, because larger c and d do no harm (`Run.mono`). A program cannot notice or use W, because there is no run at all if a number would be larger |
| `lessX`, `lessY` | does corner b lie further left (lower) than corner c? | access to the real coordinates only by questions. For a number that is not the number of a corner there is no answer and no run |
| `turn`, `ToLeft` | for the corners p, q, u, v: is det(q - p, v - u) positive? | the direction from p to q has to be turned to the left, by more than 0 and less than 180 degrees, to get the direction from u to v (`toLeft_iff`). The two directions need not have a corner in common, so this is more than the question on which side of a line a corner lies |
| `corners` | all corners in one list, polygon after polygon | corner j of polygon i has the number N_0 + ... + N_(i-1) + j (`corners_get`), and the list has n entries (`length_corners`) |
| `start` | the memory holds h + 1 and the numbers of corners, all else is 0 | nothing about P is given away: not which polygon is the outer one, and not on which side of a polygon the region lies |
| `GoodOutput` | m 0 = g, then g numbers of corners | g is at most floor((n + h) / 3), all numbers are below n, and every point of P is seen by a closed segment in P |

**Checks of the words**, proved in `Algorithm/Checks.lean` and `Algorithm/Machine.lean`: the second theorem implies the first one (`main_of_polynomial`); a larger bound W does no harm
(`Run.mono`); a program changes at most as many cells as it has steps (`Run.changed`); and the facts named in the table.

**The statement with other definitions.** The session that read the statement wrote one more version, `OwnM.Statement` in `Audit/AlgorithmOwn.lean`. There, `OwnM.exec` carries out a program as a function that counts the steps, while `Run` is
a relation given by rules. `OwnM.exec_iff` proves that both say the same. The input is a polygon with holes as in version B of Section 2: the numbers of corners of the outer polygon and of the holes, in this order.
`OwnM.statement_of_main` derives this version from `PolynomialStatement` without the final theorem, and `OwnM.statement_true` is the version itself. It is only a consequence: `PolynomialStatement` promises more, because the outer polygon need not come first and P need not be connected.
The list of the instructions (`Prog`) and the states (`State`) are not defined a second time.
The same session also added the second theorem to `Challenge.lean`, where the definitions are copied word for word from `Algorithm/Machine.lean`, and wrote this section.

**Remarks.** (1) The theorem says that a program exists. The proof builds it, but does not print it. (2) The constants c and d are not worked out. (3) The paper proves O(n²) steps for its method (Theorem 12.1), and says how
long the numbers get if the coordinates are integers. Lean proves neither. In Theorem 12.1 only the third question is asked, but the direction of every polygon is given; the formal program may ask all three questions and has to find the direction. (4) Every question counts as one step, whatever the coordinates are. (5) For input that is not the boundary of a region nothing is claimed, and the program does not
have to notice it. (6) The output may name a corner twice. The bound counts the entries of the list, so this does no harm. (7) The folder `Algorithm/` defines three small tactics of its own (`poly`, `regs`, `unfold_matches`). They only write proofs,
which Lean checks like all others; no definition of the statement uses them.

**Build and other checks of the files as they are here.** On 26 December 2026 the files were copied into empty folders on a Mac and on Linux and built there with `lake build`. Both builds ended with exit code 0, and the only two warnings about `sorry` come from `Challenge.lean`. `leanchecker` replayed on both machines 162 modules with exit code 0: all files except `Challenge.lean`, whose proofs are left out on purpose.
The axioms of all 7,504 declarations of these files are among the three standard ones. `lake comparator` with both theorems: on Linux, in its sandbox, it accepted `Solution.lean` against `Challenge.lean` ("Your solution is okay!"), with all three kernels it uses: con-ron, nanoda, and Lean's own. The output of the build is in `build.log`.

## 8. What was not checked

- The proof as mathematics. The audits looked only at what it proves and whether Lean accepts it.
- Whether the formal proof follows the written proof in the paper. Section 13 of the paper names the main differences.
- The time bound O(n²) of the paper, and the program in the folder `algorithm/` of this repository.
- Mathlib, whose definitions and compiled files were trusted.
- The history: who stated the conjecture, and what was known before.
- The converse in remark 2, and the other places marked "by hand".

## 9. The files

`Audit/Example.lean` is from the first session. `OwnPolygon`, `OwnTheoremA`, `OwnInside`, `OwnTheoremB`, `OwnJordan`, `SameClass`, `Tests`, and `Axioms` are from the second, `AlgorithmOwn` and `AlgorithmAxioms` from the session of 26 December. Order: `OwnPolygon`, `OwnTheoremA`, `OwnInside`, `OwnTheoremB`, `OwnJordan`, `SameClass`, `Tests`, `Axioms`, `AlgorithmOwn`, `AlgorithmAxioms`; `Example` needs only `Plane/Statement.lean`.
To build them: `lake build Audit`. The names in Sections 2 and 3 begin with `Own`, `OwnA`, or `OwnB`. The names in Section 4 begin with `Tests` for `Audit/Tests.lean` and with `Corners` for `Audit/Example.lean`. The names in Section 7 begin with `Algorithm`, and with `OwnM` for `Audit/AlgorithmOwn.lean`.
