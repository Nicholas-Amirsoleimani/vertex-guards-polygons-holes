# A proof of the vertex guard conjecture for polygons with holes

I make a puzzle game called [No Dark Corners](https://nodarkcorners.app). You get a room and a few lanterns, and you have to light up every corner of it. The game is based on an old question in geometry, the art gallery problem: how many guards does a gallery need so that every spot is watched?

To create the rooms, I needed programs that find the smallest number of lanterns. At some point I thought I might as well try using them for research on the problem itself, and that led to a conjecture from the 1980s. This repository contains a proof of it.

**In plain words.** Take a room with straight walls running in any direction. It may have pillars. Count all the corners, including those of the pillars. Then add the number of pillars, divide by 3, and round down. That many lanterns, placed at corners, are always enough to light the whole room.

**Theorem.** Let P be a polygon with h holes and n corners altogether. Then some ⌊(n+h)/3⌋ corners of P see all of P.

A corner g sees a point x if the segment gx lies in P; it may touch the boundary. The holes must not touch each other or the outer boundary. Nothing else is assumed: three corners may lie on a line.

This is Conjecture 5.1 in J. O'Rourke's book *Art Gallery Theorems and Algorithms* (1987), usually attributed to T. Shermer. It was known for h = 0 (Chvátal 1975, Fisk 1978) and h = 1 (Aggarwal and Shermer, independently, 1984), and for every h if all edges are horizontal or vertical (Hoffmann and Kriegel 1996). If the guards may stand anywhere in P, the bound was known for every h (Hoffmann, Kaufmann, and Kriegel 1991; Bjorling-Sachs and Souvaine 1995). As far as we know, the question for corners was open in general for h ≥ 2. The bound cannot be lowered in general: there are polygons with holes that need this many guards, even if the guards may stand anywhere (same book, Theorem 5.2). The proof does not depend on any computation.

**Choosing the corners.** The proof also tells you where to put the lanterns. The program in [`algorithm/`](algorithm/README.md) takes the outlines of a room and of its pillars, follows the proof, and prints at most ⌊(n+h)/3⌋ corners that together see everything. It does not try out sets of corners; a room with about 500 corners takes a few seconds on a laptop. It does not always pick the fewest corners a room needs, but it never picks more than the theorem allows. The paper shows that the method takes O(n²) steps; the program is written to be read next to the paper and is slower than that.

> **Preprint, 26 December 2026.** The paper has not been peer reviewed, and no human expert has checked it yet. The theorem itself is verified in Lean, but not the running time of the algorithm. Claude (Anthropic) was used throughout the work; see the note at the end of the paper. If you find an error, please open an issue.

If you would rather play than read, there is a free room every day at [nodarkcorners.app](https://nodarkcorners.app).

| Folder | Content |
|---|---|
| [`paper/`](paper/main.pdf) | The paper (51 pages) with its LaTeX source; `paper/figs/figures.py` (Python 3.10 or newer) draws the figures and checks what they show |
| [`lean/`](lean/README.md) | A complete formal proof of the theorem in Lean 4 with Mathlib, and a proof that the corners can be found in polynomial time |
| [`algorithm/`](algorithm/README.md) | The proof as a program: it finds the corners (Section 12 of the paper) |
| `programs/` | Two small programs that test the theorem and the main construction on examples; the proof does not depend on them |

The case in which all walls are horizontal or vertical has a better bound, ⌊(n+h)/4⌋. Its proof is in a [repository of its own](https://github.com/Nicholas-Amirsoleimani/shermer-conjecture-orthogonal). Neither theorem follows from the other.

## The formal proof

`lean/Corners/Main.lean` proves the theorem without `sorry` and with no axioms other than Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To judge whether the formal statement says what is intended, you only need to read [`lean/Challenge.lean`](lean/Challenge.lean). This file has about 240 lines, and the first 95 are enough for this theorem. It gives the definitions and the statements, with nothing but Mathlib behind them.

A second theorem in that file says that such corners can be found in polynomial time, and `lean/Algorithm/Final.lean` proves it. Lean has not checked the O(n²) time bound in the paper.

`lean/Solution.lean` proves exactly the statements in `Challenge.lean`, and Lean's `lake comparator` has checked that the two files agree. [`lean/build.log`](lean/build.log) is the output of `lake build` for the files as they are here. [`lean/formalization.yaml`](lean/formalization.yaml) describes the sources, how the proof was made, and what has not been checked.

To check it yourself, with [Lean](https://lean-lang.org/install/) installed:

```
cd lean
lake exe cache get
lake build
lake env leanchecker Corners Plane Algorithm Solution
```

`lake exe cache get` downloads the compiled Mathlib. `lake build` compiles the proof and takes a few minutes on a recent laptop. `leanchecker` replays all files of the proof in Lean's kernel. To compare the statements with the proofs, run `lake comparator` in the folder `lean/` of a fresh clone in which nothing has been built (no folder `.lake`); it needs Linux with `bubblewrap`.

The formal proof follows a route that differs in places from the paper. Lean therefore verifies the theorem, not every sentence of the paper. Section 13 of the paper lists the main differences.

## What no human expert has checked

* The paper: no step of the written proof has been read by an expert.
* The formal proofs, and whether `Challenge.lean` says what the theorems say. [`lean/AUDIT.md`](lean/AUDIT.md) describes how Claude checked this.
* The claim that the case h ≥ 2 was open in general. It rests on a search of the literature up to 23 December 2026. A thesis, a talk or a preprint may have been missed; if you know of one, please open an issue.

## The programs

The program that finds the corners needs only Python 3.10 or newer:

```
python3 algorithm/place_guards.py algorithm/examples/two_holes.json
```

Its [README](algorithm/README.md) explains the input, the files, and the tests.

The two programs in `programs/` do not follow the proof; they test the theorem and the main construction on small polygons. They need only Python 3 and work with whole numbers, so that nothing is rounded. Each takes less than a minute:

```
python3 programs/guards.py             # the fewest guards for examples and random polygons, compared with the bound
python3 programs/guards.py --fault     # control: the false bound floor(n/3) must be refuted
python3 programs/flips.py              # flips and supported triangles: the main construction, for every triangle d
python3 programs/flips.py --fault      # control: a false rule for supported triangles must be refuted
```

Both take a seed and a number of random polygons, for example `python3 programs/guards.py 7 200`. The words used by `flips.py` are those of the paper and are explained at the top of the file; its rules are stricter than those of the paper, so a success there is a success in the sense of the paper. `programs/polygons.py` contains the exact visibility and the examples. Among these are polygons with 0, 1 and 2 holes that need exactly ⌊(n+h)/3⌋ vertex guards, and two whose only triangulation needs more than that if every triangle must have a guard at one of its corners. In all these runs, with at most 12 corners, supported triangles were enough and no flip was needed. So the programs say little about the flips; the option `--no-support` shows them at work.

To build the paper: `tectonic paper/main.tex`, or `pdflatex`, `bibtex`, then `pdflatex` twice, inside `paper/`.

## License

The paper (text and figures in `paper/`) is under [CC BY 4.0](LICENSE-paper). The Lean files and the programs (`lean/`, `algorithm/`, `programs/`, `paper/figs/figures.py`) are under the [Apache License 2.0](LICENSE).
