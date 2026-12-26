# The proof as a program

The paper proves that every polygon with n corners and h holes has at most ⌊(n+h)/3⌋ corners that see all of it. The proof also says how to find them: it reduces every complex to smaller ones. This folder contains a program that does exactly that. It needs only Python 3.10 or newer, calculates with whole numbers and fractions, and never tries out sets of corners.

```
python3 algorithm/place_guards.py algorithm/examples/two_holes.json                      # prints the guards
python3 algorithm/place_guards.py algorithm/examples/two_holes.json --svg picture.svg    # and draws them
python3 algorithm/test_algorithm.py                                                      # all tests, about a minute
python3 algorithm/timing.py                                                              # running times and numbers of calls
```

The input is a file `{"outer": [[x, y], ...], "holes": [[[x, y], ...], ...]}`. The coordinates can be whole numbers, decimal numbers, or fractions such as `"1/3"`; all of them are read exactly. Three or more corners may lie on a line. In Python: `place_guards([outer, hole, hole, ...]).guards`.

## How it works

1. `polygon.py` tests the input and triangulates the polygon (Lemma 3.1).
2. `construct.py` carries out the proof of Theorem 2.8. The paper shows step by step what a smallest counterexample cannot contain. The program reads this the other way round: if a complex contains it, the complex has a solution that is put together from solutions of smaller ones. Every function names the lemma that it follows.
3. `check.py` tests every solution, at every level of the recursion, from the definition of a good set (Definition 2.7).
4. `sight.py` tests at the end that the guards see every point of the polygon. It knows nothing about triangulations and shares no code with the rest.

| Step | Place in the paper | Function |
|---|---|---|
| one triangle; a single link | Lemma 4.2 | `single_triangle`, `one_link` |
| two demands at one place | Lemma 4.4 | `two_demands` |
| a plain triangle that is supported anyway | Lemma 4.7 | `plain_triangle` |
| counting groups at a vertex | Lemmas 4.6 and 5.1 | `count_at_vertex` |
| counting groups at the target of a reflex pair | Proposition 5.6 | `count_at_target` |
| one triangle in place of a rigid fragment, and back | Section 10 | `replace_fragment` |
| flips, if the smallest fragment is not rigid | Sections 6 to 9 and 11 | `flips_of_the_proof` |

The proof chooses a smallest fragment among all complexes that can be reached by flips. There may be very many of them. The program takes a smallest one in the present complex; if this one is not rigid, the proof leads to one or two flips after which an early step applies or a smaller fragment appears. If the program ever found no next step, it would stop with an error (`NoStep`) and not guess.

Angles are never rounded: an angle is a vector (a, b) of whole numbers, and angles are added by multiplying the vectors as complex numbers. This also works for the triangle of Section 10, whose angles do not come from the plane.

The number of recursive calls is at most 2(F−1)² + 1 for a triangulation with F = n + 2h − 2 triangles; the reason is given in `Solver.solve`. In all our examples it was less than 3F, and about 1.8F for polygons. (If fragments are replaced first, as in some of the tests, it was less than 5F.) The program is written to be read next to the paper: it copies the complex for every call and tests every solution, so it is slower than it would have to be. Section 12 of the paper describes a faster version of the same construction, which needs no angles, has a fixed rule for the flips, and takes O(n²) steps. On a laptop (Apple M4 Pro, Python 3.15), a polygon with 243 corners and 80 holes takes half a second and one with 483 corners and 160 holes two and a half seconds, without the visibility test at the end.

## What the tests cover

* Random polygons with up to 16 holes and the examples of `programs/`. In longer runs we tried about 6,000 random polygons, most of them with a random triangulation. **For random polygons the steps before Section 10 have always been enough.** No fragment had to be replaced, and no flip was needed.
* Theorem 2.8 is a statement about complexes, and these need not come from a polygon. `late_cases.json` contains 19 complexes without coordinates to which none of the earlier steps applies; a computer search found them. They need the replacement of Section 10 or a flip. `late_cases.py` also puts such fragments inside of each other.
* `test_algorithm.py` runs the steps in a second order, too, in which fragments are replaced as soon as possible. Then a fragment is also replaced in a real polygon with three holes, and all three cases of Section 10 occur.
* Controls, in which something is wrong on purpose: a guard is missing, a lemma is used without its condition, a count is off by one. The tests must notice it.

In the order of the paper, some steps have not been needed by any example that we know: a second flip, the flip for a reflex pair (Lemma 9.4), a flip that only leads to a smaller fragment, and the replacement of a fragment A. The tests call these parts of the program directly, except for the smaller fragment after a flip.

## Files

| File | Content |
|---|---|
| `place_guards.py` | the program for the command line, and the function `place_guards` |
| `polygon.py` | input, tests of the input, triangulation |
| `complexes.py` | complexes, exact angles, flips |
| `construct.py` | the construction |
| `check.py` | the test of every solution from the definitions; it takes angles and flips from `complexes.py`, as the construction does |
| `sight.py` | the test that every point is seen; it uses nothing from the other files |
| `picture.py` | the SVG picture |
| `random_polygons.py`, `late_cases.py`, `late_cases.json`, `examples/` | examples |
| `test_algorithm.py`, `timing.py` | tests and measurements |
