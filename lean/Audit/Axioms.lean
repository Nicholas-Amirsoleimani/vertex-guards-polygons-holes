module

public import Audit.SameClass
public import Audit.Tests

/-! # Axioms

Lean prints the axioms of the final theorem and of the main theorems of this folder when this file is built.
The expected answer is the same each time: `propext`, `Classical.choice`, `Quot.sound`, the three standard
axioms of Lean. The theorems of `Audit/Example.lean` are not in this list. -/

#print axioms Corners.art_gallery_corner_guards

#print axioms OwnA.statement_true
#print axioms OwnA.region_iff
#print axioms Own.Poly.toPkg
#print axioms Own.ofPkg

#print axioms OwnB.Room.isRegion
#print axioms OwnB.statement_true
#print axioms OwnB.inside_iff_enclosed
#print axioms OwnB.statement_jordan
#print axioms OwnB.isRegion_iff
#print axioms OwnB.exists_unique_region

#print axioms Tests.triangle_isRegion
#print axioms Tests.triangle_one_guard
#print axioms Tests.ring_isRegion
#print axioms Tests.flat_isRegion
#print axioms Tests.island_isRegion
#print axioms Tests.curves_alone
#print axioms Tests.no_single_corner
#print axioms Tests.ring_two_guards
