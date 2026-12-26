module

public import Audit.AlgorithmOwn
public import Algorithm.Checks

/-! # Axioms of the second theorem

Lean prints the axioms of the second theorem, of the version in `Audit/AlgorithmOwn.lean`, and of the checks of the
words in `Algorithm/Checks.lean` when this file is built. The expected answer is the same each time: `propext`,
`Classical.choice`, `Quot.sound`, the three standard axioms of Lean, or fewer. -/

#print axioms Algorithm.polynomial

#print axioms OwnM.exec_iff
#print axioms OwnM.statement_of_main
#print axioms OwnM.statement_true

#print axioms Algorithm.Run.unique
#print axioms Algorithm.Run.bounded
#print axioms Algorithm.Run.mono
#print axioms Algorithm.Run.changed
#print axioms Algorithm.start_le
#print axioms Algorithm.length_corners
#print axioms Algorithm.corners_get
#print axioms Algorithm.toLeft_iff
#print axioms Algorithm.main_of_polynomial
