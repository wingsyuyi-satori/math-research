module

import Solution

/-! The four exact types, followed by the 34 core and four compared declarations. -/

open PaperIV.Statement

example : TheoremA := theoremA
example : TheoremB := theoremB
example : StabilizerTheorem := stabilizer_theorem
example : CongruenceTheorem := congruence_theorem

#print axioms PaperIV.supply_statement
#print axioms PaperIV.prime_supply
#print axioms PaperIV.exact_group
#print axioms PaperIV.interval
#print axioms PaperIV.first_column
#print axioms PaperIV.membership
#print axioms PaperIV.dense_classification
#print axioms PaperIV.support
#print axioms PaperIV.canonical
#print axioms Route.Flat.real_estimate
#print axioms Route.PaperIV.real_growth
#print axioms Erdos821.Final.supply
#print axioms PaperIV.Statement.ambient_eq
#print axioms PaperIV.Statement.nilpotent_iff
#print axioms PaperIV.Statement.norm_iff
#print axioms PaperIV.Statement.arithmetic_iff
#print axioms PaperIV.Statement.theoremA
#print axioms PaperIV.Statement.theoremB
#print axioms PaperIV.Statement.two_parameters
#print axioms PaperIV.Statement.test_correct
#print axioms PaperIV.Statement.upper_iff
#print axioms PaperIV.Statement.reciprocal
#print axioms PaperIV.Statement.integral_section
#print axioms PaperIV.Statement.section_index
#print axioms PaperIV.Statement.section_case
#print axioms PaperIV.Statement.dense_section
#print axioms PaperIV.Statement.range_include
#print axioms PaperIV.Statement.entry_iff
#print axioms PaperIV.Statement.stabilizer_iff
#print axioms PaperIV.Statement.stabilizer_theorem
#print axioms PaperIV.Statement.kernel_iff
#print axioms PaperIV.Statement.principal_lift
#print axioms PaperIV.Statement.congruent_iff
#print axioms PaperIV.Statement.congruence_theorem

example : TheoremA := PaperIV.Registry.pair_entrywise
example : StabilizerTheorem := PaperIV.Registry.pair_stabilizer
example : TheoremB := PaperIV.Registry.dense_entrywise
example : CongruenceTheorem := PaperIV.Registry.dense_congruence

#print axioms PaperIV.Registry.pair_entrywise
#print axioms PaperIV.Registry.pair_stabilizer
#print axioms PaperIV.Registry.dense_entrywise
#print axioms PaperIV.Registry.dense_congruence
