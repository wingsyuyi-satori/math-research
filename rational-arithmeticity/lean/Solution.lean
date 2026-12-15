module

public import IVConcrete

public section

/-!
# The four closed results in the companion manuscript

The definitions are compiled from IVStatement and IVStandard.
No declaration here imports the Challenge.
-/

namespace PaperIV.Registry

open PaperIV.Statement

/-- Theorem 1.1 in coordinates. Every determinant-one rational matrix is tested. -/
theorem pair_entrywise : TheoremA := PaperIV.Statement.theoremA

/-- Theorem 1.1 as equality with the inverse image of a stabilizer, with the same index. -/
theorem pair_stabilizer : StabilizerTheorem := PaperIV.Statement.stabilizer_theorem

/-- Theorem 1.2 in coordinates. The set of unbounded primes is intrinsic. -/
theorem dense_entrywise : TheoremB := PaperIV.Statement.theoremB

/-- Theorem 1.2 with a reduction kernel. Commensurability holds even for infinite prime support. -/
theorem dense_congruence : CongruenceTheorem := PaperIV.Statement.congruence_theorem

end PaperIV.Registry
