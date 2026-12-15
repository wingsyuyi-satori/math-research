module

-- Adapted to Lean 4.35.0 for Paper IV from the upstream sources.
-- The source map, upstream revisions, changes and licenses are in provenance/.
public import XU012
public import XU014
public import XU020
public import XU021
public import XU026
public import XU027
public import XU032
public import XU035
public import XU039
public import XU043
public import XU046
public import XU065
public import XU067
public import XU072
public import XU077
public import XUCommon

@[expose] public section

-- Source module Erdos821.Final.Assembly
section
namespace Erdos821.Final

open Erdos821.Blueprint

/-! Exact type checks for every non-blueprint package theorem used below. -/
example : ClassicalInputs := Erdos821.Blueprint.classical_inputs

example : Erdos821.Blueprint.proxy_inputs_statement :=
  @Erdos821.Blueprint.proxy_inputs_proof

example : Erdos821.Blueprint.sieve_inputs_statement :=
  @Erdos821.Blueprint.sieve_inputs_proof

example : Erdos821.Blueprint.candidate_geometry_statement :=
  @Erdos821.Blueprint.candidate_geometry_proof

example : Erdos821.Blueprint.candidate_bounds_statement :=
  @Erdos821.Blueprint.candidate_bounds_proof

example : Erdos821.Blueprint.candidate_typeI_statement :=
  @Erdos821.P7Char.candidate_typeI_via_nonprincipal

example : Erdos821.Blueprint.typeII_estimate_statement :=
  @Erdos821.Blueprint.typeII_estimate_proof

example : type_of% @Erdos821.Blueprint.count_from_weighted_mass :=
  @Erdos821.Blueprint.count_from_weighted_mass

example : Erdos821.Blueprint.ideal_inputs_statement :=
  @Erdos821.Blueprint.ideal_inputs_proof

example : Erdos821.Blueprint.balanced_rough_bound_statement :=
  @Erdos821.Blueprint.balanced_rough_bound_proof

example : Erdos821.Blueprint.prime_extraction_statement :=
  @Erdos821.Blueprint.prime_extraction_proof

/-- The best currently proved assembly of the ten exact package interfaces. -/
theorem packageInterfaces : PackageInterfaces where
  classical := Erdos821.Blueprint.classical_inputs
  sieve := Erdos821.Blueprint.sieve_inputs_proof
  transference := Erdos821.P3Final.transference_inputs_of_rare
    Erdos821.S2Core.MemoryRareTask_proof
  ideal := Erdos821.Blueprint.ideal_inputs_proof
  shift := Erdos821.P5Core.shifted_cancellation_of_two_tasks
    Erdos821.P5Core.ComparisonMinorArcAdapterTask_proof
    Erdos821.P5Core.MarkedEndpointEnergyTask_proof
  typeII := Erdos821.Blueprint.typeII_estimate_proof
  proxies := Erdos821.Blueprint.proxy_inputs_proof
  candidateGeometry := fun δ hδ hδ' =>
    Erdos821.Blueprint.candidate_geometry_proof Erdos821.Blueprint.classical_inputs
      δ hδ hδ'
  candidateBounds := Erdos821.Blueprint.candidate_bounds_proof
    Erdos821.Blueprint.classical_inputs
  candidateTypeI := Erdos821.P7Char.candidate_typeI_via_nonprincipal
    Erdos821.Blueprint.classical_inputs
  balanced := Erdos821.Blueprint.balanced_rough_bound_proof
    Erdos821.Blueprint.classical_inputs
    (Erdos821.Blueprint.sieve_inputs_proof Erdos821.Blueprint.classical_inputs)
  extraction := Erdos821.Blueprint.prime_extraction_proof
  count := Erdos821.Blueprint.count_from_weighted_mass

theorem supply : Erdos821.SmoothShiftedPrimeSupply :=
  Erdos821.Blueprint.supply_of_package_interfaces packageInterfaces

end Erdos821.Final

#print axioms Erdos821.Final.supply

end
