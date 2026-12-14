import Erdos64
import Lean.Util.CollectAxioms

/-!
Run from the Lean package with `lake env lean checks/Paper.lean`.
The first check follows dependencies from *all* imported theorem constants
in this library, including private and generated theorems. The second
reports the actual dependencies of selected results individually.
-/

open Lean

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.toString.startsWith "Erdos64." then
      modules := modules + 1
      for ci in data.constants do
        if let .thmInfo info := ci then
          roots := roots.push info.name
  unless modules == 62 do
    throwError "Expected 62 local modules, got {modules}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless allowedAxioms.contains ax do
      throwError "Unexpected axiom {ax}"
  IO.println s!"Modules {modules}, theorem constants {roots.size}, axioms {state.axioms}"

#check @Erdos64.Theta.lift_simple_quotient_cycle_fourfold
#print axioms Erdos64.Theta.lift_simple_quotient_cycle_fourfold
#check @Erdos64.Theta.hasPowerCycle_of_port_perfect_matching
#print axioms Erdos64.Theta.hasPowerCycle_of_port_perfect_matching
#check @Erdos64.Theta.hasPowerCycle_of_partial_port_matching
#print axioms Erdos64.Theta.hasPowerCycle_of_partial_port_matching
#check @Erdos64.Theta.simple_quotient_not_minDegree_three
#print axioms Erdos64.Theta.simple_quotient_not_minDegree_three
#check @Erdos64.Theta.Logarithmic.logarithmic_power_cycle_of_124_factor
#print axioms Erdos64.Theta.Logarithmic.logarithmic_power_cycle_of_124_factor
#check @Erdos64.Theta.Logarithmic.exists_124_factor_with_power_cycle_lower_bound
#print axioms Erdos64.Theta.Logarithmic.exists_124_factor_with_power_cycle_lower_bound
