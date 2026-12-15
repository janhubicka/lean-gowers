import Gowers
import Lean

/-! Audit every visible declaration from the project's imported modules.
In addition to the public endpoints, this checks auxiliary definitions,
theorems, and generated constants. Kernel replay checks private declarations
as well. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if (`Gowers).isPrefixOf modules[idx.toNat]! then
        count := count + 1
        let axioms ← collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {name}"
  if count == 0 then
    throwError "No Gowers declarations audited"
  logInfo m!"Audited {count} visible Gowers declarations; only standard classical axioms."

#print axioms Gowers.Concrete.gowers_fin
#print axioms Gowers.Concrete.gowers_fin_absolute
#print axioms Gowers.finite_pairing
#print axioms Gowers.pairing
#print axioms Gowers.lower_insensitivity
#print axioms Gowers.Concrete.BlockSeq.span_iff_finite_sums
#print axioms Gowers.Concrete.Paper.large_eventual
#print axioms Gowers.Concrete.Paper.large_above
#print axioms Gowers.Concrete.Paper.large_finite_cover
#print axioms Gowers.Concrete.Paper.large_shift_exists
#print axioms Gowers.Concrete.Paper.tails_constant
#print axioms Gowers.Concrete.Paper.lemma10
#print axioms Gowers.Concrete.Paper.lemma11
#print axioms Gowers.Concrete.Paper.claim1
#print axioms Gowers.Concrete.Paper.first_selection_exact
#print axioms Gowers.Concrete.Paper.second_selection_exact
#print axioms Gowers.Concrete.Paper.gowers_fin_exact
#print axioms Gowers.Concrete.Paper.gowers_fin_absolute_exact
