import Lean
import Results.GapRuleCorollaries

/-! The original GapRuleDirectAudit whitelist is retained verbatim.
Take ALL declarations (including compiler-generated auxiliaries) in both
direct modules as roots, traverse types and values, and reject any other
repository constant not on that whitelist or unexpected kernel axiom.
The count refers to the new module's public declarations. -/

open Lean
open ENX.GapRule.Direct.Corollaries

#print axioms ENX.GapRule.Direct.Corollaries.gap_not_limit
#print axioms ENX.GapRule.Direct.Corollaries.gap_min
#print axioms ENX.GapRule.Direct.Corollaries.gap_left_unique
#print axioms ENX.GapRule.Direct.Corollaries.gap_right_unique
#print axioms ENX.GapRule.Direct.Corollaries.limit_mem
#print axioms ENX.GapRule.Direct.Corollaries.StrictAbove
#print axioms ENX.GapRule.Direct.Corollaries.strict_above_exists
#print axioms ENX.GapRule.Direct.Corollaries.successor
#print axioms ENX.GapRule.Direct.Corollaries.successor_spec
#print axioms ENX.GapRule.Direct.Corollaries.successor_gap
#print axioms ENX.GapRule.Direct.Corollaries.successor_eq
#print axioms ENX.GapRule.Direct.Corollaries.coarse_neighbors
#print axioms ENX.GapRule.Direct.Corollaries.gap_shape
#print axioms ENX.GapRule.Direct.Corollaries.Step
#print axioms ENX.GapRule.Direct.Corollaries.step_exists
#print axioms ENX.GapRule.Direct.Corollaries.step_unique
#print axioms ENX.GapRule.Direct.Corollaries.step_nu
#print axioms ENX.GapRule.Direct.Corollaries.step_alignment
#print axioms ENX.GapRule.Direct.Corollaries.step_halve
#print axioms ENX.GapRule.Direct.Corollaries.chain
#print axioms ENX.GapRule.Direct.Corollaries.chain_zero
#print axioms ENX.GapRule.Direct.Corollaries.chain_succ
#print axioms ENX.GapRule.Direct.Corollaries.chain_step
#print axioms ENX.GapRule.Direct.Corollaries.chain_gap
#print axioms ENX.GapRule.Direct.Corollaries.succIter
#print axioms ENX.GapRule.Direct.Corollaries.succIter_eq
#print axioms ENX.GapRule.Direct.Corollaries.chain_cofinal
#print axioms ENX.GapRule.Direct.Corollaries.chain_limit
#print axioms ENX.GapRule.Direct.Corollaries.chain_cap_mem
#print axioms ENX.GapRule.Direct.Corollaries.chain_exhaust
#print axioms ENX.GapRule.Direct.Corollaries.least_limit
#print axioms ENX.GapRule.Direct.Corollaries.chain_interval_iff
#print axioms ENX.GapRule.Direct.Corollaries.round_near
#print axioms ENX.GapRule.Direct.Corollaries.round_up_limit
#print axioms ENX.GapRule.Direct.Corollaries.round_down_mem
#print axioms ENX.GapRule.Direct.Corollaries.round_up_mem
#print axioms ENX.GapRule.Direct.Corollaries.mesh_rounding
#print axioms ENX.GapRule.Direct.Corollaries.mem_iff_round_limit
#print axioms ENX.GapRule.Direct.Corollaries.bit_add_div
#print axioms ENX.GapRule.Direct.Corollaries.width
#print axioms ENX.GapRule.Direct.Corollaries.width_eq
#print axioms ENX.GapRule.Direct.Corollaries.successor_iteration_formula
#print axioms ENX.GapRule.Direct.Corollaries.gaps_corollary
#print axioms ENX.GapRule.Direct.Corollaries.member_classification

/-- All constants reachable from `pending` through types and bodies. -/
partial def closure (env : Environment) (pending : Array Name) (seen : NameSet) : NameSet :=
  if pending.isEmpty then seen
  else
    let n := pending.back!
    let rest := pending.pop
    if seen.contains n then closure env rest seen
    else
      let next := match env.find? n with
      | some info => info.getUsedConstantsAsSet.toList.toArray
      | none => #[]
      closure env (rest ++ next) (seen.insert n)

run_cmd do
  let env ← getEnv
  let moduleOf (n : Name) : Option String :=
    (env.getModuleIdxFor? n).map fun idx => env.allImportedModuleNames[idx.toNat]!.toString
  let direct := "Results.GapRuleDirect"
  let extension := "Results.GapRuleCorollaries"
  let roots := (env.constants.toList.filter fun (n, _) => moduleOf n == some direct || moduleOf n == some extension).map (·.1)
  let named := roots.filter fun n =>
    !n.isInternal && n.getPrefix == `ENX.GapRule.Direct.Corollaries
  let theorems := named.filter fun n =>
    match env.find? n with
    | some (.thmInfo _) => true
    | _ => false
  logInfo m!"Declarations of the module: {roots.length}"
  logInfo m!"Named declarations: {named.length}"
  logInfo m!"Named theorems: {theorems.length}"
  let deps := closure env roots.toArray {}
  let externalRepoDeps := (deps.toList.filter fun n =>
    match moduleOf n with
    | some mod => mod != direct && mod != extension &&
      (mod == "Pilot" || mod.startsWith "Pilot." ||
       mod == "Results" || mod.startsWith "Results.")
    | none => false).map Name.toString
  logInfo m!"Transitive declarations (including Lean core): {deps.toList.length}"
  logInfo m!"Declarations used from the rest of the repository: {externalRepoDeps.length}"
  for name in externalRepoDeps.mergeSort (· ≤ ·) do
    logInfo m!"{name}"
  -- Every declaration of the rest of the repository that may be used.
  let allowed : List String := [
    "ENX.GapRule.Grid",
    "ENX.GapRule.Grid.mono",
    "ENX.GapRule.IsGapRule",
    "ENX.GapRule.IsGapRule.grid",
    "ENX.GapRule.IsGapRule.m0",
    "ENX.GapRule.IsGapRule.m1",
    "ENX.GapRule.IsGapRule.m2",
    "ENX.GapRule.IsGapRule.mk",
    "ENX.GapRule.IsGapRule.old",
    "ENX.GapRule.IsGapRule.zero",
    "ENX.GapRule.Leading",
    "ENX.GapRule.Nearest",
    "ENX.GapRule.Nearest.congr",
    "ENX.GapRule.Nu",
    "ENX.GapRule.bit_not_coarser",
    "ENX.GapRule.bit_not_coarser._proof_1_1",
    "ENX.GapRule.cast_bit",
    "ENX.GapRule.floor_nat",
    "ENX.GapRule.grid_add_one",
    "ENX.GapRule.grid_add_one._proof_1_1",
    "ENX.GapRule.grid_iff",
    "ENX.GapRule.grid_iff._proof_1_1",
    "ENX.GapRule.grid_iff._proof_1_2",
    "ENX.GapRule.grid_nat",
    "ENX.GapRule.grid_shift",
    "ENX.GapRule.grid_shift._proof_1_1",
    "ENX.GapRule.grid_sub_one",
    "ENX.GapRule.grid_sub_one._proof_1_1",
    "ENX.GapRule.leading_bit",
    "ENX.GapRule.leading_bit._proof_1_1",
    "ENX.GapRule.leading_exists",
    "ENX.GapRule.leading_exists._proof_1_1",
    "ENX.GapRule.leading_exists._proof_1_2",
    "ENX.GapRule.leading_exists._proof_1_3",
    "ENX.GapRule.leading_exists._proof_1_4",
    "ENX.GapRule.leading_exists._proof_1_5",
    "ENX.GapRule.leading_exists._proof_1_6",
    "ENX.GapRule.leastNat",
    "ENX.GapRule.leastNat._proof_1_1",
    "ENX.GapRule.nu_exists",
    "Pilot.Digit.Limit",
    "Pilot.Digit.OnMesh",
    "Pilot.Digit.OnMesh.add",
    "Pilot.Digit.OnMesh.bit_self",
    "Pilot.Digit.OnMesh.finer",
    "Pilot.Digit.OnMesh.finer._proof_1_1",
    "Pilot.Digit.OnMesh.finer._proof_1_2",
    "Pilot.Digit.OnMesh.half",
    "Pilot.Digit.OnMesh.half._proof_1_1",
    "Pilot.Digit.OnMesh.integer",
    "Pilot.Digit.OnMesh.integer._proof_1_1",
    "Pilot.Digit.OnMesh.minimal",
    "Pilot.Digit.OnMesh.minimal._proof_1_1",
    "Pilot.Digit.OnMesh.one",
    "Pilot.Digit.OnMesh.sub",
    "Pilot.Digit.OnMesh.sub._proof_1_1",
    "Pilot.Digit.OnMesh.twice",
    "Pilot.Digit.OnMesh.twice._proof_1_1",
    "Pilot.Digit.band",
    "Pilot.Digit.band._proof_1_1",
    "Pilot.Digit.band._proof_1_2",
    "Pilot.Digit.band._proof_1_3",
    "Pilot.Digit.band._proof_1_4",
    "Pilot.Digit.bit",
    "Pilot.Digit.bit._f",
    "Pilot.Digit.bit.eq_1",
    "Pilot.Digit.bit.eq_2",
    "Pilot.Digit.bit.match_1",
    "Pilot.Digit.bit_formula",
    "Pilot.Digit.bit_formula._proof_1_3",
    "Pilot.Digit.bit_formula._proof_1_4",
    "Pilot.Digit.bit_lt",
    "Pilot.Digit.bit_lt._proof_1_1",
    "Pilot.Digit.bit_mono",
    "Pilot.Digit.bit_mono._proof_1_1",
    "Pilot.Digit.bit_mono._proof_1_2",
    "Pilot.Digit.bit_mono._proof_1_3",
    "Pilot.Digit.bit_mono._proof_1_4",
    "Pilot.Digit.bit_mono._proof_1_5",
    "Pilot.Digit.bit_pos",
    "Pilot.Digit.bit_pos._proof_1_3",
    "Pilot.Digit.bit_twice",
    "Pilot.Digit.bit_twice._proof_1_3",
    "Pilot.Digit.fine_bit",
    "Pilot.Digit.fine_bit._proof_1_1",
    "Pilot.Digit.fine_bit._proof_1_2",
    "Pilot.Digit.fine_bit._proof_1_3"
  ]
  for name in externalRepoDeps do
    unless allowed.contains name do
      throwError m!"Repository dependency outside the list: {name}"
  for n in deps.toList do
    match env.find? n with
    | some (.axiomInfo _) =>
      unless ["propext", "Classical.choice", "Quot.sound"].contains n.toString do
        throwError m!"Unexpected axiom: {n}"
    | none => throwError m!"Missing kernel declaration: {n}"
    | _ => pure ()
  unless named.length == 44 && theorems.length == 38 do
    throwError m!"Unexpected named extension declaration count"
  logInfo "PASS: listed repository dependencies and standard axioms only."
