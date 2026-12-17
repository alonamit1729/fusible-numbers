import Lean
import Results.GapRuleDirect

/-! Statements, axioms and dependencies of the direct proofs of Section 3
of *On Fusible Numbers* (wall lemma, dichotomy, structure theorem) in
`Results/GapRuleDirect.lean`. Run `sh verify-gap-rule-direct.sh`.

The last command takes every declaration of that module as a root, follows
the constants used in types and proofs, and fails unless every declaration
reached in `Pilot` or in another `Results` module is on the list below and
the only axioms reached are `propext`, `Classical.choice` and `Quot.sound`.
The list has definitions of the gap rule (`Grid`, `Nu`, `Nearest`, `Leading`,
`IsGapRule`), arithmetic of grids and of the powers `bit k`, and the
predicate `Limit`. It has neither the digit model nor the set of fusible
numbers, and no theorem identifying a family satisfying `IsGapRule` with
either of them. -/

open Lean
open ENX.GapRule.Direct

#print U
#print Gap
#print AllBelow
#print IsolatedAt
#print Dichotomy
#print Ordered
#print Bound
#check @unique_direct
#check @partner_grid
#check @partner_bounds
#check @wall
#check @dichotomy
#check @all_not_isolated
#check @gap_from_isolated
#check @first_unit_direct
#check @integer_limit
#check @ordered_union
#check @outside_gap
#check @cut_gap
#check @structure_local
#check @wall_structure
#check @isolated_rule
#print axioms unique_direct
#print axioms partner_grid
#print axioms partner_bounds
#print axioms wall
#print axioms dichotomy
#print axioms all_not_isolated
#print axioms gap_from_isolated
#print axioms first_unit_direct
#print axioms integer_limit
#print axioms ordered_union
#print axioms outside_gap
#print axioms cut_gap
#print axioms structure_local
#print axioms wall_structure
#print axioms isolated_rule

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
  let roots := (env.constants.toList.filter fun (n, _) => moduleOf n == some direct).map (·.1)
  let named := roots.filter fun n =>
    !n.isInternal && n.getPrefix == `ENX.GapRule.Direct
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
    | some mod => mod != direct &&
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
  unless named.length == 71 && theorems.length == 63 do
    throwError m!"Expected 71 named declarations, 63 of them theorems"
  logInfo "PASS: listed repository dependencies and standard axioms only."
