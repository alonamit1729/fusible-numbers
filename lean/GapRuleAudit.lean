import Results.GapRule

/-! Statements and axiom dependencies of the gap-rule theorems.
Run `lake build` and then `lake env lean GapRuleAudit.lean`. -/
open ENX.GapRule

#print Grid
#print Nu
#print Nearest
#print Leading
#print IsGapRule
#print ENX.GapRule.unit
#print M
#check @gap_rule
#check @gap_rule_exists
#check @gap_rule_levels
#check @fusible_isGapRule
#check @IsGapRule.unique
#check @IsGapRule.fusible
#check @M_isGapRule
#check @M_iff
#check @M_eq_fusible
#check @M_eq_model
#check @nine_eighths
#check @seventeen_sixteenths
#print axioms gap_rule
#print axioms gap_rule_exists
#print axioms gap_rule_levels
#print axioms fusible_isGapRule
#print axioms IsGapRule.unique
#print axioms IsGapRule.fusible
#print axioms M_isGapRule
#print axioms M_iff
#print axioms M_eq_fusible
#print axioms M_eq_model
#print axioms example_data
#print axioms nine_eighths
#print axioms seventeen_sixteenths
