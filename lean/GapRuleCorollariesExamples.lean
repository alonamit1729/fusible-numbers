import Results.GapRuleCorollaries

/-! Smoke tests for arbitrary gap-rule families, NOT the digit model. -/
namespace ENX.GapRule.Direct.Corollaries
open Pilot.Digit (bit bit_mono Limit)
variable {A : Nat → Rat → Prop} (H : IsGapRule A)

private theorem zero_step (H : IsGapRule A) : Step A 0 0 := by
  have g0 : Grid 0 (0:Rat) := by simpa using grid_nat 0 0
  have h0 : U A 0 := ⟨0,(H.zero 0).mpr g0⟩
  have b1 : bit 1 = (1:Rat)/2 := by decide +kernel
  have hhalf : U A (bit 1) := by
    apply (first_unit_direct H (t := bit 1) (by rw [b1]; decide +kernel)).mpr
    exact ⟨1,by decide +kernel⟩
  refine ⟨g0,?_⟩
  rw [Rat.zero_add]
  refine ⟨h0,hhalf,by rw [b1]; decide +kernel,?_⟩
  intro x hx hhalf' hmem
  have lt : x < 1 := by rw [b1] at hhalf'; grind
  obtain ⟨j,eq⟩ := (first_unit_direct H lt).mp hmem
  cases j with
  | zero => have e : bit 0 = 1 := by decide +kernel
            rw [e] at eq
            grind
  | succ j =>
    have sm := bit_mono (show 1 ≤ j+1 by omega)
    rw [b1] at sm hhalf'
    grind

example : successor H 0 = 1/2 := by
  rw [successor_eq H (zero_step H).2]
  decide +kernel

example : succIter H 0 0 = 0 := rfl

example : succIter H 0 3 = 7/8 := by
  rw [succIter_eq H (zero_step H)]
  decide +kernel

example : succIter H 0 4 = 15/16 := by
  rw [succIter_eq H (zero_step H)]
  decide +kernel

example : Limit (U A) 1 := by
  have lim := chain_limit H (zero_step H)
  have e : (0:Rat)+bit 0 = 1 := by decide +kernel
  rwa [e] at lim

example : ¬ Limit (U A) (1/2) := by
  have g := (zero_step H).2
  have e : (0:Rat)+bit 1 = 1/2 := by decide +kernel
  rw [e] at g
  exact gap_not_limit g

example : U A 0 ∧ U A 1 ∧ Limit (U A) 1 := by
  have ht : U A (1/2) := by
    have g := (zero_step H).2
    have e : (0:Rat)+bit 1 = 1/2 := by decide +kernel
    rw [e] at g
    exact g.2.1
  have g0 : Grid 0 (0:Rat) := by simpa using grid_nat 0 0
  have g1 : Grid 0 (1:Rat) := by simpa using grid_nat 1 0
  exact ⟨round_down_mem H ht g0 (by decide +kernel) (by decide +kernel),
    round_up_limit H ht g1 (by decide +kernel) (by decide +kernel)⟩

end ENX.GapRule.Direct.Corollaries
