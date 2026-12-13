import Pilot.Structure
import Pilot.Cutoff

/-! Streamlined Lemma 8.1, in the notation of Pilot.Blocks. -/
namespace Pilot.Digit
open Pilot.Exchange

/-- A supported doubled deficit yields a model point below the edge.
The closed upper bound on H is also allowed. -/
theorem Cell.edge_support (B : Cell) {H : Rat} (lo : 0 ≤ H) (hi : H ≤ bit B.d)
    (supp : Model (B.cap-2*H)) : Model (B.left-H) := by
  by_cases z : H = 0
  · rw [show B.left-H = B.left by grind only]; exact B.left_mem
  have kd := B.kd
  by_cases e : B.d = B.k+1
  · have de := bit_twice B.k
    rw [e] at hi
    have h := halve_deficit B.base_mem B.g.2 (f := 2*H)
      (by grind only) (by grind only) supp
    rw [show B.left-H = B.base+1-2*H/2 by unfold left top; rw [e]; grind]
    exact h
  have ge : B.k+1 ≤ B.d-1 := by omega
  have twice : bit B.d + bit B.d = bit (B.d-1) := by
    simpa only [show B.d-1+1 = B.d by omega] using bit_twice (B.d-1)
  have ax := B.g.2.finer (show B.k ≤ B.d-1 by omega)
  have ay := (B.g.2.finer (Nat.le_succ _)).add (OnMesh.bit_self (B.k+1))
  have test := block_test (f := 2*H) B.g.1 ax (ay.finer ge) (by grind only) (by grind only)
  rw [show B.left-H = B.base+bit (B.k+1)+1-(bit (B.d-1)+2*H)/2 by
    unfold left top; grind]
  exact test.mpr supp

theorem Cell.edge_accept (B : Cell) {H : Rat} (lo : 0 ≤ H) (hi : H ≤ bit B.d)
    (acc : AcceptValue B.base (2*H)) : Model (B.left-H) := by
  obtain ⟨v,hv,eq,src⟩ := acc
  have := bit_mono B.kd
  have := bit_twice B.k
  have h := (model_test B.base_mem B.g.2 hv (by grind only)).mpr src
  apply B.edge_support lo hi
  rwa [eq] at h

/-- A positive base is essential here. For base 0 and width 1/2 the
point below the cap is 1/2, which is isolated. -/
theorem Cell.cap_sub_limit (B : Cell) (pos : 0 < B.base) :
    Limit Model (B.cap-bit B.d) := by
  by_cases lim : Limit Model B.base
  · have kd := B.kd
    have m := limit_sub_bit lim (B.g.2.finer (show B.k ≤ B.d by omega))
    rw [show B.cap-bit B.d = B.base-bit B.d+1 by unfold cap; grind only]
    exact wall_limit m
  obtain ⟨y,s⟩ := has_pred ⟨B.base_mem,lim⟩ pos
  obtain ⟨i,g,e⟩ := s.gap
  have eq := B.g.unique (show Gap B.base (i+1) by rw [e]; exact g.halve)
  have kd := B.kd
  let D : Cell := ⟨y,i,B.d,g,by omega⟩
  have h : B.cap-bit B.d = D.left := by
    change B.base+1-bit B.d = y+bit (i+1)+1-bit B.d
    rw [e]
  rw [h]
  exact D.left_limit

end Pilot.Digit
