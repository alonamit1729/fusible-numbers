import Pilot.Application
import Pilot.Nesting

/-! Section 4. The first successor of the base cannot serve as the
smaller input of a missing fusion. No minimality is needed. -/
namespace Pilot.Digit
open Pilot.Exchange

theorem dom_half (v : List Nat) : Dom 0 0 v (v.map Nat.succ) := by
  induction v with
  | nil => exact True.intro
  | cons i is ih => exact ⟨by omega,ih⟩

theorem halve_deficit {x f : Rat} {k : Nat} (mx : Model x)
    (ax : OnMesh x k) (pos : 0 ≤ f) (le : f ≤ bit k)
    (m : Model (x+1-f)) : Model (x+1-f/2) := by
  have df := (model_dyadic (model_add_one mx)).sub (model_dyadic m)
  rw [show x+1-(x+1-f)=f by grind only] at df
  obtain ⟨v,hv,eq,src⟩ := (arbitrary_test mx df pos ⟨k,ax,le⟩).mp m
  have hw : Valid 0 (v.map Nat.succ) := by
    have h := valid_half hv
    revert h
    cases v.map Nat.succ with
    | nil => exact fun _ => True.intro
    | cons i is => exact fun hv => ⟨Nat.zero_le _,hv.2⟩
  have h := value_half v
  have ew : value (v.map Nat.succ) = f/2 := by grind
  have b : value (v.map Nat.succ) ≤ bit k := by grind only
  have dst := nested mx mx Rat.le_refl ax ax hv hw (by grind only) b (dom_half v) src
  have out := (model_test mx ax hw b).mpr dst
  rwa [ew] at out

theorem exclude_first {r u v : Rat} (B : Cell) (hr : B.Contains r)
    (pair : Split Model r u v) (first : u = B.base + bit (B.k+1)) : Model r := by
  have eq := pair.2.2.2.2
  have mv := pair.2.1
  have kd := B.kd
  apply (B.affine hr).mpr
  by_cases same : B.d = B.k+1
  · have := bit_twice B.k
    rw [show B.child r = v by unfold Cell.child Cell.fixed; rw [same]; grind only]
    exact mv
  have ge : B.k+1 ≤ B.d-1 := by omega
  have twice : bit B.d + bit B.d = bit (B.d-1) := by
    simpa only [show B.d-1+1 = B.d by omega] using bit_twice (B.d-1)
  let f := B.cap - B.child r
  have range := B.range hr
  have pos : 0 < f := by unfold f; grind only
  have bound : 2*f ≤ bit (B.d-1) := by unfold f; grind only
  have ax := B.g.2.finer (show B.k ≤ B.d-1 by omega)
  have ay := (B.g.2.finer (Nat.le_succ _)).add (OnMesh.bit_self (B.k+1))
  have test := block_test B.g.1 ax (ay.finer ge) (by grind only) bound
  have ev : B.base+bit (B.k+1)+1-(bit (B.d-1)+2*f)/2 = v := by
    have := bit_twice B.k
    unfold f Cell.cap Cell.child Cell.fixed
    grind
  rw [ev] at test
  have out := halve_deficit B.base_mem ax (by grind only) bound (test.mp mv)
  rwa [show B.base+1-2*f/2 = B.child r by unfold f Cell.cap; grind] at out

end Pilot.Digit
