import Pilot.LeftCell

/-! Support below a mesh point. In formulas d is a binary exponent.
The doubled step is bit (d-1) when d is positive. -/
namespace Pilot.Digit
open Pilot.Exchange
variable {t x G : Rat} {d k : Nat}

structure SupportData (B : Cell) (t G : Rat) (d : Nat) : Prop where
  width : B.d+1 ≤ d
  left : OnMesh B.left (d-1)
  image : OnMesh (B.child t) (d-1)
  lim : Limit Model (B.child t)
  inside : B.left < t-G ∧ t-G < B.edge
  supported : Model (B.child t-2*G)
  base : Model (B.cap-2*G)
  extra : t < B.edge → B.d+2 ≤ d ∧ Model (B.cap-(2*bit d+2*G))

theorem Cell.support (B : Cell) (h : B.EndsAt t) (mt : OnMesh t d)
    (pos : 0 < G) (sm : G < bit d) (m : Model (t-G)) : SupportData B t G d := by
  have lim := round_up_limit m mt (by grind only) (by grind only)
  have wd := B.end_index h mt
  have le : B.d ≤ d-1 := by omega
  have left := B.left_mesh.finer le
  have image := B.child_mesh le (show OnMesh t (d-1+1) by rwa [show d-1+1=d by omega])
  have gap := (mt.sub (B.left_mesh.finer (by omega))).minimal (by have := h.1; grind only)
  have ins : B.left < t-G ∧ t-G < B.edge := by have := h.2; grind only
  have supp : Model (B.child t-2*G) := by
    rw [show B.child t-2*G = B.child (t-G) by unfold child; grind only]
    exact (B.affine (t := t-G) ⟨by have := ins.1; grind only,ins.2⟩).mp m
  let K := B.cap-B.child t
  have mk : OnMesh K (d-1) := (B.cap_mesh.finer le).sub image
  have nk : 0 ≤ K := by unfold K; have := B.end_bounds h; grind only
  have hs := B.range (t := t-G) ⟨by have := ins.1; grind only,ins.2⟩
  have bound : K+2*G ≤ bit B.d := by unfold K child; unfold child at hs; grind only
  have dbl := double_bit (d := d) (by omega)
  have pr := trim_prefix B.base_mem
    (B.g.2.finer (show B.k ≤ B.d by have := B.kd; omega)) mk nk
    (by grind only : 0 ≤ 2*G) (by grind only) bound
    (by rw [show B.base+1-(K+2*G) = B.child t-2*G by unfold K cap; grind only]; exact supp)
  refine ⟨wd,left,image,(B.limit_child h).mp lim,ins,supp,pr.1,?_⟩
  intro lt
  have pk : 0 < K := by
    have := B.child_edge
    unfold K child
    unfold child at this
    grind only
  have ge := mk.minimal pk
  have more : B.d+2 ≤ d := by
    by_cases e : d = B.d+1
    · rw [show d-1=B.d by omega] at ge
      grind only
    omega
  rw [dbl]
  exact ⟨more,pr.2 pk⟩

theorem move_deficit {a : Rat} {j : Nat} (ma : Model a) (mx : Model x)
    (le : a ≤ x) (aa : OnMesh a j) (ax : OnMesh x k)
    (lo : 0 ≤ G) (ba : G ≤ bit j) (bx : G ≤ bit k)
    (m : Model (a+1-G)) : Model (x+1-G) := by
  obtain ⟨v,hv,eq,src⟩ :=
    (arbitrary_test ma (deficit_dyadic ma m) lo ⟨j,aa,ba⟩).mp m
  rw [← eq]
  exact (model_test mx ax hv (by grind only)).mpr
    (nested ma mx le aa ax hv hv (by grind only) (by grind only) (Dom.self v) src)

/-- Recover a small deficit at any later wall. One never needs to
assume the rounded upper point is itself a wall. -/
theorem rounded_transfer (mx : Model x) (ax : OnMesh x d)
    (mt : OnMesh t d) (le : t ≤ x+1) (lo : 0 ≤ G)
    (sm : G < bit d) (m : Model (t-G)) : Model (x+1-G) := by
  by_cases zero : G = 0
  · rw [show x+1-G=x+1 by grind only]; exact model_add_one mx
  have pos : 0 < G := by grind only
  have lim := round_up_limit m mt (by grind only) (by grind only)
  by_cases wall : Wall t
  · exact move_deficit (show Model (t-1) from wall) mx (by grind only)
      (mt.sub (OnMesh.one _)) ax lo (by grind only) (by grind only)
      (by rw [show t-1+1-G=t-G by grind only]; exact m)
  obtain ⟨B,h⟩ := Cell.end_exists lim wall
  have data := B.support h mt pos sm m
  have wd := data.width
  have kd := B.kd
  have bd := bit_mono (show B.d+1 ≤ d from wd)
  have := bit_twice B.d
  have a := B.g.2.finer (show B.k ≤ B.d by omega)
  have s := halve_deficit B.base_mem a (f := 2*G) (by grind only) (by grind only) data.base
  rw [show 2*G/2=G by grind] at s
  have lt := (B.end_bounds h).1
  unfold Cell.cap at lt
  exact move_deficit B.base_mem mx (by grind only) a ax lo (by grind only) (by grind only) s

end Pilot.Digit
