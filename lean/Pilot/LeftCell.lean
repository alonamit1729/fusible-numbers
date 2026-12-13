import Pilot.Edges
import Pilot.FullCutoff

/-! The cell immediately to the left of a nonwall limit.
B.child is the affine map on the entire closed interval. It can
differ from A at the right edge. -/
namespace Pilot.Digit
open Pilot.Exchange
variable {t x : Rat} {d : Nat}

theorem OnMesh.twice (h : OnMesh x (d+1)) : OnMesh (2*x) d := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,by rw [hz,← bit_twice d,Rat.mul_add]; grind only⟩

theorem OnMesh.half (h : OnMesh x d) : OnMesh (x/2) (d+1) := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,by rw [hz,← bit_twice d,Rat.mul_add]; grind⟩

theorem OnMesh.one (d : Nat) : OnMesh 1 d := OnMesh.integer 1 d

namespace Cell
variable (B : Cell)

def EndsAt (t : Rat) : Prop := B.left < t ∧ t ≤ B.edge

theorem left_mesh : OnMesh B.left B.d :=
  (((B.g.2.finer (Nat.le_succ _)).add (OnMesh.bit_self (B.k+1))).finer B.kd
    |>.add (OnMesh.one _)).sub (OnMesh.bit_self _)

theorem cap_mesh : OnMesh B.cap B.d :=
  (B.g.2.finer (show B.k ≤ B.d by have := B.kd; omega)).add (OnMesh.one _)

theorem fixed_mesh : OnMesh B.fixed B.d :=
  (((B.g.2.add (OnMesh.bit_self _)).finer (show B.k ≤ B.d by have := B.kd; omega))).sub
    (OnMesh.bit_self _)

theorem child_mesh (le : B.d ≤ d) (mt : OnMesh t (d+1)) : OnMesh (B.child t) d :=
  (mt.twice.sub (OnMesh.one _)).sub (B.fixed_mesh.finer le)

theorem mesh_back (le : B.d ≤ d) (mt : OnMesh (B.child t) d) : OnMesh t (d+1) := by
  have h := ((mt.add (B.fixed_mesh.finer le)).add (OnMesh.one _)).half
  rwa [show (B.child t+B.fixed+1)/2 = t by unfold child; grind] at h

theorem edge_lim : Limit Model B.edge := by
  let D : Cell := ⟨B.base,B.k,B.d+1,B.g,by have := B.kd; omega⟩
  exact D.left_limit

theorem child_edge : B.child B.edge = B.cap := by
  have h := B.formula B.edge
  have := bit_twice B.d
  unfold edge at *
  grind only

theorem closed_affine (lo : B.left ≤ t) (hi : t ≤ B.edge) :
    Model t ↔ Model (B.child t) := by
  by_cases h : t = B.edge
  · rw [h,B.child_edge]
    exact iff_of_true (modelClosed B.edge_lim) (model_add_one B.base_mem)
  exact B.affine ⟨lo,by grind only⟩

theorem end_exists (lim : Limit Model t) (nw : ¬ Wall t) : ∃ B : Cell, B.EndsAt t := by
  obtain ⟨C,h⟩ := exists_cell (limit_ge_one lim)
  by_cases e : C.left = t
  · have ge : C.k+1 ≤ C.d-1 := by
      have := C.kd
      by_cases eq : C.d = C.k+1
      · apply False.elim
        apply nw
        unfold Wall
        rw [← e,show C.left-1 = C.base by unfold left top; rw [eq]; grind only]
        exact C.base_mem
      omega
    let D : Cell := ⟨C.base,C.k,C.d-1,C.g,ge⟩
    refine ⟨D,?_⟩
    change C.top-bit (C.d-1) < t ∧ t ≤ C.top-bit (C.d-1+1)
    have := bit_lt (show C.d-1 < C.d by omega)
    rw [show C.d-1+1=C.d by omega,← e]
    unfold left
    grind only
  exact ⟨C,by unfold Contains at h; unfold EndsAt; grind only⟩

theorem end_bounds (h : B.EndsAt t) : B.cap < t ∧ B.child t ≤ B.cap ∧
    B.cap - bit B.d < B.child t := by
  have hf := B.formula t
  have := bit_mono B.kd
  have := bit_twice B.d
  unfold EndsAt left edge top at h
  unfold top cap at hf
  unfold cap
  grind only

theorem limit_child (h : B.EndsAt t) : Limit Model t ↔ Limit Model (B.child t) := by
  obtain ⟨lo,hi⟩ := h
  constructor
  · intro lim z zt
    obtain ⟨s,ms,a,b⟩ := lim (max B.left ((z+1+B.fixed)/2)) (by
      unfold child at zt; grind)
    have hs : B.Contains s := by unfold Contains; grind
    exact ⟨B.child s,(B.affine hs).mp ms,by unfold child; grind,by unfold child; grind only⟩
  · intro lim z zt
    obtain ⟨s,ms,a,b⟩ := lim (B.child (max B.left z)) (by unfold child; grind)
    let y := (s+1+B.fixed)/2
    have e : B.child y = s := by unfold child y; grind
    have yb : max B.left z < y ∧ y < t := by unfold child at a b e; grind
    have hs : B.Contains y := by unfold Contains; grind
    exact ⟨y,(B.affine hs).mpr (e.symm ▸ ms),by grind,yb.2⟩

theorem end_index (h : B.EndsAt t) (mt : OnMesh t d) : B.d+1 ≤ d := by
  have len : B.edge-B.left = bit (B.d+1) := by
    have := bit_twice B.d
    unfold edge left
    grind only
  by_cases e : B.d+1 ≤ d
  · exact e
  have := ((mt.finer (show d ≤ B.d by omega)).sub B.left_mesh).minimal
    (by have := h.1; grind only)
  have := h.2
  have := bit_lt (Nat.lt_succ_self B.d)
  grind only

end Cell
end Pilot.Digit
