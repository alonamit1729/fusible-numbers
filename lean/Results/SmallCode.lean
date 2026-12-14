import Results.Quadratic
import Results.AdaptiveSearch

namespace ENX.Sharing
open Pilot Pilot.Digit ENX.Scan ENX.Mesh
variable {x : Rat} {k n m : Nat}

def overhead (k : Nat) := 2+Emit.bill k (Mesh.start k) k

theorem overhead_bounds (k : Nat) :
    k ≤ overhead k ∧ overhead k ≤ 2+4*k*(k+1) ∧ overhead k ≤ extra k ∧
    overhead k = 2+k*(2*(Mesh.start k+1)+k)+k*(k+1)/2 := by
  have a := start_le k
  have p := Nat.log2_le_self k
  have v := Emit.bill_mono (Nat.le_trans a p) k
  have w := Emit.bill_simple k
  have c : k ≤ k*(2*(Mesh.start k+1)+k) := Nat.le_mul_of_pos_right _ (by omega)
  have u : k*(2*(Mesh.start k+1)+k)+k*(k+1)/2 ≤ 2*k*(k+1)*(Mesh.start k+1) := by
    have e : 2*k*(k+1)*(Mesh.start k+1) =
        k*(2*(Mesh.start k+1)+k)+k*k+2*k*k*Mesh.start k := by grind
    have b := Nat.le_mul_self k
    rw [Nat.mul_add k k 1,Nat.mul_one]
    omega
  rw [extra_eq]
  unfold overhead Emit.bill at *
  omega

namespace Emit

/-- Common cost proof for the original and the adaptive translation. -/
theorem move_bound {d a : Nat} (na : a+d=n) (lo : (n:Rat) ≤ x) (hi : x < (n:Rat)+1)
    (m : Model (x-(d:Rat))) (mesh : OnMesh x k) :
    let y := x-(d:Rat)
    (move (assemble (localPlan y a k) y) d).1.length ≤ 2*n+2+bill k a k := by
  intro y
  have e : (n:Rat) = (a:Rat)+(d:Rat) := by rw [← Rat.natCast_add,na]
  have l : (a:Rat) ≤ y := by unfold y; grind only
  have u : y < (a:Rat)+1 := by unfold y; grind only
  have h := (local_ok m (mesh.sub (nat_mesh d _)) l u).2
  obtain ⟨r,z⟩ := assemble_ok h
  have t := (move_ok r d).2
  have b := local_bound (k:=k) l u
  unfold y at *
  omega

theorem reduce_bound (m : Model x) (mesh : OnMesh x k) (lo : (n:Rat) ≤ x) (hi : x < (n:Rat)+1)
    {a : Nat} (an : a ≤ n) (ok : a=n ∨ Mesh.start k ≤ a) :
    let d := n-a
    let y := x-(d:Rat)
    (move (assemble (localPlan y a k) y) d).1.length ≤ 2*n+2+bill k a k := by
  intro d y
  have na : a+d=n := by unfold d; omega
  apply move_bound na lo hi _ mesh
  rcases ok with h|h
  · rwa [show d=0 by unfold d; omega,show x-((0:Nat):Rat)=x by grind]
  have e : (n:Rat) = (a:Rat)+(d:Rat) := by rw [← Rat.natCast_add,na]
  exact (model_tree _).mpr ((exact_tail k a).1.mp h _ (mesh.sub (nat_mesh d _)) (by grind only))

theorem reduced_cost (m : Model x) (mesh : OnMesh x k) (lo : (n:Rat) ≤ x) (hi : x < (n:Rat)+1) :
    (reduceAt x n k).1.length ≤ 2*n+overhead k := by
  have h := reduce_bound m mesh lo hi (Nat.min_le_left n (Mesh.start k)) (by omega)
  have a := bill_mono (Nat.min_le_right n (Mesh.start k)) k
  unfold reduceAt overhead
  dsimp only at h ⊢
  omega

theorem adaptive_quadratic (x : Rat) :
    (adaptive x = none ↔ ¬ F x) ∧
    ∀ P, adaptive x = some P →
      (∃ V, Exec P (x::V) ∧ (x::V).Nodup ∧ Useful P (x::V) [x]) ∧
      P.length ≤ 2*x.floor.toNat+overhead x.den.log2 ∧
      P.length ≤ 2*x.floor.toNat+2+4*x.den.log2*(x.den.log2+1) := by
  refine ⟨(adaptive_ok x).1,?_⟩
  intro P e
  refine ⟨((adaptive_ok x).2 _ e).1,?_⟩
  unfold adaptive at e
  split at e
  next t =>
    cases e
    have m := (model_tree _).mpr ((member_iff _).mp t)
    obtain ⟨l,u⟩ := unit_floor (nonneg m)
    have g := den_mesh (den_power (model_dyadic m))
    have v := (shrink_ok (reduceAt_ok m g l u).1).2
    have b := reduced_cost m g l u
    have := (overhead_bounds x.den.log2).2.1
    constructor <;> omega
  cases e

/-- The previous compiler already satisfies a quadratic bound unchanged. -/
theorem code_quadratic {P : Code} (e : code x = some P) :
    P.length ≤ 2*x.floor.toNat+2+4*x.den.log2*(x.den.log2+1) := by
  obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨q,w,rfl⟩ := Option.map_eq_some_iff.mp h
  have v := (shrink_ok ((generate_ok x).2 _ w).1).2
  unfold generate at w
  split at w
  next t =>
    cases w
    have m := (model_tree _).mpr ((member_iff _).mp t)
    obtain ⟨l,u⟩ := unit_floor (nonneg m)
    have g := den_mesh (den_power (model_dyadic m))
    have a := Nat.le_trans (start_le x.den.log2) (Nat.log2_le_self _)
    have b := reduce_bound m g l u (Nat.min_le_left x.floor.toNat x.den.log2) (by omega)
    have c := bill_mono (Nat.min_le_right x.floor.toNat x.den.log2) x.den.log2
    have d := bill_simple x.den.log2
    dsimp only at b
    unfold construct at v ⊢
    dsimp only at v ⊢
    omega
  cases w
end Emit

theorem Optimal.quadratic (o : Optimal x m) (mesh : OnMesh x k)
    (lo : (n:Rat) ≤ x) (hi : x < (n:Rat)+1) :
    2*n+x.den.log2/3 ≤ m ∧ m ≤ 2*n+overhead k := by
  obtain ⟨P,V,e,v,rfl⟩ := o.1
  have a := (model_tree _).mpr (e.bounds v).1
  obtain ⟨W,f,w⟩ := (Emit.reduceAt_ok a mesh lo hi).1
  exact ⟨e.start_bound v lo (d:=0) (by grind),
    Nat.le_trans (o.2 _ _ f (List.mem_iff_getElem?.mpr ⟨_,w⟩)) (Emit.reduced_cost a mesh lo hi)⟩
end ENX.Sharing
