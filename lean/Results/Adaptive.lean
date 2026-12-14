import Results.Saturation
import Results.Trim
import Results.Rays

/-! Adaptive code generation and exact eventual growth. -/
namespace ENX.Sharing
open Pilot Pilot.Digit ENX.Scan ENX.Mesh
variable {k n m : Nat} {x : Rat}

def extra (k : Nat) := 2 + k*((Mesh.start k+1)*rowCost k)

theorem extra_eq (k : Nat) :
    extra k = 2+2*k*(k+1)*(Mesh.start k+1) := by
  unfold extra rowCost unitCost
  grind

theorem extra_le (k : Nat) :
    extra k ≤ 2+2*k*(k+1)*(k.log2+1) := by
  rw [extra_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ (start_le k))) _

namespace Emit

def reduceAt (x : Rat) (n k : Nat) : Program :=
  let a := min n (Mesh.start k)
  let d := n-a
  let y := x-(d:Rat)
  move (assemble (localPlan y a k) y) d

theorem reduceAt_ok (m : Model x) (mesh : OnMesh x k)
    (lo : (n:Rat) ≤ x) (hi : x < (n:Rat)+1) :
    Gives (reduceAt x n k) x ∧ (reduceAt x n k).1.length ≤ 2*n+extra k := by
  let a := min n (Mesh.start k)
  let d := n-a
  have e : (n:Rat) = (a:Rat)+(d:Rat) := by
    rw [← Rat.natCast_add,show a+d=n by unfold d a; omega]
  have l : (a:Rat) ≤ x-(d:Rat) := by grind only
  have u : x-(d:Rat) < (a:Rat)+1 := by grind only
  have g := mesh.sub (nat_mesh d k)
  have b : Model (x-(d:Rat)) := by
    by_cases h : n ≤ Mesh.start k
    · rwa [show d=0 by unfold d a; omega, show ((0:Nat):Rat)=0 by rfl,show x-0=x by grind only]
    exact (model_tree _).mpr (((exact_tail k a).1.mp (by unfold a; omega)) _ g l)
  obtain ⟨v,w⟩ := local_ok b g l u
  obtain ⟨r,z⟩ := assemble_ok w
  obtain ⟨t,y⟩ := move_ok r d
  rw [show x-(d:Rat)+(d:Rat)=x by grind only] at t
  have le : k*((a+1)*rowCost k) ≤ k*((Mesh.start k+1)*rowCost k) := Nat.mul_le_mul_left k (Nat.mul_le_mul_right (rowCost k)
    (Nat.succ_le_succ (show a ≤ Mesh.start k by unfold a; omega)))
  have na : a+d=n := by unfold d a; omega
  refine ⟨t,?_⟩
  unfold reduceAt extra
  dsimp only
  unfold d a at *
  omega

def adaptive (x : Rat) : Option Code :=
  if member x then some (shrink (reduceAt x x.floor.toNat x.den.log2)).1 else none

theorem adaptive_ok (x : Rat) :
    (adaptive x = none ↔ ¬ F x) ∧
    ∀ P, adaptive x = some P →
      (∃ V, Exec P (x::V) ∧ (x::V).Nodup ∧ Useful P (x::V) [x]) ∧
      P.length ≤ 2*x.floor.toNat+2+2*x.den.log2*(x.den.log2+1)*(Mesh.start x.den.log2+1) := by
  unfold adaptive
  split
  next h =>
    have f := (member_iff _).mp h
    have m := (model_tree _).mpr f
    obtain ⟨l,u⟩ := unit_floor (nonneg m)
    obtain ⟨g,t⟩ := reduceAt_ok m (den_mesh (den_power (model_dyadic m))) l u
    obtain ⟨c,b⟩ := shrink_ok g
    refine ⟨by simp [f],?_⟩
    intro P e
    cases e
    rw [extra_eq] at t
    exact ⟨c.head,by omega⟩
  next h => simp [← member_iff,h]
end Emit

theorem Optimal.adaptive_bound (o : Optimal x m) (mesh : OnMesh x k)
    (lo : (n:Rat) ≤ x) (hi : x < (n:Rat)+1) : m ≤ 2*n+extra k := by
  obtain ⟨P,V,e,v,_⟩ := o.1
  obtain ⟨⟨W,f,w⟩,l⟩ := Emit.reduceAt_ok ((model_tree _).mpr (e.bounds v).1) mesh lo hi
  exact Nat.le_trans (o.2 _ W f (List.mem_iff_getElem?.mpr ⟨_,w⟩)) l

def onset (k : Nat) := 3*extra k / 2

theorem onset_spec (k : Nat) :
    Mesh.start k ≤ onset k ∧ 2*onset k ≤ 3*extra k ∧ 3*extra k < 2*onset k+3 := by
  have l := start_le k
  have p : k.log2 ≤ k := Nat.log2_le_self _
  have u : k ≤ k*((Mesh.start k+1)*rowCost k) :=
    Nat.le_mul_of_pos_right k (Nat.mul_pos (Nat.succ_pos _) (by unfold rowCost; omega))
  unfold onset extra
  omega

theorem optimal_tail (mesh : OnMesh x k) (lo : (n:Rat) ≤ x) (hi : x < (n:Rat)+1)
    (large : onset k ≤ n) :
    ∃ m, m ≤ 2*n+extra k ∧ ∀ d : Nat, Optimal (x+(d:Rat)/2) (m+d) := by
  have f := (exact_tail k n).1.mp (Nat.le_trans (onset_spec k).1 large) x mesh lo
  cases s : shortest x with
  | none => exact False.elim (((shortest_correct x).1.mp s) f)
  | some P =>
    have o := ((shortest_correct x).2 _ s).2
    have b := o.adaptive_bound mesh lo hi
    refine ⟨_,b,o.ray ?_⟩
    have t := (onset_spec k).2.2
    have v := Rat.natCast_lt_natCast.mpr (show 3*P.length < 8*n+3 by omega)
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at v
    grind only
end ENX.Sharing
