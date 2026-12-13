import Results.SharedScan
import Results.Bounds

/-! Straight-line programs for fusible numbers. Both instructions and
register contents are listed newest first. Address zero denotes the most
recent result. A final output may select any register. -/
namespace ENX.Sharing
open Pilot Pilot.Digit ENX.Scan

abbrev Code := List (Nat × Nat)
inductive Exec : Code → List Rat → Prop where
  | start : Exec [] [0]
  | gate : Exec P V → V[i]? = some x → V[j]? = some y →
      x < y+1 → y < x+1 → Exec ((i,j)::P) (((x+y+1)/2)::V)

variable {P : Code} {V : List Rat} {x y : Rat} {k n : Nat}

theorem Exec.zero (e : Exec P V) : (0:Rat) ∈ V := by
  induction e with
  | start => simp
  | gate _ _ _ _ _ ih => exact List.mem_cons.mpr (.inr ih)

theorem Exec.size (e : Exec P V) : V.length = P.length + 1 := by
  induction e with
  | start => rfl
  | gate _ _ _ _ _ ih => simp [ih]

theorem Exec.bounds (e : Exec P V) (v : x ∈ V) :
    F x ∧ OnMesh x P.length ∧ 2*x ≤ (P.length:Rat) := by
  induction e generalizing x with
  | start =>
    simp only [List.mem_singleton] at v
    subst x
    exact ⟨(model_tree _).mp zero_model,OnMesh.integer 0 0,by simp⟩
  | @gate P V i a j b t l r ab ba ih =>
    rw [List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    rcases List.mem_cons.mp v with rfl|m
    · obtain ⟨u,w,h⟩ := ih (List.mem_iff_getElem?.mpr ⟨i,l⟩)
      obtain ⟨g,z,f⟩ := ih (List.mem_iff_getElem?.mpr ⟨j,r⟩)
      refine ⟨(tree_iff _).mpr ?_,((w.add z).add (OnMesh.one _)).half,by grind⟩
      exact .fuse _ _ ((tree_iff _).mp u) ((tree_iff _).mp g) ab ba
    · obtain ⟨a,b,c⟩ := ih m
      exact ⟨a,b.finer (Nat.le_succ _),by grind only⟩

/-- Delete unused invalid gates and turn every retained instruction
into two genuine backward references. -/
theorem compile (H : Gates) :
    ∃ P V, Exec P V ∧ P.length ≤ H.length ∧ ∀ x, Holds H x → x ∈ V := by
  induction H with
  | nil =>
    refine ⟨_,_,.start,Nat.le_refl _,?_⟩
    rintro x ⟨h,w⟩
    cases w
    simp
  | cons g H ih =>
    obtain ⟨a,b⟩ := g
    obtain ⟨P,V,e,l,u⟩ := ih
    by_cases d : Holds H a ∧ Holds H b ∧ a < b+1 ∧ b < a+1
    · obtain ⟨i,v⟩ := List.mem_iff_getElem?.mp (u _ d.1)
      obtain ⟨j,w⟩ := List.mem_iff_getElem?.mp (u _ d.2.1)
      have f := e.gate v w d.2.2.1 d.2.2.2
      refine ⟨_,_,f,Nat.succ_le_succ l,?_⟩
      rintro x ⟨h,t⟩
      cases t with
      | zero => exact f.zero
      | old s => exact List.mem_cons.mpr (.inr (u _ ⟨_,s⟩))
      | fuse => simp
    · refine ⟨_,_,e,Nat.le.step l,?_⟩
      rintro x ⟨h,t⟩
      cases t with
      | zero => exact e.zero
      | old s => exact u _ ⟨_,s⟩
      | fuse s t q r => exact False.elim (d ⟨⟨_,s⟩,⟨_,t⟩,q,r⟩)

theorem Exec.translate (e : Exec P V) (v : x ∈ V) (n : Nat) :
    ∃ Q W, Exec Q W ∧ Q.length = P.length+2*n ∧ x+(n:Rat) ∈ W := by
  induction n with
  | zero => exact ⟨_,_,e,by simp,by rwa [show x+((0:Nat):Rat)=x by grind]⟩
  | succ n ih =>
    obtain ⟨Q,W,a,b,t⟩ := ih
    obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp t
    have d := a.gate h h (by grind only) (by grind only)
    have u (y : Rat) (L : List Rat) : (y::L)[0]? = some y := rfl
    have f := d.gate (u _ _) (u _ _) (by grind only) (by grind only)
    refine ⟨_,_,f,by simp [b]; omega,List.mem_cons.mpr (.inl ?_)⟩
    rw [Rat.natCast_add,Rat.natCast_ofNat]; grind

def allowance (k : Nat) := 2+k*((k+1)*rowCost k)

theorem allowance_eq (k : Nat) :
    allowance k = 2*k^3+4*k^2+2*k+2 := by
  unfold allowance rowCost unitCost
  grind

theorem shared_code (m : Model x) (mesh : OnMesh x k)
    (lo : (n:Rat) ≤ x) (hi : x < (n:Rat)+1) :
    ∃ P V, Exec P V ∧ x ∈ V ∧ P.length ≤ 2*n+allowance k := by
  let a := min n k
  let d := n-a
  have e : (n:Rat) = (a:Rat)+(d:Rat) := by
    rw [← Rat.natCast_add,show a+d=n by unfold d a; omega]
  have l : (a:Rat) ≤ x-(d:Rat) := by grind only
  have u : x-(d:Rat) < (a:Rat)+1 := by grind only
  have g := mesh.sub (nat_mesh d k)
  have b : Model (x-(d:Rat)) := by
    by_cases h : n ≤ k
    · rwa [show d=0 by unfold d a; omega, show ((0:Nat):Rat)=0 by rfl,show x-0=x by grind only]
    by_cases q : x-(d:Rat) = (a:Rat)
    · rw [q]; exact integer_model _
    exact wide_unit g (by grind only : (a:Rat) < x-(d:Rat)) (Rat.le_of_lt u)
      (by unfold a; omega)
  obtain ⟨H,h,w⟩ := shared_representation b g l u
  obtain ⟨P,V,t,r,v⟩ := compile H
  obtain ⟨Q,W,c,z,y⟩ := t.translate (v _ w) d
  rw [show x-(d:Rat)+(d:Rat)=x by grind only] at y
  have le : k*((a+1)*rowCost k) ≤ k*((k+1)*rowCost k) := Nat.mul_le_mul_left k (Nat.mul_le_mul_right (rowCost k)
    (Nat.succ_le_succ (show a ≤ k by unfold a; omega)))
  have na : a+d=n := by unfold d a; omega
  exact ⟨_,_,c,y,by unfold allowance; omega⟩

theorem small_program (f : F x) :
    ∃ P V, Exec P V ∧ x ∈ V ∧ 2*x ≤ (P.length:Rat) ∧
      x.den.log2 ≤ P.length ∧ P.length ≤ 2*x.floor.toNat+allowance x.den.log2 := by
  have m := (model_tree _).mpr f
  obtain ⟨l,h⟩ := unit_floor (nonneg m)
  obtain ⟨P,V,e,v,g⟩ := shared_code m (den_mesh (den_power (model_dyadic m))) l h
  obtain ⟨_,b,c⟩ := e.bounds v
  exact ⟨P,V,e,v,c,precision_le b,g⟩
end ENX.Sharing
