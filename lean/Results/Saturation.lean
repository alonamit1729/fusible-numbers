import Results.SharpInput
import Results.Cursor

/-! The first integer from which a binary mesh has no further holes.
The executable search uses only the digit test. -/
namespace ENX.Mesh
open Pilot Pilot.Digit ENX.Scan ENX.Ord

variable {k n j : Nat} {x : Rat}

def Full (k n : Nat) := ∀ x : Rat, OnMesh x k → (n:Rat) ≤ x → ENX.F x

theorem first_step :
    ENX.F ((n:Rat)+bit k) ↔ k ≤ exponent (n:Rat)+1 := by
  rw [← model_tree]
  refine ⟨fun m => ?_,Stretch.up (integer_model _) (nat_mesh _ _)⟩
  have := bit_pos k
  have := (gap_exp (integer_model n)).1.le m (by grind only)
  by_cases h : k ≤ exponent (n:Rat)+1
  · exact h
  have := bit_lt (show exponent (n:Rat)+1 < k by omega)
  grind only

theorem later (l : n ≤ j) (h : k ≤ exponent (n:Rat)+1) :
    k ≤ exponent (j:Rat)+1 := by
  have := (gap_exp (integer_model n)).later (gap_exp (integer_model j)) l
  omega

theorem full_iff : Full k n ↔ ENX.F ((n:Rat)+bit k) := by
  constructor
  · intro a
    exact a _ ((nat_mesh n k).add (.bit_self _)) (by have := bit_pos k; grind only)
  intro m t mesh lo
  have u : 0 ≤ (n:Rat) := by grind
  obtain ⟨l,r⟩ := unit_floor (Rat.le_trans u lo)
  have le : n ≤ t.floor.toNat := by
    by_cases h : n ≤ t.floor.toNat
    · exact h
    have := Rat.natCast_le_natCast.mpr (show t.floor.toNat+1 ≤ n by omega)
    grind
  apply (model_tree _).mp
  by_cases e : t = (t.floor.toNat:Rat)
  · exact e.symm ▸ integer_model t.floor.toNat
  have h := later le (first_step.mp m)
  have := (mesh.sub (nat_mesh t.floor.toNat k)).minimal (by grind only)
  have := bit_lt (show k < exponent (t.floor.toNat:Rat)+2 by omega)
  exact (gap_exp (integer_model t.floor.toNat)).grid (mesh.finer (by omega))
    (by grind only) (Rat.le_of_lt r)

/-- Try consecutive integers, stopping at the first success or at the cap. -/
def seek (k : Nat) (i : Nat) : Nat → Nat
  | 0 => i
  | b+1 => if member ((i:Rat)+bit k) then i else seek k (i+1) b

theorem seek_spec (k i b j : Nat) :
    seek k i b ≤ j ↔ i ≤ j ∧ (i+b ≤ j ∨ k ≤ exponent (j:Rat)+1) := by
  induction b generalizing i with
  | zero => simp [seek]; omega
  | succ b ih =>
    rw [seek]
    split
    next m =>
      have h := first_step.mp ((member_iff _).mp m)
      exact ⟨fun l => ⟨l,.inr (later l h)⟩,And.left⟩
    next m =>
      rw [ih]
      have v : ¬ k ≤ exponent (i:Rat)+1 := fun e => m ((member_iff _).mpr (first_step.mpr e))
      by_cases e : i=j
      · subst j; omega
      omega

def start (k : Nat) := seek k 0 k.log2

theorem capacity (n : Nat) : 2^(n+1) ≤ exponent (n:Rat)+2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.pow_succ, Rat.natCast_add, Rat.natCast_ofNat]
    have := Stretch.wall_double (integer_model n)
    omega

theorem start_iff : start k ≤ n ↔ k ≤ exponent (n:Rat)+1 := by
  rw [start,seek_spec,Nat.zero_add]
  have a := capacity k.log2
  have p : k < 2^(k.log2+1) := Nat.lt_log2_self
  exact ⟨fun g => g.2.elim (fun l => later l (by omega)) id,
    fun g => ⟨Nat.zero_le _,.inr g⟩⟩

theorem start_le (k : Nat) : start k ≤ k.log2 := by
  rw [start,seek_spec]; exact ⟨Nat.zero_le _,.inl (by omega)⟩

theorem exact_tail (k n : Nat) :
    (start k ≤ n ↔ Full k n) ∧ (n < start k ↔ ¬ ENX.F ((n:Rat)+bit k)) := by
  rw [full_iff,first_step,start_iff,← Nat.not_le,start_iff]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- At a given diagonal scale only two consecutive answers are possible. -/
theorem inverse_band (j k : Nat) (p : 2 ≤ j) (l : diagonal j ≤ k) (h : k < diagonal (j+1)) :
    start k = j+2 ∨ start k = j+3 := by
  have a := input_two (j-2)
  rw [show j-2+3=j+1 by omega,show j-2+2=j by omega] at a
  have b : fast (tower j) 2 ≤ diagonal j := tower_arg j (by decide) p
  have c : exponent ((j+1:Nat):Rat)+1 < 2^(exponent ((j+1:Nat):Rat)+1) :=
    Nat.lt_two_pow_self
  have d := Stretch.one_shift j
  have e := start_iff (k:=k) (n:=j+1)
  have f := start_iff (k:=k) (n:=j+3)
  omega
end ENX.Mesh
