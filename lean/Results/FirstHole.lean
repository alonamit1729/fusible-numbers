import Results.Saturation

namespace ENX.Mesh
open Pilot Pilot.Digit ENX.Scan ENX.Ord

/-- There is exactly one exception on the entire first failing mesh. -/
theorem one_hole (n : Nat) :
    let k := exponent (n:Rat)+2
    start (k-1) ≤ n ∧ start k = n+1 ∧
    ∀ x : Rat, OnMesh x k → (n:Rat) ≤ x → (¬ ENX.F x ↔ x=(n:Rat)+bit k) := by
  intro k
  have p := gap_exp (integer_model n)
  have s := p.next_integer (gap_exp (integer_model (n+1)))
  have a := start_iff (k:=k) (n:=n)
  have b := start_iff (k:=k) (n:=n+1)
  have d : start k = n+1 := by unfold k at *; omega
  refine ⟨start_iff.mpr (by unfold k; omega),d,?_⟩
  intro x mesh lo
  refine ⟨fun bad => ?_,?_⟩
  · by_cases e : x=(n:Rat)
    · exact (bad (e.symm ▸ (model_tree _).mp (integer_model n))).elim
    have := (mesh.sub (nat_mesh n k)).minimal (by grind only)
    by_cases u : x ≤ (n:Rat)+1
    · by_cases q : x = (n:Rat)+bit k
      · exact q
      have lt : (n:Rat)+bit k < x := by grind only
      exact (bad ((model_tree _).mp (p.grid mesh lt u))).elim
    have l : ((n+1:Nat):Rat) ≤ x := by grind
    exact (bad ((exact_tail k (n+1)).1.mp (Nat.le_of_eq d) x mesh l)).elim
  · rintro rfl
    exact (exact_tail k n).2.mp (by omega)

/-- The diagonal itself realizes the lower alternative, and the precision
just below the next diagonal realizes the upper alternative. -/
theorem both_ends (j : Nat) (p : 2 ≤ j) :
    start (diagonal j) = j+2 ∧ start (diagonal (j+1)-1) = j+3 ∧
    diagonal j < diagonal (j+1)-1 := by
  have a := input_two (j-2)
  rw [show j-2+3=j+1 by omega,show j-2+2=j by omega] at a
  have b : fast (tower j) 2 ≤ diagonal j := tower_arg j (by decide) p
  have c : exponent ((j+1:Nat):Rat)+1 < 2^(exponent ((j+1:Nat):Rat)+1) :=
    Nat.lt_two_pow_self
  have d := Stretch.one_shift (j-1)
  rw [show j-1+1=j by omega,show j-1+3=j+2 by omega] at d
  have e := input_two (j-1)
  rw [show j-1+3=j+2 by omega,show j-1+2=j+1 by omega] at e
  have f : fast (tower (j+1)) 2 ≤ diagonal (j+1) := tower_arg _ (by decide) (by omega)
  have g : exponent ((j+2:Nat):Rat)+1 < 2^(exponent ((j+2:Nat):Rat)+1) :=
    Nat.lt_two_pow_self
  have := start_iff (k:=diagonal j) (n:=j+1)
  have := start_iff (k:=diagonal j) (n:=j+2)
  have := start_iff (k:=diagonal (j+1)-1) (n:=j+2)
  have := start_iff (k:=diagonal (j+1)-1) (n:=j+3)
  have := Stretch.one_shift j
  omega

/-- Least universal translation base, even if the input is promised fusible. -/
theorem translate_iff (k a : Nat) :
    start k ≤ a ↔
    ∀ r : Rat, OnMesh r k → 0 ≤ r → r < 1 → ∀ n : Nat, a ≤ n →
      ENX.F (r+(n:Rat)) → ENX.F (r+(a:Rat)) := by
  constructor
  · intro t r mesh lo _ _ _ _
    exact (exact_tail k a).1.mp t _ (mesh.add (nat_mesh a _)) (by grind only)
  intro q
  by_cases h : k=0
  · rw [start_iff]; omega
  have u := bit_lt (show 0<k by omega)
  rw [bit] at u
  let n := max a (start k)
  have p := bit_pos k
  have f := (exact_tail k n).1.mp (Nat.le_max_right _ _) (bit k+(n:Rat))
    ((OnMesh.bit_self k).add (nat_mesh n _)) (by grind only)
  rw [(exact_tail k a).1, full_iff, Rat.add_comm]
  exact q (bit k) (.bit_self _) (Rat.le_of_lt p) u n (Nat.le_max_left _ _) f
end ENX.Mesh
