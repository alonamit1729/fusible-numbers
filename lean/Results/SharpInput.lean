import Results.TwoSteps

namespace ENX
open Pilot.Digit ENX.Ord

theorem height_margin (m : Nat) :
    let h := exponent ((m+2:Nat):Rat)
    6 ≤ h ∧ h+8 ≤ 2^(h+1) := by
  have a := Stretch.wall_double (integer_model m)
  have b := Stretch.wall_double (integer_model (m+1))
  rw [show (m:Rat)+1=((m+1:Nat):Rat) by grind] at a
  rw [show ((m+1:Nat):Rat)+1=((m+2:Nat):Rat) by grind] at b
  refine ⟨by omega,?_⟩
  suffices ∀ n : Nat, 6 ≤ n → n+8 ≤ 2^(n+1) from this _ (by omega)
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro p
    by_cases e : n=5
    · subst n; decide
    rw [Nat.pow_succ]
    have := ih (by omega)
    omega

/-- Convert slack at one integer to a comparison at the next one. -/
theorem carry_gap (m u : Nat) (hu : 2^(exponent ((m+2:Nat):Rat)+1) ≤ u) :
    2^(exponent ((m+3:Nat):Rat)+1) < fast (tower (m+1)) u := by
  have h := (height_margin m).2
  have d := (grid_pair m).2
  let j := exponent ((m+2:Nat):Rat)+6
  have s := tower_double m (t:=j) (by unfold j; omega)
  have w := tower_double m (t:=j+1) (by unfold j; omega)
  have p := Stretch.fast_ge (tower_ok (m+1)) (t:=j+1) (by omega)
  have q := tower_arg (m+1) (t:=j+1+1) (u:=u) (by omega) (by unfold j; omega)
  unfold j at *
  omega

/-- The least useful *positive input* at the upper tower is two,
including the endpoint n=3. -/
theorem input_two (m : Nat) :
    2^(exponent ((m+3:Nat):Rat)+1) < fast (tower (m+2)) 2 := by
  have s := tower_arg (m+1) (t:=5) (u:=8) (by decide) (by decide)
  exact Nat.lt_of_lt_of_le (carry_gap m _ (Nat.le_trans (grid_pair m).1 s)) (tower_jump m)

/-- One successor above the previous tower already suffices at two. -/
theorem successor_two (m : Nat) :
    2^(exponent ((m+4:Nat):Rat)+1) < fast (succ (tower (m+2))) 2 := by
  rw [fast_succ (tower_ok _),Ord.iter,Ord.iter,Ord.iter]
  exact carry_gap (m+1) _ (Nat.le_of_lt (input_two m))

theorem gap_input_cut (n : Nat) (hn : 3 ≤ n) :
    let g := spacing (integerPoint n)
    0 < g ∧
    (∀ x : Point, (n:Rat) ≤ x.val → spacing x ≤ g ∧ (spacing x = g ↔ x.val = n)) ∧
    (diagonal (n-2) : Rat) < 1/g ∧ 1/g < (fast (tower (n-1)) 2 : Rat) ∧
    ∀ t : Nat, 0 < t →
      ((fast (tower (n-1)) t : Rat) < 1/g ↔ t = 1) ∧
      (1/g < (fast (tower (n-1)) t : Rat) ↔ 2 ≤ t) := by
  have a := largest_gap n
  refine ⟨a.1,a.2,?_⟩
  rw [Stretch.reciprocal,Rat.natCast_lt_natCast,Rat.natCast_lt_natCast]
  have d := Stretch.one_shift (n-3)
  have e := input_two (n-3)
  rw [show n-3+3=n by omega,show n-3+1=n-2 by omega] at d
  rw [show n-3+3=n by omega,show n-3+2=n-1 by omega] at e
  have l : exponent (n:Rat)+1 < 2^(exponent (n:Rat)+1) := Nat.lt_two_pow_self
  refine ⟨by omega,e,?_⟩
  intro t pt
  rw [Rat.natCast_lt_natCast,Rat.natCast_lt_natCast]
  by_cases h : t=1
  · rw [h,fast_one_arg (tower_ok _)]
    have := Stretch.room_nat n
    omega
  · have := tower_arg (n-1) (t:=2) (u:=t) (by decide) (by omega)
    omega

theorem diagonal_from_three (n : Nat) (hn : 3 ≤ n) :
    let g := spacing (integerPoint n)
    (diagonal (n-2) : Rat) < 1/g ∧ 1/g < (diagonal (n-1) : Rat) ∧
    ∀ j : Nat, 0 < j →
      ((diagonal j : Rat) < 1/g ↔ j ≤ n-2) ∧
      (1/g < (diagonal j : Rat) ↔ n-1 ≤ j) := by
  obtain ⟨_,_,lo,_,q⟩ := gap_input_cut n hn
  have top := ((q (n-1) (by omega)).2).mpr (by omega)
  change 1/spacing (integerPoint n) < (diagonal (n-1) : Rat) at top
  refine ⟨lo,top,?_⟩
  intro j pj
  by_cases h : j ≤ n-2
  · have := Rat.natCast_le_natCast.mpr (Stretch.diag_mono pj h)
    have ne : ¬ n-1 ≤ j := by omega
    exact ⟨iff_of_true (by grind only) h,iff_of_false (by grind only) ne⟩
  · have l : n-1 ≤ j := by omega
    have := Rat.natCast_le_natCast.mpr (Stretch.diag_mono (by omega) l)
    exact ⟨iff_of_false (by grind only) h,iff_of_true (by grind only) l⟩
end ENX
