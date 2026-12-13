import Results.Power
namespace ENX
open Pilot Pilot.Digit ENX.Ord

namespace Stretch

theorem room_nat (n : Nat) : n ≤ exponent (n:Rat) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Rat.natCast_add,Rat.natCast_ofNat]
    have := wall_double (integer_model n)
    omega

theorem fast_lower (n t : Nat) (p : 0 < t) (l : t ≤ exponent ((n:Rat)+1+1)+2) :
    fast (tower n) t ≤ exponent ((n:Rat)+1+1+1+1) := by
  have v := (towers n).narrow (Nat.le_refl _)
  have d : Last (pow (tower (n+1))) (tower (n+1)) := .endTerm .. 
  rw [fast_eq (tower_ok _) p]
  exact v.hardy d p (by change norm (tower (n+1)) ≤ t; rw [tower_norm]; omega) l

theorem height_lower (n : Nat) (p : 0 < n) :
    diagonal n ≤ exponent ((n+4:Nat):Rat) := by
  have l := room_nat (n+2)
  rw [show ((n+2:Nat):Rat)=(n:Rat)+1+1 by rw [Rat.natCast_add,Rat.natCast_ofNat]; grind] at l
  rw [show ((n+4:Nat):Rat)=(n:Rat)+1+1+1+1 by rw [Rat.natCast_add,Rat.natCast_ofNat]; grind]
  exact fast_lower n n p (by omega)

theorem reciprocal (n : Nat) :
    1/spacing (integerPoint n) = ((2^(exponent (n:Rat)+1):Nat):Rat) := by
  rw [spacing_eq (integerPoint n) (gap_exp (integer_model n)),bit_formula,
    Rat.natCast_pow,Rat.natCast_ofNat,Rat.div_def,Rat.div_def,Rat.one_mul,Rat.one_mul,Rat.inv_inv]
  rfl

theorem diag_mono {n m : Nat} (p : 0 < n) (l : n ≤ m) :
    diagonal n ≤ diagonal m := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step m l ih =>
    have pm := Nat.lt_of_lt_of_le p l
    apply Nat.le_trans ih
    unfold diagonal
    rw [fast_eq (tower_ok m) (by omega),fast_eq (tower_ok (m+1)) (by omega)]
    change H (tower (m+1)) m ≤ H (tower (m+2)) (m+1)
    obtain ⟨j,h,e⟩ := visit_value (tower_ok (m+2)) (tower_ok (m+1))
      (Rank.tower_lt (m+1)) (t:=m+1) (by rw [tower_norm]; omega)
    rw [e]
    exact H_mono (tower_ok _) (by rw [tower_norm]; omega) (by omega)
end Stretch

/-- The lower estimate is independent of an imported gap theorem.
It also applies to the maximum height before exponentiation. -/
theorem inverse_gap_lower (n : Nat) (hn : 5 ≤ n) :
    (diagonal (n-4) : Rat) < 1/spacing (integerPoint n) := by
  have h := Stretch.height_lower (n-4) (by omega)
  rw [show n-4+4=n by omega] at h
  rw [Stretch.reciprocal,Rat.natCast_lt_natCast]
  exact Nat.lt_trans (Nat.lt_succ_of_le h) Nat.lt_two_pow_self

theorem largest_gap_bounds (n : Nat) (hn : 5 ≤ n) :
    let g := spacing (integerPoint n)
    0 < g ∧
    (∀ x : Point, (n:Rat) ≤ x.val → spacing x ≤ g ∧ (spacing x = g ↔ x.val = n)) ∧
    (diagonal (n-4) : Rat) < 1/g ∧
    1/g ≤ (fast (tower (n-1)) 3 : Rat) ∧
    fast (tower (n-1)) 3 ≤ diagonal (n-1) := by
  obtain ⟨p,q,u⟩ := largest_gap_upper n (by omega)
  exact ⟨p,q,inverse_gap_lower n hn,u⟩

theorem paper_gap_bounds (n : Nat) (hn : 8 ≤ n) :
    let g := spacing (integerPoint n)
    0 < g ∧
    (∀ x : Point, (n:Rat) ≤ x.val → spacing x ≤ g ∧ (spacing x = g ↔ x.val = n)) ∧
    (diagonal (n-7) : Rat) ≤ 1/g ∧
    1/g ≤ (fast (tower (n-1)) 3 : Rat) ∧
    fast (tower (n-1)) 3 ≤ diagonal (n-1) := by
  obtain ⟨p,q,l,u⟩ := largest_gap_bounds n (by omega)
  exact ⟨p,q,Rat.le_trans (Rat.natCast_le_natCast.mpr
    (Stretch.diag_mono (by omega) (by omega))) (Rat.le_of_lt l),u⟩
end ENX

