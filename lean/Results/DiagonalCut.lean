import Results.OneShift
namespace ENX
open Pilot.Digit ENX.Ord

theorem Ord.fast_multiple {a : ENX.Ord} (o : OK a) (nz : a ≠ z)
    {t : Nat} (p : 0 < t) : t ∣ fast a t := by
  induction a using ENX.Ord.wf.induction generalizing t with
  | h a ih =>
    have sub := down_sub t o nz
    by_cases e : down t a = z
    · have s : a.inc = true := by
        cases l : a.inc with
        | true => rfl
        | false =>
          have v := ENX.Ord.skip o l (show OK z from True.intro)
            (by cases a with
                | z => contradiction
                | node => exact zero_lt)
            (show norm z < t from p)
          rw [e] at v
          exact False.elim (irrefl _ v)
      have eq := inc_pred o s t
      rw [e] at eq
      rw [←eq,fast_eq (succ_spec (show OK z from True.intro) t).1 p]
      change t ∣ ENX.Ord.F (nat 1) t
      rw [F_one _ p]
      exact Nat.dvd_mul_right _ _
    have m {u : Nat} (pu : 0 < u) := ih _ sub sub.1 e pu
    rw [fast_step o nz]
    split
    · suffices ∀ i u, 0 < u → u ∣ ENX.Ord.iter (fast (down t a)) i u from this _ _ p
      intro i
      induction i with
      | zero => intro u _; exact Nat.dvd_refl _
      | succ i hyp =>
        intro u pu
        rw [ENX.Ord.iter]
        exact Nat.dvd_trans (m pu) (hyp _ (Nat.lt_of_lt_of_le pu (Stretch.fast_ge sub.1 pu)))
    · exact m p

theorem strict_reciprocal (n : Nat) (hn : 4 ≤ n) :
    1/spacing (integerPoint n) < (fast (tower (n-1)) 3 : Rat) := by
  have h := (largest_gap_upper n hn).2.2.1
  rw [Stretch.reciprocal,Rat.natCast_le_natCast] at h
  rw [Stretch.reciprocal,Rat.natCast_lt_natCast]
  have v := Ord.fast_multiple (tower_ok (n-1))
    (by cases n-1 <;> simp [tower,pow]) (show 0 < 3 by decide)
  have f (j : Nat) : ¬ 3 ∣ 2^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ]; omega
  exact Nat.lt_of_le_of_ne h (fun e => f _ (e.symm ▸ v))

/-- The exact cut in the positive diagonal arguments. The comparison
is strict on both sides, even at the smallest applicable upper input. -/
theorem diagonal_cut (n : Nat) (hn : 4 ≤ n) :
    let g := spacing (integerPoint n)
    (diagonal (n-2) : Rat) < 1/g ∧ 1/g < (diagonal (n-1) : Rat) ∧
    ∀ j : Nat, 0 < j →
      ((diagonal j : Rat) < 1/g ↔ j ≤ n-2) ∧
      (1/g < (diagonal j : Rat) ↔ n-1 ≤ j) := by
  obtain ⟨_,_,_,lo,_,hi⟩ := one_shift_bounds n hn
  have top : 1/spacing (integerPoint n) < (diagonal (n-1) : Rat) := by
    have := strict_reciprocal n hn
    have := Rat.natCast_le_natCast.mpr hi
    grind only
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
