import Results.SharpInput
import Results.LocalVisit

namespace ENX.Ord

theorem compare_fast {a b : ENX.Ord} {u t : Nat} (oa : OK a) (ob : OK b)
    (l : a < b) (p : 0 < u) (h : u ≤ t) (n : norm a < t) (q : 2 ≤ t) :
    fast a u ≤ fast b t := by
  obtain ⟨j,g,e⟩ := visit_value (pow_ok ob) (pow_ok oa)
    (lex.mpr (.inl l)) (t:=t) (by simp only [pow,norm]; omega)
  apply Nat.le_trans (fast_mono oa p (Nat.le_trans h g))
  rw [fast_eq oa (by omega),fast_eq ob (by omega),e]
  exact Nat.le_refl _

theorem finite_large (k : Nat) : OK (nat k) ∧ k+3 ≤ fast (nat k) 2 := by
  induction k with
  | zero => exact ⟨True.intro,by change 0+3 ≤ fast z 2; rw [fast_zero]; decide⟩
  | succ k ih =>
    have e : nat (k+1) = succ (nat k) := by cases k <;> rfl
    rw [e,fast_succ ih.1,iter,iter,iter]
    refine ⟨(succ_spec ih.1 1).1,?_⟩
    have l := ih.2
    have h := H_strict (pow_ok ih.1) (t:=2) (j:=fast (nat k) 2) (by decide) (by omega)
    rw [← fast_eq ih.1 (show 0<2 by decide),← fast_eq ih.1 (by omega)] at h
    omega

theorem succ_tower_norm (m : Nat) : norm (succ (tower (m+1))) = 1 := by
  rw [tower,pow,succ,ite_eq_right (tower_nonzero _),norm,tower_norm]
  rfl

end ENX.Ord

namespace ENX
open Pilot.Digit ENX.Ord

theorem lower_wall (m : Nat) :
    fast (tower (m+1)) (exponent ((m+2:Nat):Rat)-1) < exponent ((m+3:Nat):Rat) := by
  have h := (height_margin m).1
  rw [show ((m+3:Nat):Rat)=((m+2:Nat):Rat)+1 by grind,wall_exact]
  exact Nat.lt_succ_of_le (Stretch.additive m _ _ (by omega) (by omega))

/-- A single successor separates the two ranges. -/
theorem narrow_band (n : Nat) (hn : 4 ≤ n) :
    let A := tower (n-2)
    let k := exponent ((n-1:Nat):Rat)
    fast A (k-1) < exponent (n:Rat) ∧
    (exponent (n:Rat):Rat) < 1/spacing (integerPoint n) ∧
    1/spacing (integerPoint n) < (fast (succ A) 2 : Rat) := by
  have l := lower_wall (n-3)
  have u := successor_two (n-4)
  rw [show n-3+1=n-2 by omega,show n-3+2=n-1 by omega,show n-3+3=n by omega] at l
  rw [show n-4+4=n by omega,show n-4+2=n-2 by omega] at u
  rw [Stretch.reciprocal]
  exact ⟨l,Rat.natCast_lt_natCast.mpr (Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self),
    Rat.natCast_lt_natCast.mpr u⟩

/-- Above the threshold there is no norm or upper input restriction. -/
theorem index_above (n t : Nat) (hn : 4 ≤ n) (pt : 2 ≤ t)
    (a : ENX.Ord) (o : OK a) (l : tower (n-2) < a) :
    1/spacing (integerPoint n) < (fast a t : Rat) := by
  suffices (fast (succ (tower (n-2))) 2 : Rat) ≤ (fast a t : Rat) by
    have g := (narrow_band n hn).2.2
    grind only
  apply Rat.natCast_le_natCast.mpr
  have ok := tower_ok (n-2)
  have so := (succ_spec ok 2).1
  rcases tri (succ (tower (n-2))) a with q|e|q
  · apply compare_fast so o q (by decide) pt _ pt
    rw [show n-2=n-3+1 by omega,succ_tower_norm]; omega
  · rw [←e]; exact fast_mono so (by decide) pt
  · rcases lt_succ ok o q with u|e
    · exact False.elim (asym l u)
    · rw [e] at l; exact False.elim (irrefl _ l)

/-- Below the threshold neither large coefficients nor large numerical
arguments are allowed. The two budgets are independent. -/
theorem index_below (n t : Nat) (hn : 4 ≤ n) (pt : 0 < t)
    (a : ENX.Ord) (o : OK a) (l : ¬ tower (n-2) < a)
    (small : norm a < exponent ((n-1:Nat):Rat)-1)
    (room : t ≤ exponent ((n-1:Nat):Rat)-1) :
    fast a t < exponent (n:Rat) := by
  apply Nat.lt_of_le_of_lt _ (narrow_band n hn).1
  rcases tri a (tower (n-2)) with q|e|q
  · have := Stretch.room_nat (n-1)
    exact compare_fast o (tower_ok _) q pt room small (by omega)
  · rw [←e]; exact fast_mono o pt room
  · contradiction

theorem index_cut (n t : Nat) (hn : 4 ≤ n) (pt : 2 ≤ t)
    (a : ENX.Ord) (o : OK a)
    (small : norm a < exponent ((n-1:Nat):Rat)-1)
    (room : t ≤ exponent ((n-1:Nat):Rat)-1) :
    (fast a t < exponent (n:Rat) ↔ ¬ tower (n-2) < a) ∧
    (1/spacing (integerPoint n) < (fast a t : Rat) ↔ tower (n-2) < a) := by
  have b := (narrow_band n hn).2.1
  by_cases l : tower (n-2) < a
  · have g := index_above n t hn pt a o l
    have h := Rat.natCast_lt_natCast.mp (show (exponent (n:Rat):Rat) < (fast a t : Rat) by grind only)
    exact ⟨iff_of_false (by omega) (fun f => f l),iff_of_true g l⟩
  · have g := index_below n t hn (by omega) a o l small room
    have h := Rat.natCast_lt_natCast.mpr g
    exact ⟨iff_of_true g l,iff_of_false (by grind only) l⟩

/-- Even finite indices violate any unrestricted lower-side converse. -/
theorem finite_counter (n : Nat) (hn : 4 ≤ n) :
    ∃ a : ENX.Ord, OK a ∧ a < tower (n-2) ∧
      1/spacing (integerPoint n) < (fast a 2 : Rat) := by
  rw [Stretch.reciprocal]
  let k := 2^(exponent (n:Rat)+1)
  have v := finite_large k
  refine ⟨nat k,v.1,?_,Rat.natCast_lt_natCast.mpr (Nat.lt_of_lt_of_le (by omega) v.2)⟩
  rw [show n-2=n-3+1 by omega,tower]
  have p : z < tower (n-3) := by cases n-3 <;> exact zero_lt
  cases k with
  | zero => exact zero_lt
  | succ => exact lex.mpr (.inl p)
end ENX
