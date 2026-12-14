import Results.Exponent

namespace ENX.Scan.Flat.Quick
open Packed (fib fib_step fib_bounds small_output)
open Pilot.Digit

theorem odd_den (j : Nat) : fib (3*j)%2 = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.mul_succ,fib_step (3*j+1),fib_step (3*j)]
    omega

theorem nonpower (j : Nat) :
    let x := fib (2*(3*j)+2)
    let y := fib (2*(3*j)+3)
    let t := mkRat x y
    t.den ≠ 2^t.den.log2 := by
  intro x y t
  have yy : 1 < y := Nat.lt_of_le_of_lt (fib_bounds (2*(3*j)+2)).1
    (fib_bounds (2*(3*j)+2)).2.1
  have odd : y%2 = 1 := by
    unfold y; rw [show 2*(3*j)+3 = 3*(2*j+1) by omega,odd_den]
  have e : t.den = y := by
    have g : x.gcd y = 1 := Packed.reduced _
    simp only [t,Rat.den_mkRat,ite_eq_right (by omega : y ≠ 0),Int.natAbs_natCast,
      Nat.gcd_comm y x,g,Nat.div_one]
  rw [e]
  generalize y.log2 = k
  cases k with
  | zero => rw [Nat.pow_zero]; omega
  | succ k => rw [Nat.pow_succ]; omega

def shortPath : Mode → Option (Bool × Nat)
  | .membership => none
  | _ => some (true,2)

theorem short (m : Mode) {x : Int} {y : Nat} (hy : 0 < y)
    (l : 1/2 < mkRat x y) (u : mkRat x y < 3/4)
    (d : (mkRat x y).den ≠ 2^(mkRat x y).den.log2) :
    (run m x y hy).ticket.path = shortPath m := by
  have q := (Packed.answers l u).2.2
  have p : 0 ≤ (mkRat x y).num :=
    Rat.num_nonneg.mpr (Rat.le_trans (by decide +kernel) (Rat.le_of_lt l))
  rw [← (read_ok x hy).1] at p d q
  have h := (read_ok x hy).2.1
  have c : Star.canSkip m (readPair x y hy).1 (lengthIn x y) ≠ true :=
    fun z => d ((Star.skip_iff h).mp z).2.2.1
  simp only [run,(cert m h).path,Star.ticket,ite_eq_right c,ask,dite_eq_left_of_eq_true
    (eq_true p)]
  cases m <;> simp only [ite_eq_right d,askStrict_eq,q,finishRow,zeroTicket,show ((3/4:Rat).den.log2)=2 by decide +kernel] <;> rfl

theorem separation (j : Nat) (m : Mode) :
    let x := fib (2*(3*j)+2)
    let y := fib (2*(3*j)+3)
    let p := (fib_bounds (2*(3*j)+3)).1
    let t := mkRat x y
    let w := lengthIn x y
    let z := run m x y p
    x.gcd y = 1 ∧ ¬ ENX.F t ∧ ceiling t = 3/4 ∧ next t = 3/4 ∧
      w ≤ 12*j+7 ∧ 32*(3*j)^3 ≤ (Packed.runPacked m x y p).price ∧
      128*(w+1)^2 ≤ z.price ∧ z.price ≤ 12288*(w+4)^2 + lists 2 := by
  intro x y p t w z
  obtain ⟨g,l,u,b,c,e,r,s⟩ := small_output (3*j)
  refine ⟨g,b,c,e,by unfold w x y; omega,s m,floor_price m x p,?_⟩
  have a := (detailed m x p).2.2.2
  rw [short m p l u (nonpower j)] at a
  refine Nat.le_trans a ?_
  have h : places (shortPath m) ≤ 2 := by
    cases m <;> simp [shortPath,places]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change w + places (shortPath m) + 2 ≤ w+4; omega) _))
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _))
      (factor_mono h))
end ENX.Scan.Flat.Quick
