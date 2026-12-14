import Results.NearCost

/-! Exact round accounting for the two Stein loops. -/
namespace ENX.Binary.Stein

def rounds (w : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | f+1,x,y =>
    if x=0 then 0 else if y=0 then 0 else
      let r := step w x y
      rounds w f r.a r.b + 1

theorem round_count (w f x y : Nat) :
    rounds w f x y ≤ f ∧ (loop w f x y).2 = rounds w f x y * (2*w) := by
  induction f generalizing x y with
  | zero => simp [rounds,loop]
  | succ f ih =>
    simp only [rounds,loop]
    split
    · simp
    split
    · simp
    obtain ⟨l,e⟩ := ih (step w x y).a (step w x y).b
    exact ⟨Nat.succ_le_succ l, by rw [e,Nat.succ_mul (rounds ..)]⟩

theorem exact_cost {w x y : Nat} (hx : x < 2^w) (hy : y < 2^w) (p : 0 < y) :
    (reduce w x y).cells = rounds w (2*w) y x * (2*w) + 2*(w*(w+1)) := by
  have u : y*x < 2^(2*w) := by
    rw [Nat.two_mul,Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hy))
      (Nat.mul_lt_mul_of_pos_left hx (Nat.two_pow_pos _))
  have e := (loop_ok hy hx u).1
  have sz := Nat.lt_of_le_of_lt (Nat.gcd_le_left x p) hy
  have l := Nat.gcd_pos_of_pos_left x p
  simp only [reduce,e,(round_count w (2*w) y x).2,
    (divide_ok hx sz l).2.2,(divide_ok hy sz l).2.2]
  omega
end ENX.Binary.Stein

namespace ENX.Scan.Flat.Quick
open ENX.Binary.Stein

def scanRounds (t : Rat) (w : Nat) : Option (Bool × Nat) → Nat
  | none => 0
  | some (s,k) =>
    let a := Jump.walk s w t.num.toNat t.den k
    let v := w+k+1
    rounds v (2*v) (2^k) a.num

theorem round_reserve (m : Mode) (x : Int) {y : Nat} (hy : 0 < y) :
    let w := lengthIn x y
    let t := (readPair x y hy).1
    let r := run m x y hy
    let k := places r.ticket.path
    let count := rounds w (2*w) y x.natAbs + scanRounds t w r.ticket.path
    count ≤ 4*w+2*k+2 ∧
    24*count + Star.extra w + 16*(k+1) ≤ wide w k ∧ wide w k ≤ r.events := by
  intro w t r k count
  have h := (round_count w (2*w) y x.natAbs).1
  have e : count ≤ 4*w+2*k+2 := by
    unfold count k
    cases r.ticket.path with
    | none => simp [scanRounds,places]; omega
    | some v =>
      obtain ⟨s,j⟩ := v
      simp only [scanRounds,places]
      have := (round_count (w+j+1) (2*(w+j+1)) (2^j)
        (Jump.walk s w t.num.toNat t.den j).num).1
      omega
  exact ⟨e, by unfold wide Star.extra; omega,Nat.le_add_right ..⟩
end ENX.Scan.Flat.Quick
