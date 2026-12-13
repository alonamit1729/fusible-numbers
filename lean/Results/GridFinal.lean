import Results.Witness
import Results.ProductCells

namespace ENX.Sharing.Grid
open ENX.Scan ENX.Binary
variable {P : Code} {m i j z q b d : Nat} {V : List Nat}

/-- Word bounds hold for every successful prefix, even when the next
address fails. The sum at the gate has two more bits available. -/
theorem field (l : P.length ≤ m) (e : run m P = some V) (h : z ∈ V) :
    z < 2^(2*m) := by
  have u := (safe l e).2 z h
  rw [show 2*m=m+m by omega,Nat.pow_add]
  exact Nat.lt_of_le_of_lt u.2
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt l Nat.lt_two_pow_self) (Nat.two_pow_pos _))

theorem sum_width (l : P.length ≤ m) (e : run m P = some V) (x : i ∈ V) (y : j ∈ V) :
    i+j+2^m < 2^(2*m+2) := by
  have := field l e x
  have := field l e y
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ 2*m by omega)
  rw [Nat.pow_add,show 2^2=4 by rfl]
  omega

def finalWidth (m b : Nat) := 2*m+bits b+2

def product (n m b q z d : Nat) : Nat × Nat :=
  let W := finalWidth m b
  let p := plus W (2*z) (d*2^m) 0
  let t := times W n q p.1
  (t.1,p.2+t.2)

theorem product_ok {n : Nat} (hq : q < 2^n) (hz : z < 2^(2*m)) (hd : d ≤ b) :
    let W := finalWidth m b
    let r := product n m b q z d
    r.1 = q*(2*z+d*2^m) ∧ r.1 < 2^(n+W) ∧ r.2 = W+area W n := by
  have a : d < 2^bits b := Nat.lt_of_le_of_lt hd Nat.lt_log2_self
  let k := 2*m+bits b
  have v : z < 2^k := Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) (by unfold k; omega))
  have u : d*2^m < 2^k := by
    rw [show k=bits b+2*m by unfold k; omega,Nat.pow_add]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right a (Nat.two_pow_pos _))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have sz : 2*z+d*2^m < 2^finalWidth m b := by
    change 2*z+d*2^m < 2^(k+2)
    rw [Nat.pow_add,show 2^2=4 by rfl]; omega
  have p := plus_ok (show 2*z < 2^finalWidth m b by omega)
    (show d*2^m < 2^finalWidth m b by omega) (Nat.zero_le 1)
  obtain ⟨t,r⟩ := times_ok hq sz
  simp only [product,p,Nat.add_zero,t]
  exact ⟨trivial,r,trivial⟩

def finish (a : Int) (q m b d : Nat) (r : Option (List Nat)) : Bool :=
  match r with
  | some (z::_) =>
    let t := product (Flat.lengthIn a q) m b q z d
    decide (2*a*((2^m:Nat):Int) = (t.1:Int))
  | _ => false

theorem finish_ok (a : Int) (q : Nat) (hd : d ≤ b) (P : Code) :
    finish a q P.length b d (run P.length P) =
      match run P.length P with
      | some (z::_) =>
        let S := ((2^P.length:Nat):Int)
        decide (2*a*S = (q:Int)*(2*(z:Int)+(d:Int)*S))
      | _ => false := by
  cases e : run P.length P with
  | none => rfl
  | some V =>
    cases V with
    | nil => rfl
    | cons z W =>
      have f := field (Nat.le_refl _) e (List.Mem.head _)
      have p := (product_ok (Flat.lengths a q).2 f hd).1
      simp [finish,p]

end ENX.Sharing.Grid
