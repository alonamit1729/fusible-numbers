import Results.Bits

/-! Low-bit-first ripple addition and shift-and-add multiplication.
A cell adds two bits and an incoming carry. Each row of the multiplier
reserves one full adder per position, including when its bit is zero. -/
namespace ENX.Binary
variable {x y w n c : Nat}

def plus : Nat → Nat → Nat → Nat → Nat × Nat
  | 0,_,_,c => (c,0)
  | w+1,x,y,c =>
    let t := x%2 + y%2 + c
    let r := plus w (x/2) (y/2) (t/2)
    (2*r.1+t%2,r.2+1)

theorem plus_ok (hx : x < 2^w) (hy : y < 2^w) (hc : c ≤ 1) :
    plus w x y c = (x+y+c,w) := by
  induction w generalizing x y c with
  | zero =>
    have : x = 0 := by simp at hx; omega
    have : y = 0 := by simp at hy; omega
    simp [plus]; omega
  | succ w ih =>
    rw [Nat.pow_succ] at hx hy
    rw [plus,ih (x:=x/2) (y:=y/2) (c:=(x%2+y%2+c)/2) (by omega) (by omega) (by omega)]
    have := Nat.div_add_mod x 2
    have := Nat.div_add_mod y 2
    have := Nat.div_add_mod (x%2+y%2+c) 2
    simp only [Prod.mk.injEq]; exact ⟨by omega,trivial⟩

def times (w : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0,_,_ => (0,0)
  | n+1,x,y =>
    let r := times w n (x/2) y
    let s := plus (n+1+w) (2*r.1) (if x%2=1 then y else 0) 0
    (s.1,r.2+s.2)

def area (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => area w n + (n+1+w)

theorem area_le (w n : Nat) : area w n ≤ n*(n+w) := by
  induction n with
  | zero => simp [area]
  | succ n ih =>
    rw [area,Nat.succ_mul]
    have := Nat.mul_le_mul_left n (show n+w ≤ n+1+w by omega)
    omega

theorem times_ok (hx : x < 2^n) (hy : y < 2^w) :
    times w n x y = (x*y,area w n) ∧ x*y < 2^(n+w) := by
  have bound : x*y < 2^(n+w) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hy))
      (Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _))
  refine ⟨?_,bound⟩
  induction n generalizing x with
  | zero =>
    have : x=0 := by simp at hx; omega
    simp [times,area,this]
  | succ n ih =>
    rw [Nat.pow_succ] at hx
    have t : x/2*y < 2^(n+w) := by
      rw [Nat.pow_add]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hy))
        (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _))
    have e := ih (x:=x/2) (by omega) t
    have l : 2*(x/2*y) < 2^(n+1+w) := by
      rw [← Nat.mul_assoc]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 2*(x/2) ≤ x by omega)) bound
    have h : (if x%2=1 then y else 0) < 2^(n+1+w) := by
      have := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (show w ≤ n+1+w by omega))
      split <;> omega
    simp only [times,e,plus_ok l h (Nat.zero_le 1),area,Prod.mk.injEq,Nat.add_zero]
    constructor
    · rw [← Nat.mul_assoc]
      split
      · rw [← Nat.succ_mul,show (2*(x/2)).succ=x by omega]
      · rw [Nat.add_zero,show 2*(x/2)=x by omega]
    trivial

end ENX.Binary
