import Std
/-! Binary arithmetic for the scanner. A word is represented by its
natural value. mod 2, div 2 and 2*x+b on a bit b are head, tail and
cons on a low-bit-first list. Counters record full subtractor cells.
The integer operations on the two low bits and borrow are bounded
independently of the length of the word. -/
namespace ENX.Binary

structure Difference where
  num : Nat
  borrow : Nat
  cells : Nat

def sub : Nat → Nat → Nat → Nat → Difference
  | 0,_,_,b => ⟨0,b,0⟩
  | w+1,x,y,b =>
    let lo := x%2
    let r := y%2+b
    let t := if lo < r then 1 else 0
    let d := sub w (x/2) (y/2) t
    ⟨2*d.num+(lo+2*t-r),d.borrow,d.cells+1⟩

variable {w x y b n : Nat}

theorem sub_spec (hx : x < 2^w) (hy : y < 2^w) (hb : b ≤ 1) :
    let d := sub w x y b
    d.num < 2^w ∧ d.borrow ≤ 1 ∧ d.cells = w ∧
      x + d.borrow*2^w = y+b+d.num := by
  induction w generalizing x y b with
  | zero => simp only [Nat.pow_zero] at *; simp [sub]; omega
  | succ w ih =>
    rw [Nat.pow_succ] at hx hy
    let t := if x%2 < y%2+b then 1 else 0
    let d := sub w (x/2) (y/2) t
    have ht : t ≤ 1 := by unfold t; split <;> omega
    obtain ⟨size,bit,ct,eq⟩ := ih (x:=x/2) (y:=y/2) (by omega) (by omega) ht
    change x/2 + d.borrow*2^w = _ + d.num at eq
    change d.num < _ at size
    have e : x%2 < y%2+b ∧ t=1 ∨ y%2+b ≤ x%2 ∧ t=0 := by
      unfold t; split <;> omega
    change 2*d.num+(x%2+2*t-(y%2+b)) < 2^(w+1) ∧ d.borrow ≤ 1 ∧
      d.cells+1 = w+1 ∧ x+d.borrow*2^(w+1) = y+b+(2*d.num+(x%2+2*t-(y%2+b)))
    rw [Nat.pow_succ,← Nat.mul_assoc d.borrow]
    exact ⟨by omega,bit,congrArg Nat.succ ct,by omega⟩

theorem compare_sub (hx : x < 2^w) (hy : y < 2^w) :
    let d := sub w x y 0
    d.cells = w ∧ (d.borrow = 0 ↔ y ≤ x) ∧ (y ≤ x → d.num = x-y) := by
  obtain ⟨sz,bb,ct,eq⟩ := sub_spec hx hy (Nat.zero_le 1)
  refine ⟨ct,?_⟩
  rcases (show (sub w x y 0).borrow = 0 ∨ (sub w x y 0).borrow = 1 by omega) with e|e
  · rw [e,Nat.zero_mul] at eq; omega
  · rw [e,Nat.one_mul] at eq; omega

structure QR where
  quot : Nat
  rem : Nat
  cells : Nat

/-- Binary long division. A w-bit divisor needs w+1 bits for the
shifted remainder. At most one subtraction per dividend bit. -/
def divide (w y : Nat) : Nat → Nat → QR
  | 0,_ => ⟨0,0,0⟩
  | n+1,x =>
    let a := divide w y n (x/2)
    let u := 2*a.rem + x%2
    let d := sub (w+1) u y 0
    if d.borrow = 0 then ⟨2*a.quot+1,d.num,a.cells+d.cells⟩
    else ⟨2*a.quot,u,a.cells+d.cells⟩

theorem div_spec (hx : x < 2^n) (hy : y < 2^w) (pos : 0 < y) :
    let a := divide w y n x
    a.rem + y*a.quot = x ∧ a.rem < y ∧ a.cells = n*(w+1) := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by rw [Nat.pow_zero] at hx; omega
    simp [divide,this,pos]
  | succ n ih =>
    rw [Nat.pow_succ] at hx
    let a := divide w y n (x/2)
    obtain ⟨e,r,c⟩ := ih (x:=x/2) (by omega)
    change a.rem + y*a.quot = x/2 at e
    change a.rem < y at r
    let u := 2*a.rem+x%2
    have le : u < 2^(w+1) := by unfold u; rw [Nat.pow_succ]; omega
    obtain ⟨ct,ok,subeq⟩ := compare_sub le (y:=y) (by rw [Nat.pow_succ]; omega)
    rw [divide,Nat.succ_mul n]
    dsimp only
    split
    next h =>
      dsimp only
      have l := ok.mp h
      have eq := subeq l
      rw [Nat.mul_add,Nat.mul_left_comm y 2,Nat.mul_one]
      unfold u a at *
      exact ⟨by omega,by omega,by omega⟩
    next h =>
      dsimp only
      have l := mt ok.mpr h
      rw [Nat.mul_left_comm y 2]
      unfold u a at *
      exact ⟨by omega,by omega,by omega⟩

theorem divide_ok (hx : x < 2^w) (hy : y < 2^w) (pos : 0 < y) :
    let a := divide w y w x
    a.quot = x/y ∧ a.rem = x%y ∧ a.cells = w*(w+1) := by
  obtain ⟨eq,lt,ct⟩ := div_spec hx hy pos
  obtain ⟨q,r⟩ := (Nat.div_mod_unique pos).mpr ⟨eq,lt⟩
  exact ⟨q.symm,r.symm,ct⟩


def euclid (w : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0,_,y => (y,0)
  | f+1,x,y => if x=0 then (y,0) else
    let d := divide w x w y
    let e := euclid w f d.rem x
    (e.1,e.2+d.cells)

theorem euclid_le (hx : x < 2^w) (hy : y < 2^w) (f : Nat) :
    (euclid w f x y).2 ≤ f*(w*(w+1)) := by
  induction f generalizing x y with
  | zero => simp [euclid]
  | succ f ih =>
    rw [euclid,Nat.succ_mul f]
    split
    · exact Nat.zero_le _
    next h =>
      have pos := Nat.pos_of_ne_zero h
      obtain ⟨_,r,c⟩ := divide_ok hy hx pos
      dsimp only
      rw [r,c]
      exact Nat.add_le_add (ih (Nat.lt_trans (Nat.mod_lt y pos) hx) hx) (Nat.le_refl _)

theorem half_two (s : x < 2^(n+1)) (h : 0 < y) (lxy : y ≤ x) : x%y < 2^n := by
  rw [Nat.pow_succ] at s
  by_cases l : y ≤ 2^n
  · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ h) l
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega


theorem euclid_ok (hx : x < 2^w) (hy : y < 2^w) (s : x < 2^n) :
    (euclid w (2*n) x y).1 = x.gcd y := by
  induction n generalizing x y with
  | zero =>
    have z : x=0 := by rw [Nat.pow_zero] at s; omega
    simp [euclid,z]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,euclid]
    by_cases p : x=0
    · simp [p]
    have pos := Nat.pos_of_ne_zero p
    have e := (divide_ok hy hx pos).2.1
    simp only [ite_eq_right p,e]
    rw [Nat.gcd_rec x y,euclid]
    by_cases q : y%x=0
    · simp [q]
    have pos' := Nat.pos_of_ne_zero q
    have l := Nat.mod_lt y pos
    have l' := Nat.lt_trans l hx
    have e' := (divide_ok hx l' pos').2.1
    simp only [ite_eq_right q,e']
    rw [Nat.gcd_rec (y%x) x]
    exact ih (Nat.lt_trans (Nat.mod_lt x pos') l') l' (half_two s pos' (Nat.le_of_lt l))

structure Fraction where
  top : Nat
  bottom : Nat
  cells : Nat

def reduce (w x y : Nat) : Fraction :=
  let g := euclid w (2*w) y x
  let a := divide w g.1 w x
  let b := divide w g.1 w y
  ⟨a.quot,b.quot,g.2+a.cells+b.cells⟩

def redBound (w : Nat) := (2*w+2)*(w*(w+1))

theorem reduce_ok (hx : x < 2^w) (hy : y < 2^w) (pos : 0 < y) :
    let a := reduce w x y
    (a.top : Int) = (mkRat x y).num ∧ a.bottom = (mkRat x y).den ∧
    a.top ≤ x ∧ a.bottom ≤ y ∧ a.cells ≤ redBound w := by
  have sz := Nat.lt_of_le_of_lt (Nat.gcd_le_left x pos) hy
  have l := Nat.gcd_pos_of_pos_left x pos
  obtain ⟨eq,_,c⟩ := divide_ok hx sz l
  obtain ⟨eq',_,c'⟩ := divide_ok hy sz l
  have cnt := euclid_le hy hx (2*w)
  simp only [reduce,euclid_ok hy hx hy,eq,eq',c,c',Rat.num_mkRat,Rat.den_mkRat,
    ite_eq_right (Nat.ne_of_gt pos),Int.natAbs_natCast,Int.natCast_ediv]
  refine ⟨trivial,trivial,Nat.div_le_self ..,Nat.div_le_self ..,?_⟩
  rw [redBound,Nat.add_mul (2*w)]
  omega

end ENX.Binary
