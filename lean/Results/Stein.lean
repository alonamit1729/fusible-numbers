import Results.Bits

/-! A width-bounded binary gcd. A round reserves two ripple subtractors,
even when no subtraction is needed. The product argument is proof-only. -/
namespace ENX.Binary.Stein
variable {x y w f : Nat}

structure Round where
  a : Nat
  b : Nat
  scale : Nat

def step (w x y : Nat) : Round :=
  if x%2 = 0 then
    if y%2 = 0 then ⟨x/2,y/2,2⟩ else ⟨x/2,y,1⟩
  else if y%2 = 0 then ⟨y/2,x,1⟩
  else
    let d := sub w x y 0
    if d.borrow = 0 then ⟨d.num/2,y,1⟩ else ⟨(sub w y x 0).num/2,x,1⟩

theorem cancel (u : x%2 = 0) (v : y%2 ≠ 0) : (x/2).gcd y = x.gcd y := by
  have p : Nat.Coprime 2 y := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,show y%2=1 by omega]
    decide
  exact (p.gcd_mul_left_cancel (x/2)).symm.trans
    (congrArg (fun n => Nat.gcd n y) (show 2*(x/2)=x by omega))

theorem step_ok (hx : x < 2^w) (hy : y < 2^w) :
    let r := step w x y
    r.a < 2^w ∧ r.b < 2^w ∧ 2*(r.a*r.b) ≤ x*y ∧ r.scale*r.a.gcd r.b = x.gcd y := by
  have h {a b c d : Nat} (u : 2*a ≤ c) (v : b ≤ d) : 2*(a*b) ≤ c*d :=
    by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul u v
  simp only [step]
  split
  next ex =>
    split
    next ey =>
      dsimp only
      refine ⟨by omega,by omega,h (by omega) (by omega),?_⟩
      rw [← Nat.gcd_mul_left,show 2*(x/2)=x by omega,show 2*(y/2)=y by omega]
    next ey => dsimp only; exact ⟨by omega,hy,h (by omega) (by omega),by rw [Nat.one_mul,cancel ex ey]⟩
  next ex =>
    split
    next ey =>
      rw [Nat.mul_comm x y,Nat.gcd_comm x y]
      dsimp only
      exact ⟨by omega,hx,h (by omega) (by omega),by rw [Nat.one_mul,cancel ey ex]⟩
    next ey =>
      obtain ⟨_,b,c⟩ := compare_sub hx hy
      split
      next l =>
        dsimp only
        have z := b.mp l
        rw [c z,Nat.one_mul,cancel (by omega) ey,Nat.gcd_sub_self_left z]
        exact ⟨by omega,hy,h (by omega) (by omega),rfl⟩
      next l =>
        dsimp only
        have z := Nat.le_of_not_ge (mt b.mpr l)
        rw [(compare_sub hy hx).2.2 z,Nat.one_mul,cancel (by omega) ex,
            Nat.gcd_sub_self_left z,Nat.gcd_comm y x,Nat.mul_comm x y]
        exact ⟨by omega,hx,h (by omega) (by omega),rfl⟩

def loop (w : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0,x,y => (x+y,0)
  | f+1,x,y =>
    if x = 0 then (y,0) else if y = 0 then (x,0) else
      let r := step w x y
      let z := loop w f r.a r.b
      (r.scale*z.1,z.2+2*w)

theorem loop_ok (hx : x < 2^w) (hy : y < 2^w) (u : x*y < 2^f) :
    (loop w f x y).1 = x.gcd y ∧ (loop w f x y).2 ≤ f*(2*w) := by
  induction f generalizing x y with
  | zero =>
    have : x*y = 0 := by rw [Nat.pow_zero] at u; omega
    rcases Nat.mul_eq_zero.mp this with h|h <;> simp [loop,h]
  | succ f ih =>
    obtain ⟨a,b,c,d⟩ := step_ok hx hy
    rw [Nat.pow_succ] at u
    obtain ⟨e,l⟩ := ih a b (by omega)
    simp only [loop,Nat.succ_mul f]
    split
    next z => simp [z]
    split
    next z => simp [z]
    exact ⟨(congrArg ((step w x y).scale * ·) e).trans d, Nat.add_le_add_right l _⟩

def reduce (w x y : Nat) : Fraction :=
  let g := loop w (2*w) y x
  let a := divide w g.1 w x
  let b := divide w g.1 w y
  ⟨a.quot,b.quot,g.2+a.cells+b.cells⟩

def cost (w : Nat) := 2*w*(2*w)+2*(w*(w+1))

theorem reduce_ok (hx : x < 2^w) (hy : y < 2^w) (pos : 0 < y) :
    let a := reduce w x y
    let b := ENX.Binary.reduce w x y
    a.top = b.top ∧ a.bottom = b.bottom ∧ a.cells ≤ cost w := by
  have u : y*x < 2^(2*w) := by
    rw [Nat.two_mul,Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hy))
      (Nat.mul_lt_mul_of_pos_left hx (Nat.two_pow_pos _))
  obtain ⟨e,c⟩ := loop_ok hy hx u
  have sz := Nat.lt_of_le_of_lt (Nat.gcd_le_left x pos) hy
  have l := Nat.gcd_pos_of_pos_left x pos
  simp only [reduce,ENX.Binary.reduce,e,euclid_ok hy hx hy,
    (divide_ok hx sz l).2.2,(divide_ok hy sz l).2.2,cost]
  exact ⟨trivial,trivial,by omega⟩
end ENX.Binary.Stein
