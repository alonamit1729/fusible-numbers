import Results.Prefix
namespace ENX.Stretch
open Pilot.Digit ENX.Ord

variable {x X : Rat} {k s r i j q : Nat} {a b u : ENX.Ord} {P : ENX.Ord → ENX.Ord}

def Base (X : Rat) (k : Nat) (a : ENX.Ord) :=
  ∃ q, q ≤ k ∧ Rich (X-bit k) q a

def Build (x : Rat) (k : Nat) (a : ENX.Ord) :=
  ∀ {r s X} {P : ENX.Ord → ENX.Ord}, k ≤ r → Copy x r s X → Context P a →
    Base X (r+s) (P z) → Funded X (r+s) (P (pow a))

theorem Copy.site (c : Copy x r s X) : Site X (r+s) :=
  ⟨c.top,c.mesh,c.room⟩

theorem Base.move (h : Base X i a) : Base (X-bit (i+1)) (i+1) a := by
  obtain ⟨v,l,e⟩ := h
  refine ⟨v,by omega,?_⟩
  rwa [show X-bit (i+1)-bit (i+1)=X-bit i by have := bit_twice i; grind only]

theorem Copy.bridge (c : Copy x r s X) (mx : Model x) (m : OnMesh x r)
    (base : Base X (r+s) a) (n : Nat) : Base X (r+s+n) a := by
  induction n with
  | zero => exact base
  | succ n ih =>
    let t := r+s+n
    have d : Model (X-bit (t+1)) := by
      rw [show t+1=r+(n+1)+s by unfold t; omega]
      exact c.point mx m (Nat.le_add_right ..)
    have e : r+s < t+1 := by unfold t; omega
    have g : Site (X-bit (t+1)) (t+1) :=
      ⟨d,(c.mesh.finer (Nat.le_of_lt e)).sub (OnMesh.bit_self _),fresh c.mesh e d⟩
    obtain ⟨v,l,h⟩ := ih.move
    exact ⟨_,Nat.le_refl _,.skip g (Nat.le_refl _) (Nat.le_succ _) (Nat.succ_pos _) l h⟩

theorem Copy.inside (c : Copy x r s X) (g : Site x k) (kj : k ≤ j)
    (rj : r < i) (ji : j ≤ i) :
    Copy (x-bit j) j (i-j+s) (X-bit (i+s)) :=
  c.child g.mem (g.mesh.finer kj) ji rj

/-- The n copies occupy successive shells. At step n+1 the old
upper endpoint is the new lower endpoint by the doubling identity. -/
theorem many (c : Copy x r s X) (g : Site x k) (kr : k ≤ r) (qk : q ≤ k)
    (lower : Build (x-bit k) q b) (o : OK b) (ba : b < a) (ctx : Context P a)
    (base : Base X (r+s) (P z)) (n : Nat) :
    Funded (X-bit (r+s+(n+1))) (r+s+(n+1)) (P (node b n z)) := by
  suffices aux : ∀ m, Base X (r+s+m) (P (keep b m z)) from by
    have old := (aux n).move
    have e := c.inside g (Nat.le_refl k) (i:=r+(n+1)) (by omega) (by omega)
    have v := lower qk e (ctx.prepend ba o n)
    rw [Function.comp_apply,put_zero,Function.comp_apply,put_top,
      show k+(r+(n+1)-k+s)=r+s+(n+1) by omega,
      show r+(n+1)+s=r+s+(n+1) by omega] at v
    exact v old
  intro m
  induction m with
  | zero => exact base
  | succ n ih =>
    have e := c.inside g (Nat.le_refl k) (i:=r+(n+1)) (by omega) (by omega)
    have v := lower qk e (ctx.prepend ba o n)
    rw [Function.comp_apply,put_zero,Function.comp_apply,put_top,
      show k+(r+(n+1)-k+s)=r+s+(n+1) by omega,
      show r+(n+1)+s=r+s+(n+1) by omega] at v
    exact ⟨_,Nat.le_refl _,(v ih.move).rich⟩


theorem Rich.build (h : Rich x k a) : Build x k a := by
  induction h with
  | zero g =>
    intro r s X P kr c ctx base
    have u := ctx.top True.intro
    obtain ⟨q,l,e⟩ := base
    apply Funded.step c.site u.valid (by rw [u.kind]; rfl) l
    rw [u.lower]
    exact e
  | @skip x k j q a g kj jk pj qj _ ih =>
    intro r s X P kr c ctx base
    apply Funded.skip c.site
    have e := c.inside g kj (i:=r+1) (by omega) (by omega)
    have v := ih qj e ctx
    rw [show j+(r+1-j+s)=r+s+1 by omega, show r+1+s=r+s+1 by omega] at v
    exact v base.move
  | @step x k a q g o isInc qk _ ih =>
    intro r s X P kr c ctx base
    have u := ctx.top o
    have nz : a ≠ z := by intro v; subst a; contradiction
    have l := down_sub 1 o nz
    apply Funded.lim id c.site u.valid u.ne
    · rw [u.kind,pow,inc]; simp [nz]
    · intro n _; exact ⟨Nat.le_refl _,Nat.le_add_left ..⟩
    intro n p
    cases n with
    | zero => omega
    | succ n =>
      rw [u.lower,id_eq,pow,down,keep,expand,ite_eq_right nz,isInc,inc_same isInc (n+1) 1]
      exact many c g kr qk ih l.1 l.2 ctx base n
  | @lim x k a f g o nz lim bounds children ih =>
    intro r s X P kr c ctx base
    have u := ctx.top o
    apply Funded.lim (fun n => f (r+n-k)) c.site u.valid u.ne
    · rw [u.kind,pow,inc]; simp [nz]
    · intro n p
      have := bounds (r+n-k) (by omega)
      omega
    intro n p
    have d : 0 < r+n-k := by omega
    have low : Build (x-bit (k+(r+n-k))) (k+(r+n-k)) (down (f (r+n-k)) a) := ih (r+n-k) d
    have l := down_sub (f (r+n-k)) o nz
    rw [show k+(r+n-k)=r+n by omega] at low
    have e := c.inside g (j:=r+n) (i:=r+n) (by omega) (by omega) (Nat.le_refl _)
    have v := low (Nat.le_refl _) e (ctx.restrict l.2)
    rw [show r+n+(r+n-(r+n)+s)=r+s+n by omega,show r+n+s=r+s+n by omega] at v
    rw [u.lower,pow,down,keep,expand,ite_eq_right nz,lim]
    have b := (c.bridge g.mem (g.mesh.finer kr) base (n-1)).move
    rw [show r+s+(n-1)+1=r+s+n by omega] at b
    exact v b

theorem Rich.wall (h : Rich x 0 a) : Funded (x+1) 0 (pow a) := by
  have m := h.site
  have d : Copy x 0 0 (x+1) := by
    refine ⟨model_add_one m.mem,m.mesh.add (OnMesh.one _),?_,?_⟩
    · have := wall_double m.mem; have := m.room; omega
    · intro y _ _ e; simpa only [bit,Rat.mul_one] using e
  apply h.build (Nat.le_refl 0) d (Context.id a)
  refine ⟨0,Nat.zero_le _,.zero ?_⟩
  rw [show x+1-bit (0+0)=x by rw [bit]; grind only]
  exact m


/-- With more initial precision the bottom boundary of the copy
can still carry the empty label. -/
theorem Rich.narrow (h : Rich x 0 a) (l : k ≤ exponent (x+1)) :
    Funded (x+1) k (pow a) := by
  cases k with
  | zero => exact h.wall
  | succ k =>
    have g := h.site
    have m := g.mesh.add (OnMesh.one _)
    have d : Copy x (k+1) 0 (x+1) := by
      refine ⟨model_add_one g.mem,m.finer (Nat.zero_le _),l,?_⟩
      intro y _ _ e; simpa only [bit,Rat.mul_one] using e
    have u := one_bit_below g.mem (g.mesh.finer (Nat.zero_le (k+1)))
    apply h.build (Nat.zero_le _) d (Context.id a)
    exact ⟨k+1,Nat.le_refl _,.zero ⟨u,(m.finer (Nat.zero_le _)).sub (OnMesh.bit_self _),
      fresh m (Nat.succ_pos _) u⟩⟩

theorem initial (n : Nat) : Rich (1-bit n) n (nat n) := by
  induction n with
  | zero =>
    rw [bit,Rat.sub_self]
    exact .zero ⟨zero_model,OnMesh.integer 0 0,Nat.zero_le _⟩
  | succ n ih =>
    have m := (first_unit (x:=1-bit (n+1)) (by have := bit_pos (n+1); grind only)).mpr
      ⟨n+1,rfl⟩
    have g : Site (1-bit (n+1)) (n+1) :=
      ⟨m,(OnMesh.one _).sub (OnMesh.bit_self _),fresh (OnMesh.one 0) (Nat.succ_pos _) m⟩
    apply Rich.step g (show OK (nat (n+1)) from ⟨True.intro,True.intro,True.intro⟩)
      rfl (Nat.le_succ n)
    rw [show 1-bit (n+1)-bit (n+1)=1-bit n by have := bit_twice n; grind only]
    have e : down 1 (nat (n+1)) = nat n := by
      cases n <;> simp [nat,down,keep,expand]
    rwa [e]

theorem first : Rich 1 0 (tower 1) := by
  have m : Model 1 := by simpa using integer_model 1
  apply Rich.lim id ⟨m,OnMesh.one 0,Nat.zero_le _⟩ (tower_ok 1) (by simp [tower,pow])
    rfl (by simp)
  intro n p
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.zero_add]
    exact initial (n+1)

theorem towers (n : Nat) : Rich ((n:Rat)+1) 0 (tower (n+1)) := by
  induction n with
  | zero => change Rich ((0:Rat)+1) 0 (tower 1); rw [Rat.zero_add]; exact first
  | succ n ih =>
    rw [Rat.natCast_add,Rat.natCast_ofNat]
    exact ih.wall.rich
end ENX.Stretch

