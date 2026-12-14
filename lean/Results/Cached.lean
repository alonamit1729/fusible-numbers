import Results.JumpScan
/-! Full queries using jump records and the precision pretest.
Neither the strict stopping index nor an observer scan is evaluated
by the implementation. -/
namespace ENX.Scan.Flat.Jump
open Pilot.Digit ENX.Binary
variable {t : Rat} {w j y : Nat}

theorem stop_iff (p : 0 ≤ t) (h : Input t w) (j : Nat) :
    done (data (walk true w t.num.toNat t.den j)).1 = true ↔ (strict t).den.log2 ≤ j := by
  rw [cursor_eq (s:=true) h p (Rat.not_lt.mpr (unit_floor p).1) (unit_floor p).2]
  exact halt p j

def untilStop (t : Rat) (w : Nat) (p : 0 ≤ t) (h : Input t w)
    (j : Nat) (a : Frame) (e : a = walk true w t.num.toNat t.den j)
    (b : j ≤ (strict t).den.log2) :
    {z : Nat × Frame // z.1 = (strict t).den.log2 ∧
      z.2 = walk true w t.num.toNat t.den z.1} :=
  if l : done (data a).1 then
    ⟨(j,a),by rw [e,stop_iff p h] at l; exact ⟨Nat.le_antisymm b l,e⟩⟩
  else untilStop t w p h (j+1) (tick true w t.den (j+1) a)
    (by subst a; rfl) (by rw [e,stop_iff p h] at l; omega)
termination_by (strict t).den.log2 - j
decreasing_by rw [e,stop_iff p h] at l; omega

abbrev Result := Ticket × Nat

def events (t : Rat) (w : Nat) : Option (Bool × Nat) → Nat
  | none => 0
  | some (s,k) => (walk s w t.num.toNat t.den k).ticks

def report (t : Rat) (w : Nat) (a : Ticket) : Result := (a,events t w a.path)

def strictRun (t : Rat) (w : Nat) (p : 0 ≤ t) (h : Input t w) : Result :=
  let r := (untilStop t w p h 0 (first w t.num.toNat t.den) rfl (Nat.zero_le _)).val
  (finishRow true w r.1 (data r.2),r.2.ticks)

theorem strict_eq (p : 0 ≤ t) (h : Input t w) :
    strictRun t w p h = report t w (askStrict t w p h) := by
  unfold strictRun
  dsimp only
  obtain ⟨a,b⟩ := (untilStop t w p h 0 (first w t.num.toNat t.den) rfl
    (Nat.zero_le _)).property
  rw [b,a,walk_eq,askStrict_eq,next_eq]
  rfl

def gridRun (t : Rat) (w : Nat) : Result :=
  let a := setup w t.num.toNat t.den
  let j := t.den.log2
  if t.den = 1 ∨ j ≤ a.quot then (⟨t.num.toNat,t.den,a.cells,none⟩,0)
  else
    let z := walk false w t.num.toNat t.den j
    let r := finishRow false w j (data z)
    ({r with cells := a.cells+r.cells},z.ticks)

theorem grid_eq (p : 0 ≤ t) (h : Input t w) :
    gridRun t w = report t w (askGrid t w p) := by
  simp only [gridRun,askGrid,h.start p,integer_test p]
  split
  · rfl
  · rw [walk_eq]; rfl

def solve (m : Mode) (t : Rat) (w : Nat) (h : Input t w) : Result :=
  if r : 0 ≤ t.num then
    let p := Rat.num_nonneg.mp r
    match m with
    | .strict => strictRun t w p h
    | .weak => if t.den = 2^t.den.log2 then gridRun t w else strictRun t w p h
    | .membership => if t.den = 2^t.den.log2 then gridRun t w else (zeroTicket,0)
  else (zeroTicket,0)

theorem solve_eq (m : Mode) (h : Input t w) :
    solve m t w h = report t w (ask m t w h) := by
  unfold solve ask
  split
  next r =>
    have p := Rat.num_nonneg.mp r
    cases m <;> simp only [strict_eq p h,grid_eq p h]
    · split <;> rfl
    · split <;> rfl
  · rfl

open Fast

def choose (m : Mode) (t : Rat) (w : Nat) (h : Input t w) : Result :=
  if canSkip m t w then (immediate t,0) else solve m t w h

theorem choice_eq (m : Mode) (h : Input t w) :
    choose m t w h = report t w (ticket m t w h) := by
  simp only [choose,ticket,solve_eq]
  split <;> rfl



def cached (m : Mode) (x : Int) (y : Nat) (hy : 0 < y) : Counted.Receipt :=
  let a := parse x y hy
  let w := lengthIn x y
  let b := choose m a.1 w (parse_ok x hy).2.1
  let r := {b.1 with cells := a.2+(startCost w+b.1.cells)}
  let e := extra w+b.2
  ⟨r,r.matches a.1,e,bill r.cells (width w (places r.path)) e⟩

def bound (N : Nat) := 8192*(N+1)^3*((N+1).log2+1)^2

theorem bound_mono (l : w ≤ N) : bound w ≤ bound N :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ l) _))
    (Nat.pow_le_pow_left (Nat.succ_le_succ (log_le l)) _)

theorem majorant (N : Nat) :
    bill (redBound N+(startCost N+(startCost N+arithmetic N N))) (width N N)
      (extra N+volume N) ≤ bound N := by
  unfold bill width redBound startCost extra volume tariff cap bound
  unfold arithmetic startCost redBound
  generalize (N+1).log2 = L
  grind

theorem event_bound {N : Nat} {a : Ticket} (h : Input t w) (r : Trace t w N a)
    (u : Small t a) : places a.path ≤ N ∧ events t w a.path ≤ volume N := by
  cases e : a.path with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some v =>
    obtain ⟨s,j⟩ := v
    obtain ⟨l,b,lo,hi⟩ := r.2 s j e
    have p : 0 ≤ t := by
      have z : (0:Rat) ≤ t.floor.toNat := Rat.natCast_nonneg
      cases s <;> simp [meets] at lo <;> grind only
    have m := Nat.lt_of_lt_of_le b l
    have d := Nat.lt_of_lt_of_le (u s j e) (log_le l)
    exact ⟨l,Nat.le_trans (walk_cost h p lo hi m d l)
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ l))⟩

theorem price (m : Mode) (x : Int) (hy : 0 < y) :
    let t := mkRat x y
    let w := lengthIn x y
    let r := cached m x y hy
    r.ticket.Is (desired m t) ∧
    (r.accepted = true ↔ desired m t = t) ∧
    r.price ≤ bound (size m t w) := by
  intro t w r
  unfold t
  rw [← (parse_ok x hy).1]
  obtain ⟨a,v,s⟩ := spec m (parse_ok x hy).2.1
  obtain ⟨l,c⟩ := event_bound (parse_ok x hy).2.1 v s
  have b := size_le m (parse x y hy).1 w
  simp only [r,cached,choice_eq,report]
  refine ⟨a,Ticket.correct a, Nat.le_trans ?_ (majorant _)⟩
  exact bill_mono (Nat.add_le_add (Nat.le_trans (parse_ok x hy).2.2 (red_mono b))
    (Nat.add_le_add (start_mono b) (Nat.le_trans v.1
      (Nat.add_le_add (start_mono b) (arith_mono b)))))
    (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add b l))))
    (Nat.add_le_add (Nat.mul_le_mul_left 8 (Nat.succ_le_succ b)) c)

theorem algorithms (x : Int) (hy : 0 < y) :
    let t := mkRat x y
    let w := lengthIn x y
    let a := fun m => cached m x y hy
    (((a .membership).accepted = true ↔ ENX.F t) ∧ (a .membership).price ≤ bound w) ∧
    (∃ z, (a .weak).ticket.Is z ∧ ENX.F z ∧ t ≤ z ∧
      (∀ u, ENX.F u → t ≤ u → z ≤ u) ∧
      (Dyadic t → (a .weak).price ≤ bound w) ∧
      (a .weak).price ≤ bound (w + lengthIn z.num z.den)) ∧
    (∃ z, (a .strict).ticket.Is z ∧ ENX.F z ∧ t < z ∧
      (∀ u, ENX.F u → t < u → z ≤ u) ∧
      (a .strict).price ≤ bound (w + lengthIn z.num z.den)) := by
  intro t w a
  obtain ⟨_,⟨p,q,r⟩,u,v,z⟩ := flat_algorithms t
  obtain ⟨_,me,mb⟩ := price .membership x hy
  obtain ⟨we,_,wb⟩ := price .weak x hy
  obtain ⟨se,_,sb⟩ := price .strict x hy
  refine ⟨⟨me.trans (membership_answer _),mb⟩,
    ⟨ceiling t,we,p,q,r,?_,Nat.le_trans wb (bound_mono ?_)⟩,
    ⟨next t,se,u,v,z,Nat.le_trans sb (bound_mono ?_)⟩⟩
  · intro h
    change (a .weak).price ≤ bound (size .weak t w) at wb
    rw [size,ite_eq_left (den_power h)] at wb
    exact wb
  · unfold t w; simp only [size,lengthIn]; split <;> omega
  · unfold t w; simp only [size,lengthIn]; omega
end ENX.Scan.Flat.Jump
