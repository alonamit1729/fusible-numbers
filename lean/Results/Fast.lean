import Results.Bypass

/-! A one-pass algorithm with a logarithmic cutoff. The pretest is
charged one full setup and eight extra control events per input
position plus eight, including on a miss. This permits a new setup
in the fallback scanner. -/
namespace ENX.Scan.Flat.Fast
open Pilot.Digit ENX.Binary Counted
variable {t : Rat} {w N y : Nat}

def choose (m : Mode) (t : Rat) (w : Nat) (h : Input t w) : Result :=
  if canSkip m t w then (immediate t,0) else solve m t w h

theorem choice_eq (m : Mode) (h : Input t w) :
    choose m t w h = report t (ticket m t w h) := by
  simp only [choose,ticket,solve_eq]
  split <;> rfl

def extra (w : Nat) := 8*(w+1)

def runFast (m : Mode) (x : Int) (y : Nat) (hy : 0 < y) : Receipt :=
  let a := parse x y hy
  let w := lengthIn x y
  let b := choose m a.1 w (parse_ok x hy).2.1
  let r := {b.1 with cells := a.2+(startCost w+b.1.cells)}
  let e := extra w+b.2
  ⟨r,r.matches a.1,e,bill r.cells (width w (places r.path)) e⟩

def bound (N : Nat) := 4096*(N+1)^4*((N+1).log2+1)

theorem bound_mono (l : w ≤ N) : bound w ≤ bound N :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ l) _))
    (Nat.succ_le_succ (log_le l))

theorem majorant (N : Nat) :
    bill (redBound N+(startCost N+(startCost N+arithmetic N N))) (width N N)
      (extra N+(square N+traffic N)) ≤ bound N := by
  have c : cap N ≤ (N+1)*(N+1) := Nat.mul_le_mul_left _ (Nat.log2_le_self _)
  have h : traffic N ≤ 3*((cap N+1)*square N)+(cap N+1)+cap N*((N+1)*(N+1)+1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ c)) _
  refine Nat.le_trans (bill_mono (Nat.le_refl _) (Nat.le_refl _)
    (Nat.add_le_add_left (Nat.add_le_add_left h _) _)) ?_
  unfold bill width redBound startCost extra cap square bound
  unfold arithmetic startCost redBound
  generalize (N+1).log2 = L
  grind

theorem price (m : Mode) (x : Int) (hy : 0 < y) :
    let t := mkRat x y
    let w := lengthIn x y
    let r := runFast m x y hy
    r.ticket.Is (desired m t) ∧
    (r.accepted = true ↔ desired m t = t) ∧
    r.price ≤ bound (size m t w) := by
  intro t w r
  unfold t
  rw [← (parse_ok x hy).1]
  obtain ⟨a,v,s⟩ := spec m (parse_ok x hy).2.1
  obtain ⟨l,c⟩ := short_trace v s
  have b := size_le m (parse x y hy).1 w
  simp only [r,runFast,choice_eq,report]
  refine ⟨a,Ticket.correct a, Nat.le_trans ?_ (majorant _)⟩
  exact bill_mono (Nat.add_le_add (Nat.le_trans (parse_ok x hy).2.2 (red_mono b))
    (Nat.add_le_add (start_mono b) (Nat.le_trans v.1
      (Nat.add_le_add (start_mono b) (arith_mono b)))))
    (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add b l))))
    (Nat.add_le_add (Nat.mul_le_mul_left 8 (Nat.succ_le_succ b)) c)

theorem algorithms (x : Int) (hy : 0 < y) :
    let t := mkRat x y
    let w := lengthIn x y
    let a := fun m => runFast m x y hy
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
end ENX.Scan.Flat.Fast
