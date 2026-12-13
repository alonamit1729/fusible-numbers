import Results.Counted

/-! A counted implementation including normalization, choice of mode,
the strict stopping loop and output reduction. The functions in this
file do not need to run a second observer to obtain the cost. -/
namespace ENX.Scan.Flat.Counted

variable {t : Rat} {w j y : Nat}

theorem stop_iff (p : 0 ≤ t) (h : Input t w) (j : Nat) :
    (scanTo true w t.num.toNat t.den j).stop = true ↔ (strict t).den.log2 ≤ j := by
  rw [scan_spec (s:=true) h p (Rat.not_lt.mpr (unit_floor p).1) (unit_floor p).2]
  exact halt p j

def untilStop (t : Rat) (w : Nat) (p : 0 ≤ t) (h : Input t w)
    (j : Nat) (a : Frame) (e : a = scanTo true w t.num.toNat t.den j)
    (b : j ≤ (strict t).den.log2) :
    {z : Nat × Frame // z.1 = (strict t).den.log2 ∧
      z.2 = scanTo true w t.num.toNat t.den z.1} :=
  if l : a.stop then
    ⟨(j,a),by rw [e,stop_iff p h] at l; exact ⟨Nat.le_antisymm b l,e⟩⟩
  else untilStop t w p h (j+1) (tick true w t.den (j+1) a)
    (by subst a; rfl) (by rw [e,stop_iff p h] at l; omega)
termination_by (strict t).den.log2 - j
decreasing_by rw [e,stop_iff p h] at l; omega

abbrev Result := Ticket × Nat

def report (t : Rat) (a : Ticket) : Result := (a,passes t a.path)

def strictRun (t : Rat) (w : Nat) (p : 0 ≤ t) (h : Input t w) : Result :=
  let r := (untilStop t w p h 0 (first w t.num.toNat t.den) rfl (Nat.zero_le _)).val
  (finishRow true w r.1 r.2.data,r.2.ticks)

theorem strict_eq (p : 0 ≤ t) (h : Input t w) :
    strictRun t w p h = report t (askStrict t w p h) := by
  unfold strictRun
  dsimp only
  obtain ⟨a,b⟩ := (untilStop t w p h 0 (first w t.num.toNat t.den) rfl
    (Nat.zero_le _)).property
  rw [b,a,scan_spec (s:=true) h p (Rat.not_lt.mpr (unit_floor p).1) (unit_floor p).2,
    askStrict_eq,next_eq]
  rfl

def gridRun (t : Rat) (w : Nat) : Result :=
  let a := setup w t.num.toNat t.den
  let j := t.den.log2
  if t.den = 1 ∨ j ≤ a.quot then (⟨t.num.toNat,t.den,a.cells,none⟩,0)
  else
    let z := scanTo false w t.num.toNat t.den j
    let r := finishRow false w j z.data
    ({r with cells := a.cells+r.cells},z.ticks)

theorem grid_eq (p : 0 ≤ t) (h : Input t w) :
    gridRun t w = report t (askGrid t w p) := by
  simp only [gridRun,askGrid,h.start p,integer_test p]
  split
  · rfl
  next g =>
    obtain ⟨a,b⟩ := unit_floor p
    have l : ¬ meets false t (t.floor.toNat:Rat) := show ¬ t ≤ _ by grind only
    rw [scan_spec h p l (Rat.le_of_lt b)]
    rfl

def solve (m : Mode) (t : Rat) (w : Nat) (h : Input t w) : Result :=
  if r : 0 ≤ t.num then
    let p := Rat.num_nonneg.mp r
    match m with
    | .strict => strictRun t w p h
    | .weak => if t.den = 2^t.den.log2 then gridRun t w else strictRun t w p h
    | .membership => if t.den = 2^t.den.log2 then gridRun t w else (zeroTicket,0)
  else (zeroTicket,0)

theorem solve_eq (m : Mode) (h : Input t w) :
    solve m t w h = report t (ask m t w h) := by
  unfold solve ask
  split
  next r =>
    have p := Rat.num_nonneg.mp r
    cases m <;> simp only [strict_eq p h,grid_eq p h]
    · split <;> rfl
    · split <;> rfl
  · rfl

structure Receipt where
  ticket : Ticket
  accepted : Bool
  events : Nat
  price : Nat

def execute (m : Mode) (x : Int) (y : Nat) (hy : 0 < y) : Receipt :=
  let a := parse x y hy
  let w := lengthIn x y
  let b := solve m a.1 w (parse_ok x hy).2.1
  let r := {b.1 with cells := a.2+b.1.cells}
  ⟨r,r.matches a.1,b.2,bill r.cells (width w (places r.path)) b.2⟩

theorem execute_eq (m : Mode) (x : Int) (hy : 0 < y) :
    let r := query m x y hy
    let t := mkRat x y
    execute m x y hy =
      ⟨r,r.matches (parse x y hy).1,passes t r.path,bitCost t (lengthIn x y) r⟩ := by
  simp only [execute,solve_eq,report,query,bitCost]
  rw [← (parse_ok x hy).1]

open Pilot.Digit

theorem algorithms (x : Int) (hy : 0 < y) :
    let t := mkRat x y
    let w := lengthIn x y
    let a := fun m => execute m x y hy
    (((a .membership).accepted = true ↔ ENX.F t) ∧ (a .membership).price ≤ polynomial w) ∧
    (∃ z, (a .weak).ticket.Is z ∧ ENX.F z ∧ t ≤ z ∧
      (∀ u, ENX.F u → t ≤ u → z ≤ u) ∧
      (Dyadic t → (a .weak).price ≤ polynomial w) ∧
      (a .weak).price ≤ polynomial (w + lengthIn z.num z.den)) ∧
    (∃ z, (a .strict).ticket.Is z ∧ ENX.F z ∧ t < z ∧
      (∀ u, ENX.F u → t < u → z ≤ u) ∧
      (a .strict).price ≤ polynomial (w + lengthIn z.num z.den)) := by
  simp only [execute_eq]
  exact binary_algorithms x hy
end ENX.Scan.Flat.Counted
