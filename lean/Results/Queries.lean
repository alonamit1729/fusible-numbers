import Results.Register
/-! Section 15 on binary words. The precision w bounds both unsigned
input fields. Positions are never supplied by an oracle. In strict
mode we stop at the first exhausted row. -/
namespace ENX.Scan.Flat
open ENX.Binary

variable {w k N : Nat} {t : Rat} {s : Bool}

structure Input (t : Rat) (w : Nat) : Prop where
  x : t.num.toNat < 2^w
  y : t.den < 2^w

theorem Input.floor (_h : Input t w) (p : 0 ≤ t) :
    t.floor.toNat = t.num.toNat/t.den := by
  rw [Rat.floor_def,← Int.toNat_of_nonneg (Rat.num_nonneg.mpr p),← Int.natCast_ediv,
    Int.toNat_natCast,Int.toNat_natCast]

theorem Input.start (h : Input t w) (p : 0 ≤ t) :
    (setup w t.num.toNat t.den).quot = t.floor.toNat := (setup_ok p h.x h.y).1

theorem strict_drive (p : 0 ≤ t) (h : Input t w) (j : Nat) :
    (drive true w t.num.toNat t.den j).1 = currentRow true t j :=
  (drive_ok p h.x h.y (s:=true) (Rat.not_lt.mpr (unit_floor p).1) (unit_floor p).2 j).1

def lastRow (t : Rat) (w : Nat) (p : 0 ≤ t) (h : Input t w)
    (j : Nat) (a : Cursor × Nat) (e : a = drive true w t.num.toNat t.den j)
    (b : j ≤ (strict t).den.log2) :
    {v : Nat × Cursor × Nat // v.1 = (strict t).den.log2 ∧
      v.2 = drive true w t.num.toNat t.den v.1} :=
  if l : done a.1 then
    ⟨(j,a), by
      rw [e,strict_drive p h,halt p] at l
      exact ⟨Nat.le_antisymm b l,e⟩⟩
  else
    let u := update true w t.den a.1 (j+1)
    lastRow t w p h (j+1) (u.1,a.2+u.2) (by subst a; rfl)
      (by rw [e,strict_drive p h,halt p] at l; omega)
termination_by (strict t).den.log2 - j
decreasing_by rw [e,strict_drive p h,halt p] at l; omega

structure Ticket where
  top : Nat
  bottom : Nat
  cells : Nat
  path : Option (Bool × Nat)

def Ticket.Is (a : Ticket) (z : Rat) : Prop := (a.top:Int) = z.num ∧ a.bottom = z.den

def Ticket.matches (a : Ticket) (t : Rat) : Bool :=
  decide ((a.top:Int) = t.num ∧ a.bottom = t.den)

theorem Ticket.correct {a : Ticket} {z : Rat} (e : a.Is z) :
    a.matches t = true ↔ z = t := by
  rw [Ticket.matches,decide_eq_true_eq,e.1,e.2]
  exact ⟨fun b => Rat.ext b.1 b.2, by rintro rfl; exact ⟨rfl,rfl⟩⟩

def finishRow (s : Bool) (w j : Nat) (a : Cursor × Nat) : Ticket :=
  let b := reduce (w+j+1) a.1.num (2^j)
  ⟨b.top,b.bottom,a.2+b.cells,some (s,j)⟩

def askStrict (t : Rat) (w : Nat) (p : 0 ≤ t) (h : Input t w) : Ticket :=
  let z := (lastRow t w p h 0 (drive true w t.num.toNat t.den 0) rfl (Nat.zero_le _)).val
  finishRow true w z.1 z.2

theorem askStrict_eq (p : 0 ≤ t) (h : Input t w) :
    askStrict t w p h = finishRow true w (next t).den.log2
      (drive true w t.num.toNat t.den (next t).den.log2) := by
  unfold askStrict
  dsimp only
  obtain ⟨a,b⟩ := (lastRow t w p h 0 (drive true w t.num.toNat t.den 0)
    rfl (Nat.zero_le _)).property
  rw [b,a,next_eq]

def zeroTicket : Ticket := ⟨0,1,0,none⟩

def askGrid (t : Rat) (w : Nat) (_p : 0 ≤ t) : Ticket :=
  let a := setup w t.num.toNat t.den
  let j := t.den.log2
  if t.den = 1 ∨ j ≤ a.quot then ⟨t.num.toNat,t.den,a.cells,none⟩
  else
    let r := finishRow false w j (drive false w t.num.toNat t.den j)
    { r with cells := a.cells+r.cells }

inductive Mode where | membership | weak | strict

def ask (m : Mode) (t : Rat) (w : Nat) (h : Input t w) : Ticket :=
  if r : 0 ≤ t.num then
    let p := Rat.num_nonneg.mp r
    match m with
    | .strict => askStrict t w p h
    | .weak => if t.den = 2^t.den.log2 then askGrid t w p else askStrict t w p h
    | .membership => if t.den = 2^t.den.log2 then askGrid t w p else zeroTicket
  else zeroTicket


/-- A general trace certificate, independent of the mode selecting it. -/
def startCost (w : Nat) := w*(w+1)+w
def arithmetic (w k : Nat) :=
  startCost w + k*(w+1+(w+k+1)) + redBound (w+k+1)

def Trace (t : Rat) (w N : Nat) (a : Ticket) : Prop :=
  a.cells ≤ startCost w + arithmetic w N ∧
  ∀ s j, a.path = some (s,j) →
    j ≤ N ∧ t.floor.toNat < j ∧ ¬ meets s t (t.floor.toNat:Rat) ∧
      meets s t ((t.floor.toNat:Rat)+1)

theorem arithmetic_le (le : k ≤ N) (w : Nat) : arithmetic w k ≤ arithmetic w N := by
  unfold arithmetic redBound
  apply Nat.add_le_add
  · exact Nat.add_le_add_left (Nat.mul_le_mul le (by omega)) _
  · exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))

theorem finish_ok (h : Input t w) (p : 0 ≤ t) (lo : ¬ meets s t (t.floor.toNat:Rat))
    (hi : meets s t ((t.floor.toNat:Rat)+1)) (l : t.floor.toNat < k) :
    let a := finishRow s w k (drive s w t.num.toNat t.den k)
    a.Is (answer (currentRow s t k) k) ∧ a.cells ≤ arithmetic w k := by
  have n := Nat.lt_of_le_of_lt (Nat.div_le_self t.num.toNat t.den) h.x
  rw [← h.floor p] at n
  obtain ⟨eq,c⟩ := drive_ok p h.x h.y lo hi k
  have e := (run_ok lo hi l (Nat.le_refl k)).1.num
  have sz : (currentRow s t k).num < 2^(w+k+1) := by
    rw [currentRow,e,Nat.pow_succ,Nat.pow_add]
    have le := Nat.le_trans (num_le s t.den t.floor.toNat (seed t t.floor.toNat) k)
      (Nat.mul_le_mul_right (2^k) n)
    have := Nat.two_pow_pos (w+k)
    rw [Nat.pow_add] at this
    omega
  have b : 2^k < 2^(w+k+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨x,y,_,_,z⟩ := reduce_ok sz b (Nat.two_pow_pos _)
  simp only [finishRow,eq,Ticket.Is,answer]
  exact ⟨⟨x,y⟩, Nat.add_le_add c z⟩

theorem strict_ticket (h : Input t w) (p : 0 ≤ t) (le : (next t).den.log2 ≤ N) :
    (askStrict t w p h).Is (next t) ∧ Trace t w N (askStrict t w p h) := by
  have lo : ¬ meets true t (t.floor.toNat:Rat) := Rat.not_lt.mpr (unit_floor p).1
  have hi : meets true t ((t.floor.toNat:Rat)+1) := (unit_floor p).2
  have l := (output_bounds p).1
  obtain ⟨a,b⟩ := finish_ok h p lo hi l
  rw [askStrict_eq]
  refine ⟨?_,by have := arithmetic_le le w; omega,?_⟩
  · rw [(tracks_strict p _).answer_eq,next_eq,strict_out p _ ((strict_stop p _).mpr
      (Nat.le_refl _))] at a
    rw [next_eq]
    exact a
  · intro s j e
    simp only [finishRow,Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨le,l,lo,hi⟩

theorem integer_test (p : 0 ≤ t) : t.den = 1 ↔ t = (t.floor.toNat:Rat) := by
  constructor
  · intro d
    have u := frac t p
    simp [d] at u
    have f : t.floor.toNat = t.num.toNat := by simp [Rat.floor_def,d]
    rw [f]
    exact u
  · intro e
    exact (congrArg Rat.den e).trans (Rat.den_natCast _)

theorem grid_ticket (h : Input t w) (p : 0 ≤ t) (le : w ≤ N) :
    (askGrid t w p).Is (grid t t.den.log2) ∧ Trace t w N (askGrid t w p) := by
  have c := (setup_ok p h.x h.y).2.2
  have m := h.start p
  have l := (Nat.log2_lt (Nat.ne_of_gt t.den_pos)).mpr h.y
  simp only [askGrid,m,integer_test p,grid,ite_eq_right (Rat.not_lt.mpr p)]
  split
  · refine ⟨⟨Int.toNat_of_nonneg (Rat.num_nonneg.mpr p),rfl⟩,?_,?_⟩
    · simp [c,startCost]
    · simp
  next g =>
    obtain ⟨a,b⟩ := unit_floor p
    have lo : ¬ meets false t (t.floor.toNat:Rat) := show ¬ t ≤ _ by grind only
    have hi : meets false t ((t.floor.toNat:Rat)+1) := Rat.le_of_lt b
    have z : t.floor.toNat < t.den.log2 := by omega
    obtain ⟨e,r⟩ := finish_ok h p lo hi z
    refine ⟨e,Nat.add_le_add (Nat.le_of_eq c) (Nat.le_trans r (arithmetic_le (by omega) _)),?_⟩
    intro s j u
    simp only [finishRow,Option.some.injEq,Prod.mk.injEq] at u
    obtain ⟨rfl,rfl⟩ := u
    exact ⟨by omega,z,lo,hi⟩


def desired (m : Mode) (t : Rat) :=
  match m with
  | .strict => next t
  | .weak => ceiling t
  | .membership => if t.den = 2^t.den.log2 then grid t t.den.log2 else 0

def size (m : Mode) (t : Rat) (w : Nat) :=
  match m with
  | .strict => w+(next t).den.log2
  | .weak => if t.den = 2^t.den.log2 then w else w+(ceiling t).den.log2
  | .membership => w

theorem zeros (w N : Nat) (t : Rat) : zeroTicket.Is 0 ∧ Trace t w N zeroTicket := by
  exact ⟨⟨rfl,rfl⟩,Nat.zero_le _,by simp [zeroTicket]⟩

theorem ask_spec (m : Mode) (h : Input t w) :
    (ask m t w h).Is (desired m t) ∧ Trace t w (size m t w) (ask m t w h) := by
  rw [ask]
  split
  next r =>
    have p := Rat.num_nonneg.mp r
    cases m with
    | strict => exact strict_ticket h p (Nat.le_add_left ..)
    | weak =>
      simp only [desired,size,ceiling]
      by_cases e : t.den = 2^t.den.log2
      · simp only [ite_eq_left e]
        exact grid_ticket h p (Nat.le_refl _)
      · simp only [ite_eq_right e]
        exact strict_ticket h p (Nat.le_add_left ..)
    | membership =>
      simp only [desired,size]
      split
      · exact grid_ticket h p (Nat.le_refl _)
      · exact zeros .. 
  next r =>
    have p : ¬ 0 ≤ t := mt Rat.num_nonneg.mpr r
    have a : next t = 0 := by rw [next,dite_eq_right p]
    have b : grid t t.den.log2 = 0 := by rw [grid,ite_eq_left (Rat.not_le.mp p)]
    have e : desired m t = 0 := by cases m <;> simp [desired,ceiling,a,b]
    rw [e]
    exact zeros ..

theorem membership_answer (t : Rat) : desired .membership t = t ↔ F t := by
  rw [← (flat_algorithms t).1,test,desired,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  split
  next h => exact ⟨fun e => ⟨h,e⟩,And.right⟩
  next h =>
    have ne : 0 ≠ t := by intro l; subst t; exact h rfl
    simp [ne,h]

theorem answers (h : Input t w) :
    ((ask .membership t w h).matches t = true ↔ F t) ∧
    (∃ z, (ask .weak t w h).Is z ∧ F z ∧ t ≤ z ∧ ∀ u, F u → t ≤ u → z ≤ u) ∧
    (∃ z, (ask .strict t w h).Is z ∧ F z ∧ t < z ∧ ∀ u, F u → t < u → z ≤ u) :=
  ⟨(Ticket.correct (ask_spec .membership h).1).trans (membership_answer t),
   ⟨ceiling t,(ask_spec .weak h).1,(flat_algorithms t).2.1⟩,
   ⟨next t,(ask_spec .strict h).1,(flat_algorithms t).2.2⟩⟩
end ENX.Scan.Flat

