import Results.Stein
import Results.Star
import Results.Packed

/-! Replace both normalizations. Keep the saved jumps and the iterated
integer pretest. All arithmetic counts refer to actual branches taken,
with a two-subtractor reservation per active binary gcd round. -/
namespace ENX.Scan.Flat.Quick
open ENX.Binary Pilot.Digit
open Jump (data untilStop first walk walk_eq events Result)
variable {w k y N : Nat} {t : Rat} {s : Bool}

theorem signed_eq (x : Int) (hy : 0 < y) :
    let a := Stein.reduce (lengthIn x y) x.natAbs y
    signed x a.top = (mkRat x y).num ∧ a.bottom = (mkRat x y).den := by
  obtain ⟨l,r⟩ := lengths x y
  obtain ⟨e,f,_⟩ := Stein.reduce_ok l r hy
  simp only [e,f]
  exact ⟨(signed_ok x hy).1,(signed_ok x hy).2.1⟩

def readPair (x : Int) (y : Nat) (hy : 0 < y) : Rat × Nat :=
  let a := Stein.reduce (lengthIn x y) x.natAbs y
  let u := (signed_eq x hy).1
  let v := (signed_eq x hy).2
  (⟨signed x a.top, a.bottom,by rw [v]; exact Rat.den_nz _,
    by rw [u,v]; exact Rat.reduced _⟩,a.cells)

theorem read_ok (x : Int) (hy : 0 < y) :
    (readPair x y hy).1 = mkRat x y ∧ Input (readPair x y hy).1 (lengthIn x y) ∧
    (readPair x y hy).2 ≤ Stein.cost (lengthIn x y) := by
  obtain ⟨a,b⟩ := signed_eq x hy
  obtain ⟨l,r⟩ := lengths x y
  have e : (readPair x y hy).1 = mkRat x y := Rat.ext a b
  refine ⟨e,?_,(Stein.reduce_ok l r hy).2.2⟩
  rw [e,← (parse_ok x hy).1]
  exact (parse_ok x hy).2.1

def last (s : Bool) (w j : Nat) (a : Cursor × Nat) : Ticket :=
  let b := Stein.reduce (w+j+1) a.1.num (2^j)
  ⟨b.top,b.bottom,a.2+b.cells,some (s,j)⟩

def work (w j : Nat) :=
  startCost w + j*(w+1+(w+j+1)) + Stein.cost (w+j+1)

structure Cert (t : Rat) (w : Nat) (r : Result) (a : Ticket) : Prop where
  top : r.1.top = a.top
  bottom : r.1.bottom = a.bottom
  path : r.1.path = a.path
  count : r.2 = events t w a.path
  budget : r.1.cells ≤ startCost w + work w (places a.path)

theorem last_ok (h : Input t w) (p : 0 ≤ t) (lo : ¬ meets s t (t.floor.toNat:Rat))
    (hi : meets s t ((t.floor.toNat:Rat)+1)) (l : t.floor.toNat < k) :
    let a := drive s w t.num.toNat t.den k
    let r := last s w k a
    let z := finishRow s w k a
    r.top = z.top ∧ r.bottom = z.bottom ∧ r.cells ≤ work w k := by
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
  obtain ⟨x,y,z⟩ := Stein.reduce_ok sz b (Nat.two_pow_pos _)
  simp only [last,finishRow,eq]
  exact ⟨x,y,Nat.add_le_add c z⟩

def strictRun (t : Rat) (w : Nat) (p : 0 ≤ t) (h : Input t w) : Result :=
  let r := (untilStop t w p h 0 (first w t.num.toNat t.den) rfl (Nat.zero_le _)).val
  (last true w r.1 (data r.2),r.2.ticks)

theorem strict_ok (p : 0 ≤ t) (h : Input t w) :
    Cert t w (strictRun t w p h) (askStrict t w p h) := by
  unfold strictRun
  dsimp only
  obtain ⟨a,b⟩ := (untilStop t w p h 0 (first w t.num.toNat t.den) rfl
    (Nat.zero_le _)).property
  rw [b,a,walk_eq,askStrict_eq,← next_eq]
  obtain ⟨x,y,z⟩ := last_ok (s:=true) h p (Rat.not_lt.mpr (unit_floor p).1)
    (unit_floor p).2 (output_bounds p).1
  exact ⟨x,y,rfl,rfl,Nat.le_trans z (Nat.le_add_left ..)⟩

def gridRun (t : Rat) (w : Nat) : Result :=
  let a := setup w t.num.toNat t.den
  let j := t.den.log2
  if t.den = 1 ∨ j ≤ a.quot then (⟨t.num.toNat,t.den,a.cells,none⟩,0)
  else
    let z := walk false w t.num.toNat t.den j
    let r := last false w j (data z)
    ({r with cells := a.cells+r.cells},z.ticks)

theorem grid_ok (p : 0 ≤ t) (h : Input t w) :
    Cert t w (gridRun t w) (askGrid t w p) := by
  have c := (setup_ok p h.x h.y).2.2
  simp only [gridRun,askGrid,h.start p,integer_test p]
  split
  · exact ⟨rfl,rfl,rfl,rfl,by simp [c,startCost]⟩
  next g =>
    obtain ⟨a,b⟩ := unit_floor p
    have lo : ¬ meets false t (t.floor.toNat:Rat) := show ¬ t ≤ _ by grind only
    have hi : meets false t ((t.floor.toNat:Rat)+1) := Rat.le_of_lt b
    obtain ⟨x,y,z⟩ := last_ok (k:=t.den.log2) h p lo hi (by omega)
    rw [walk_eq]
    exact ⟨x,y,rfl,rfl,Nat.add_le_add (Nat.le_of_eq c) z⟩

def solve (m : Mode) (t : Rat) (w : Nat) (h : Input t w) : Result :=
  if r : 0 ≤ t.num then
    let p := Rat.num_nonneg.mp r
    match m with
    | .strict => strictRun t w p h
    | .weak => if t.den = 2^t.den.log2 then gridRun t w else strictRun t w p h
    | .membership => if t.den = 2^t.den.log2 then gridRun t w else (zeroTicket,0)
  else (zeroTicket,0)

def choose (m : Mode) (t : Rat) (w : Nat) (h : Input t w) : Result :=
  if Star.canSkip m t w then (Fast.immediate t,0) else solve m t w h

theorem cert (m : Mode) (h : Input t w) :
    Cert t w (choose m t w h) (Star.ticket m t w h) := by
  simp only [choose,Star.ticket]
  split
  · exact ⟨rfl,rfl,rfl,rfl,Nat.zero_le _⟩
  unfold solve ask
  split
  next r =>
    have p := Rat.num_nonneg.mp r
    cases m <;> simp only
    · split
      · exact grid_ok p h
      · exact ⟨rfl,rfl,rfl,rfl,Nat.zero_le _⟩
    · split
      · exact grid_ok p h
      · exact strict_ok p h
    · exact strict_ok p h
  · exact ⟨rfl,rfl,rfl,rfl,Nat.zero_le _⟩
end ENX.Scan.Flat.Quick
