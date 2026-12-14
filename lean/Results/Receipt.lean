import Results.Rounds
namespace ENX.Scan.Flat.Quick
open ENX.Binary.Stein
open Jump (walk data untilStop first)
variable {s : Bool} {t : Rat} {w k y : Nat}

/-- Observe the arithmetic contribution beyond input reduction and
the fixed precheck. A non-strict path has one extra setup pass. -/
def balance (t : Rat) (w : Nat) (r : Ticket) : Prop :=
  match r.path with
  | none => r.cells = 0 ∨ r.cells = startCost w
  | some (s,k) =>
    let f := walk s w t.num.toNat t.den k
    let v := w+k+1
    r.cells = (if s then 0 else startCost w) +
      (f.cells + (scanRounds t w (some (s,k))*(2*v) + 2*(v*(v+1))))

theorem finish_balance (h : Input t w) (p : 0 ≤ t)
    (lo : ¬ meets s t (t.floor.toNat:Rat)) (hi : meets s t ((t.floor.toNat:Rat)+1))
    (l : t.floor.toNat < k) :
    let f := walk s w t.num.toNat t.den k
    let v := w+k+1
    (last s w k (data f)).cells =
      f.cells + (scanRounds t w (some (s,k))*(2*v) + 2*(v*(v+1))) := by
  have n := Nat.lt_of_le_of_lt (Nat.div_le_self t.num.toNat t.den) h.x
  rw [← h.floor p] at n
  have e := (run_ok lo hi l (Nat.le_refl k)).1.num
  have sz : (data (walk s w t.num.toNat t.den k)).1.num < 2^(w+k+1) := by
    rw [Jump.cursor_eq h p lo hi,currentRow,e,Nat.pow_succ,Nat.pow_add]
    have le := Nat.le_trans (num_le s t.den t.floor.toNat (seed t t.floor.toNat) k)
      (Nat.mul_le_mul_right (2^k) n)
    have := Nat.two_pow_pos (w+k)
    rw [Nat.pow_add] at this
    omega
  have b : 2^k < 2^(w+k+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact congrArg (_ + ·) (exact_cost sz b (Nat.two_pow_pos _))

theorem grid_balance (p : 0 ≤ t) (h : Input t w) :
    balance t w (gridRun t w).1 := by
  have c : (setup w t.num.toNat t.den).cells = startCost w := (setup_ok p h.x h.y).2.2
  simp only [gridRun,h.start p,integer_test p]
  split
  · exact Or.inr c
  next g =>
    obtain ⟨a,b⟩ := unit_floor p
    have lo : ¬ meets false t (t.floor.toNat:Rat) := show ¬ t ≤ _ by grind only
    have hi : meets false t ((t.floor.toNat:Rat)+1) := Rat.le_of_lt b
    exact congr (congrArg Nat.add c) (finish_balance (k:=t.den.log2) h p lo hi (by omega))

theorem strict_balance (p : 0 ≤ t) (h : Input t w) :
    balance t w (strictRun t w p h).1 := by
  unfold strictRun
  dsimp only
  obtain ⟨a,b⟩ := (untilStop t w p h 0 (first w t.num.toNat t.den) rfl
    (Nat.zero_le _)).property
  rw [b,a,← next_eq]
  have e := finish_balance (s:=true) h p (Rat.not_lt.mpr (unit_floor p).1)
    (unit_floor p).2 (output_bounds p).1
  exact e.trans (Nat.zero_add _).symm

theorem choose_balance (m : Mode) (h : Input t w) : balance t w (choose m t w h).1 := by
  unfold choose
  split
  · exact Or.inl rfl
  unfold solve
  split
  next r =>
    have p := Rat.num_nonneg.mp r
    cases m <;> simp only
    · split
      · exact grid_balance p h
      · exact Or.inl rfl
    · split
      · exact grid_balance p h
      · exact strict_balance p h
    · exact strict_balance p h
  · exact Or.inl rfl

theorem receipt (m : Mode) (x : Int) (hy : 0 < y) :
    let w := lengthIn x y
    let t := (readPair x y hy).1
    let b := (choose m t w (read_ok x hy).2.1).1
    let r := run m x y hy
    r.ticket.path = b.path ∧ balance t w b ∧
      r.ticket.cells = rounds w (2*w) y x.natAbs * (2*w) + 2*(w*(w+1)) +
        (startCost w+b.cells) := by
  obtain ⟨l,u⟩ := lengths x y
  exact ⟨rfl,choose_balance m (read_ok x hy).2.1,
    congrArg (· + _) (exact_cost l u hy)⟩
end ENX.Scan.Flat.Quick
