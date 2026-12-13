import Results.Queries

namespace ENX.Scan.Flat
open ENX.Binary
variable {x : Int} {y w k N : Nat} {t : Rat}

def lengthIn (x : Int) (y : Nat) := (x.natAbs.log2+1)+(y.log2+1)

theorem lengths (x : Int) (y : Nat) :
    x.natAbs < 2^lengthIn x y ∧ y < 2^lengthIn x y :=
  ⟨Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)),
   Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))⟩

def signed (x : Int) (u : Nat) : Int := if x < 0 then -(u:Int) else u

theorem signed_ok (x : Int) (hy : 0 < y) :
    let a := reduce (lengthIn x y) x.natAbs y
    signed x a.top = (mkRat x y).num ∧ a.bottom = (mkRat x y).den ∧
    a.top ≤ x.natAbs ∧ a.bottom ≤ y ∧ a.cells ≤ redBound (lengthIn x y) := by
  obtain ⟨l,r⟩ := lengths x y
  obtain ⟨u,v,z,g,c⟩ := reduce_ok l r hy
  simp only [Rat.num_mkRat,Rat.den_mkRat,ite_eq_right (Nat.ne_of_gt hy),
    Int.natAbs_natCast] at u v ⊢
  refine ⟨?_,v,z,g,c⟩
  unfold signed
  split
  next h =>
    have d : ((y.gcd x.natAbs):Int) ∣ (x.natAbs:Int) :=
      Int.ofNat_dvd.mpr (Nat.gcd_dvd_right ..)
    rw [u,← Int.neg_ediv_of_dvd d,show -(x.natAbs:Int) = x by omega]
  next h =>
    rw [u,Int.natAbs_of_nonneg (by omega)]

/-- Construct the normalized pair without asking Rat to normalize it a second time. -/
def parse (x : Int) (y : Nat) (hy : 0 < y) : Rat × Nat :=
  let a := reduce (lengthIn x y) x.natAbs y
  let u := (signed_ok x hy).1
  let v := (signed_ok x hy).2.1
  (⟨signed x a.top, a.bottom,by rw [v]; exact Rat.den_nz _,
    by rw [u,v]; exact Rat.reduced _⟩,a.cells)

theorem parse_ok (x : Int) (hy : 0 < y) :
    (parse x y hy).1 = mkRat x y ∧ Input (parse x y hy).1 (lengthIn x y) ∧
    (parse x y hy).2 ≤ redBound (lengthIn x y) := by
  obtain ⟨a,b,u,v,c⟩ := signed_ok x hy
  obtain ⟨l,r⟩ := lengths x y
  refine ⟨Rat.ext a b,⟨?_,Nat.lt_of_le_of_lt v r⟩,c⟩
  simp only [parse,signed]
  split <;> omega

def query (m : Mode) (x : Int) (y : Nat) (hy : 0 < y) : Ticket :=
  let a := parse x y hy
  let b := ask m a.1 (lengthIn x y) (parse_ok x hy).2.1
  {b with cells := a.2+b.cells}

def accepts (x : Int) (y : Nat) (hy : 0 < y) : Bool :=
  let a := parse x y hy
  (ask .membership a.1 (lengthIn x y) (parse_ok x hy).2.1).matches a.1

theorem query_eq (m : Mode) (x : Int) (hy : 0 < y) :
    (query m x y hy).Is (desired m (mkRat x y)) := by
  have h := (ask_spec m (parse_ok x hy).2.1).1
  rw [← (parse_ok x hy).1]
  exact h

theorem all_queries (x : Int) (hy : 0 < y) :
    let t := mkRat x y
    (accepts x y hy = true ↔ F t) ∧
    (∃ z, (query .weak x y hy).Is z ∧ F z ∧ t ≤ z ∧ ∀ u, F u → t ≤ u → z ≤ u) ∧
    (∃ z, (query .strict x y hy).Is z ∧ F z ∧ t < z ∧ ∀ u, F u → t < u → z ≤ u) := by
  intro t
  refine ⟨?_,⟨ceiling t,query_eq .weak x hy,(flat_algorithms t).2.1⟩,
    ⟨next t,query_eq .strict x hy,(flat_algorithms t).2.2⟩⟩
  unfold t
  rw [← (parse_ok x hy).1]
  exact (answers (parse_ok x hy).2.1).1
end ENX.Scan.Flat

