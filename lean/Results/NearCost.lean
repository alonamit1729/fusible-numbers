import Results.Quick
import Results.ReductionCost

namespace ENX.Scan.Flat.Quick
open ENX.Binary Pilot.Digit
open Star (volume room limit limit_mono)
open Jump (tariff events)
open Packed (jobOK)
variable {w k y N : Nat} {t : Rat}

-- Separate the arithmetic length from the number of places actually visited.
def factor (k : Nat) := ((k+1).log2+1)*(limit k+1)^2
def lists (k : Nat) := 2048*(k+1)^2*factor k
def wide (w k : Nat) := 128*(w+k+2)
def charge (w k c e : Nat) :=
  bill c (width w k) (wide w k) + 32*(idxWidth k*e)
def bound (N : Nat) := 65536*(N+1)^2*factor N

theorem factor_mono (l : k ≤ N) : factor k ≤ factor N :=
  Nat.mul_le_mul (Nat.succ_le_succ (log_le l))
    (Nat.pow_le_pow_left (Nat.succ_le_succ (limit_mono l)) _)

theorem bound_mono (l : k ≤ N) : bound k ≤ bound N :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ l) _))
    (factor_mono l)

theorem visits (k : Nat) : 32*(idxWidth k * volume k) ≤ lists k := by
  unfold idxWidth volume room tariff lists factor
  generalize (k+1).log2 = L
  generalize limit k = D
  grind

theorem quadratic (w k : Nat) :
    bill (Stein.cost w + (startCost w + (startCost w + work w k))) (width w k) (wide w k)
      ≤ 12288*(w+k+2)^2 := by
  unfold bill work startCost Stein.cost width wide
  grind

theorem majorant {c e : Nat}
    (u : c ≤ Stein.cost w + (startCost w + (startCost w + work w k)))
    (d : e ≤ volume k) :
    charge w k c e ≤ 12288*(w+k+2)^2 + lists k := by
  exact Nat.add_le_add (Nat.le_trans (bill_mono u (Nat.le_refl _) (Nat.le_refl _))
    (quadratic w k)) (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ d)) (visits k))

theorem global_bound (b : w ≤ N) (l : k ≤ N) :
    12288*(w+k+2)^2 + lists k ≤ bound N := by
  have r : 1 ≤ factor N := by unfold factor; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have z : 12288*(w+k+2)^2 ≤ 12288*(2*(N+1))^2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have d : lists k ≤ lists N := Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ l) _)) (factor_mono l)
  refine Nat.le_trans (Nat.add_le_add (Nat.le_trans z (Nat.le_mul_of_pos_right _ r)) d) ?_
  unfold lists bound
  generalize factor N = D
  grind

theorem local_events {a : Ticket} (h : Input t w) (r : Trace t w N a)
    (u : Star.Small t a) :
    places a.path ≤ N ∧ events t w a.path ≤ volume (places a.path) := by
  cases e : a.path with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some v =>
    obtain ⟨s,j⟩ := v
    obtain ⟨l,b,lo,hi⟩ := r.2 s j e
    have p : 0 ≤ t := by
      have z : (0:Rat) ≤ t.floor.toNat := Rat.natCast_nonneg
      cases s <;> simp [meets] at lo <;> grind only
    exact ⟨l,Star.walk_cost h p lo hi b (u s j e) (Nat.le_refl j)⟩

def run (m : Mode) (x : Int) (y : Nat) (hy : 0 < y) : Counted.Receipt :=
  let a := readPair x y hy
  let w := lengthIn x y
  let b := choose m a.1 w (read_ok x hy).2.1
  let r := {b.1 with cells := a.2+(startCost w+b.1.cells)}
  let k := places r.path
  ⟨r,r.matches a.1,wide w k+b.2,charge w k r.cells b.2⟩

theorem detailed (m : Mode) (x : Int) (hy : 0 < y) :
    let t := mkRat x y
    let w := lengthIn x y
    let r := run m x y hy
    let k := places r.ticket.path
    r.ticket.Is (desired m t) ∧
    (r.accepted = true ↔ desired m t = t) ∧
    k ≤ size m t w ∧ r.price ≤ 12288*(w+k+2)^2 + lists k := by
  intro t w r k
  unfold t
  rw [← (read_ok x hy).1]
  obtain ⟨a,v,s⟩ := Star.spec m (read_ok x hy).2.1
  obtain ⟨l,c⟩ := local_events (read_ok x hy).2.1 v s
  obtain ⟨e,f,g,d,b⟩ := cert m (read_ok x hy).2.1
  have z : r.ticket.Is (desired m (readPair x y hy).1) :=
    ⟨(congrArg Nat.cast e).trans a.1,f.trans a.2⟩
  refine ⟨z,Ticket.correct z,?_⟩
  simp only [k,r,run,g,d]
  exact ⟨l,majorant (Nat.add_le_add (read_ok x hy).2.2 (Nat.add_le_add (Nat.le_refl _) b)) c⟩

theorem price (m : Mode) (x : Int) (hy : 0 < y) :
    let t := mkRat x y
    let w := lengthIn x y
    let r := run m x y hy
    r.ticket.Is (desired m t) ∧
    (r.accepted = true ↔ desired m t = t) ∧
    r.price ≤ bound (size m t w) := by
  obtain ⟨a,b,c,d⟩ := detailed m x hy
  exact ⟨a,b,Nat.le_trans d (global_bound (size_le ..) c)⟩

theorem algorithms (x : Int) (hy : 0 < y) :
    let t := mkRat x y
    let w := lengthIn x y
    let a := fun m => run m x y hy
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
theorem live_width (m : Mode) (x : Int) {y i k : Nat} (hy : 0 < y) {s : Bool}
    (e : (run m x y hy).ticket.path = some (s,k)) (l : i ≤ k) :
    let t := mkRat x y
    let w := lengthIn x y
    let f := Jump.walk s w t.num.toNat t.den i
    let v := 2^idxWidth k
    let W := width w k
    f.ptr+1 < v ∧ f.db.rows.length+1 < v ∧ f.db.memo.length+1 < v ∧
      2*f.rem < 2^W ∧ 2*f.num < 2^W ∧
      ∀ j, j ≤ f.db.rows.length →
        let d := read f.db.rows j
        d.top+1 < v ∧ d.last+1 < v ∧ d.shift+1 < v ∧ d.parent+1 < v ∧
        (∀ b, d.state = some b → b+1 < v) ∧ jobOK k (Jump.lookup f.db.memo j) := by
  rw [← (read_ok x hy).1]
  have h := (read_ok x hy).2.1
  simp only [run,(cert m h).path] at e
  exact Packed.storage h (Star.spec m h).2.1 e l
end ENX.Scan.Flat.Quick
