import Results.JumpAudit
/-! Separate widths for addresses and for rational arithmetic.
The scanner here is exactly Jump.cached. This observer changes only
its bill. It also pays for one block of wide control events per digit. -/
namespace ENX.Scan.Flat.Packed
open Pilot.Digit ENX.Binary
open Jump (volume tariff)
variable {t : Rat} {w N k i y : Nat} {s : Bool} {a : Ticket}

def jobOK (k : Nat) : Job → Prop
  | .done p => p+1 < 2^idxWidth k
  | .ask p d => p+1 < 2^idxWidth k ∧ d+1 < 2^idxWidth k

theorem storage (h : Input t w) (r : Trace t w N a)
    (e : a.path = some (s,k)) (l : i ≤ k) :
    let f := Jump.walk s w t.num.toNat t.den i
    let v := 2^idxWidth k
    let W := width w k
    f.ptr+1 < v ∧ f.db.rows.length+1 < v ∧ f.db.memo.length+1 < v ∧
      2*f.rem < 2^W ∧ 2*f.num < 2^W ∧
      ∀ j, j ≤ f.db.rows.length →
        let d := read f.db.rows j
        d.top+1 < v ∧ d.last+1 < v ∧ d.shift+1 < v ∧ d.parent+1 < v ∧
        (∀ b, d.state = some b → b+1 < v) ∧ jobOK k (Jump.lookup f.db.memo j) := by
  intro f v W
  obtain ⟨_,b,lo,hi⟩ := r.2 s k e
  have p : 0 ≤ t := by
    have z : (0:Rat) ≤ t.floor.toNat := Rat.natCast_nonneg
    cases s <;> simp [meets] at lo <;> grind only
  obtain ⟨_,pu,sz,rm,nm,_,fields⟩ := width_ok h r e l
  have eq : (Jump.data f).1 = currentRow s t i := Jump.cursor_eq h p lo hi i
  rw [← eq] at pu sz rm nm fields
  have sz' : f.db.rows.length+1 < v := sz
  have safe : Safe k f.db.rows := by
    change Safe k (Jump.data f).1.rows
    rw [eq]
    exact (resources lo hi b l).1
  refine ⟨pu,sz,by rw [f.db.len]; exact sz',rm,nm,?_⟩
  intro j u
  obtain ⟨a1,a2,a3,a4,a5⟩ := fields j u
  refine ⟨a1,a2,a3,a4,a5,?_⟩
  have p1 := Jump.memo_fits safe u
  have kk : k+1 < v := Nat.lt_of_le_of_lt (Nat.succ_le_succ
    (show k ≤ rows k by unfold rows; rw [Nat.succ_mul]; omega)) (addr_lt k)
  cases hy : Jump.lookup f.db.memo j <;> rw [hy] at p1 <;>
    simp only [Jump.FitsJob,jobOK] at * <;> unfold v at * <;> omega

theorem log_cube (j : Nat) : (j+1)^3 ≤ 8*2^j := by
  match j with
  | 0 | 1 | 2 => decide
  | n+3 =>
    induction n with
    | zero => decide
    | succ n ih =>
      change (n+3+1+1)^3 ≤ 8*2^(n+3+1)
      rw [Nat.pow_succ 2]
      grind

theorem log_budget (N : Nat) : ((N+1).log2+1)^3 ≤ 8*(N+1) := by
  have e : 2^(N+1).log2 ≤ N+1 := by
    apply Nat.le_of_not_lt
    intro u
    have := (Nat.log2_lt (Nat.succ_ne_zero N)).mpr u
    exact Nat.lt_irrefl _ this
  exact Nat.le_trans (log_cube _) (Nat.mul_le_mul_left _ e)

theorem visits (N : Nat) : idxWidth N * volume N ≤ 512*(N+1)^3 := by
  have q : idxWidth N * volume N ≤ 64*(N+1)^2*((N+1).log2+1)^3 := by
    unfold idxWidth volume tariff cap
    generalize (N+1).log2 = L
    grind
  refine Nat.le_trans q (Nat.le_trans (Nat.mul_le_mul_left _ (log_budget N)) ?_)
  grind

def wide (w k : Nat) := 32*(w+k+2)

def amount (w k c e : Nat) :=
  bill c (width w k) (wide w k) + 32*(idxWidth k*e)

def bound (N : Nat) := 32768*(N+1)^3

theorem majorant {c e : Nat} (b : w ≤ N) (l : k ≤ N)
    (u : c ≤ redBound N+(startCost N+(startCost N+arithmetic N N)))
    (d : e ≤ volume N) : amount w k c e ≤ bound N := by
  have z := bill_mono u (show width w k ≤ width N N by unfold width; omega)
    (show wide w k ≤ wide N N by unfold wide; omega)
  have r := Nat.le_trans (Nat.mul_le_mul (show idxWidth k ≤ idxWidth N by
    have := log_le l; unfold idxWidth; omega) d) (visits N)
  refine Nat.le_trans (Nat.add_le_add z (Nat.mul_le_mul_left 32 r)) ?_
  unfold bill wide width arithmetic startCost redBound bound
  grind

theorem bound_mono (l : w ≤ N) : bound w ≤ bound N :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ l) _)

def runPacked (m : Mode) (x : Int) (y : Nat) (hy : 0 < y) : Counted.Receipt :=
  let r := Jump.cached m x y hy
  let w := lengthIn x y
  {r with price := amount w (places r.ticket.path) r.ticket.cells (r.events - Fast.extra w)}

theorem same (m : Mode) (x : Int) (hy : 0 < y) :
    let r := Jump.cached m x y hy
    let z := runPacked m x y hy
    z.ticket = r.ticket ∧ z.accepted = r.accepted ∧ z.events = r.events :=
  ⟨rfl,rfl,rfl⟩

theorem price (m : Mode) (x : Int) (hy : 0 < y) :
    let t := mkRat x y
    let w := lengthIn x y
    let r := runPacked m x y hy
    r.ticket.Is (desired m t) ∧
    (r.accepted = true ↔ desired m t = t) ∧
    r.price ≤ bound (size m t w) := by
  intro t w r
  unfold t
  rw [← (parse_ok x hy).1]
  obtain ⟨a,v,s⟩ := Fast.spec m (parse_ok x hy).2.1
  obtain ⟨l,c⟩ := Jump.event_bound (parse_ok x hy).2.1 v s
  have b := size_le m (parse x y hy).1 w
  simp only [r,runPacked,Jump.cached,Jump.choice_eq,Jump.report,Nat.add_sub_cancel_left]
  refine ⟨a,Ticket.correct a, majorant b l ?_ c⟩
  exact Nat.add_le_add (Nat.le_trans (parse_ok x hy).2.2 (red_mono b))
    (Nat.add_le_add (start_mono b) (Nat.le_trans v.1
      (Nat.add_le_add (start_mono b) (arith_mono b))))
theorem algorithms (x : Int) (hy : 0 < y) :
    let t := mkRat x y
    let w := lengthIn x y
    let a := fun m => runPacked m x y hy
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
end ENX.Scan.Flat.Packed
