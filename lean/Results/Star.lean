import Results.Precheck
namespace ENX.Scan.Flat.Star
open Pilot.Digit ENX.Binary
open Jump (tariff tariff_mono walk first tick tick_cost data cursor_eq
  Result solve report solve_eq events)
variable {t : Rat} {w j y : Nat}

def room (N : Nat) := (N+1)*limit N
def volume (N : Nat) := (N+1)*tariff (room N) (limit N)

theorem rows_le {n i k : Nat} {s : Bool}
    (lo : ¬ meets s t (n:Rat)) (hi : meets s t ((n:Rat)+1))
    (nk : n < k) (l : n < limit k) (le : i ≤ k) :
    (run s t.den n (seed t n) i).rows.length ≤ room k :=
  Nat.le_trans (run_ok lo hi nk le).2 (Nat.mul_le_mul (Nat.succ_le_succ le) l)

theorem walk_cost {s : Bool} {N : Nat} (h : Input t w) (p : 0 ≤ t) (lo : ¬ meets s t (t.floor.toNat:Rat))
    (hi : meets s t ((t.floor.toNat:Rat)+1)) (lt : t.floor.toNat < N)
    (l : t.floor.toNat < limit N) (le : j ≤ N) :
    (walk s w t.num.toNat t.den j).ticks ≤ (j+1)*tariff (room N) (limit N) := by
  induction j with
  | zero =>
    simp only [walk,first,h.start p,Nat.zero_add,Nat.one_mul]
    exact tariff_mono (Nat.zero_le _) l
  | succ j ih =>
    have lj : j ≤ N := by omega
    have ref := (run_ok lo hi lt lj).1.ref
    rw [(divide_ok lo hi j).eq] at ref
    have b := (scan_ok lo hi j).2
    rw [walk,tick_cost,Nat.succ_mul (j+1)]
    refine Nat.add_le_add (ih lj) ?_
    let a := walk s w t.num.toNat t.den j
    change tariff (data a).1.rows.length (read (data a).1.rows (data a).1.ptr).top ≤ _
    unfold a
    rw [cursor_eq h p lo hi j,currentRow,ref.fields.1]
    exact tariff_mono (rows_le lo hi lt l lj) (Nat.le_trans b l)

open Fast (immediate)

/-- Sixteen word events per available round, including framing. -/
def extra (w : Nat) := 16*(w+1)

theorem precheck_budget (h : Input t w) :
    16*(Mesh.depth t.den.log2+1) ≤ extra w := by
  have u := (Nat.log2_lt (Nat.ne_of_gt t.den_pos)).mpr h.y
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (Nat.le_trans (Mesh.depth_le _) (Nat.le_of_lt u)))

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

def bound (N : Nat) := 8192*(N+1)^3*(limit N+1)^2

theorem bound_mono (l : w ≤ N) : bound w ≤ bound N :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ l) _))
    (Nat.pow_le_pow_left (Nat.succ_le_succ (limit_mono l)) _)

theorem majorant (N : Nat) :
    bill (redBound N+(startCost N+(startCost N+arithmetic N N))) (width N N)
      (extra N+volume N) ≤ bound N := by
  unfold bill width redBound startCost extra volume tariff room bound
  unfold arithmetic startCost redBound
  generalize limit N = L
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
    have d := Nat.lt_of_lt_of_le (u s j e) (limit_mono l)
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
    (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.succ_le_succ b)) c)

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
end ENX.Scan.Flat.Star
