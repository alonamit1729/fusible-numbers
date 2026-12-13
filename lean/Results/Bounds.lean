import Results.Cursor

/-! Bounds on search depth and on the work in the record operations.
No model of the bit cost of Lean arithmetic is assumed. -/
namespace ENX.Scan
open Pilot Pilot.Digit

variable {t y : Rat} {k n : Nat} {r : R}

theorem precision_le (m : OnMesh t k) : t.den.log2 ≤ k := by
  have e := den_power (show Dyadic t from ⟨k,m⟩)
  have h : t.den ∣ 2^k := by
    obtain ⟨z,eq⟩ := m
    rw [cast_bit] at eq
    rw [eq,Rat.den_mkRat,ite_eq_right (Nat.ne_of_gt (Nat.two_pow_pos k))]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    (show 2^t.den.log2 ∣ 2^k by rwa [← e])

theorem stop_iff (w : Window true t k r) :
    r.state = none ↔ (strict t).den.log2 ≤ k := by
  constructor
  · intro e
    have eq := (strict_ok t).unique (w.exhausted e)
    rw [eq]
    exact precision_le (((w.good.info w.pos).mesh _).mpr w.last)
  · intro le
    have b := strict_ok t
    exact (w.strict b ((den_mesh (den_power (model_dyadic b.1))).finer le)).2

/-- Initialization cost is bounded by the size of the *answer*. -/
theorem top_le_output (ht : 0 ≤ t) : t.floor.toNat+1 ≤ (strict t).den.log2 := by
  let n := t.floor.toNat
  let y := strict t
  let d := y.den.log2
  have b : Best true t y := strict_ok t
  obtain ⟨lo,hi⟩ := unit_floor ht
  have gt : t < y := b.2.1
  have ny : (n:Rat) < y := by change (n:Rat) ≤ t at lo; grind only
  have u : y ≤ (n:Rat)+1 := b.2.2 _ (by simpa using integer_model (n+1)) hi
  have my : OnMesh y d := den_mesh (den_power (model_dyadic b.1))
  have w := (scan_ok (s:=true) (n:=n) (t:=t) (Rat.not_lt.mpr lo) hi d).1
  obtain ⟨eq,e⟩ := w.strict b my
  have p := (w.good.info w.pos).pred e
  rw [eq] at p
  have bd := bit_mono w.last
  obtain ⟨i,g⟩ := gap_exists (integer_model n)
  obtain ⟨j,f⟩ := gap_exists (integer_model 0)
  have ij := f.later g (Nat.zero_le _)
  change n+1 ≤ d
  by_cases small : d ≤ n
  · have low := (my.sub (nat_mesh n d)).minimal (by grind only)
    have half := bit_twice d
    have lt := bit_lt (show d+1 < i+2 by omega)
    have pos := bit_pos (d+1)
    have mz := g.grid ((my.finer (show d ≤ d+1 by omega)).sub
      (OnMesh.bit_self (d+1)) |>.finer (show d+1 ≤ i+2 by omega))
      (by grind only) (by grind only)
    have := p.2.2 _ mz (by grind only)
    grind only
  · omega

/-- Count visits to records, including the terminal visit. -/
def visits (r : R) : Nat → Nat
  | 0 => 1
  | j+1 => if r.last = j+1 then visits r.parent j + 1 else 1

theorem visits_le (j : Nat) (r : R) : visits r j ≤ j+1 := by
  induction j generalizing r with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [visits]
    split
    · exact Nat.succ_le_succ (ih _)
    · omega

/-- Charge one for each append invocation with positive fuel and
one for each carry visit. No charge for the arithmetic in step. -/
def work : Nat → R → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, r, j =>
    match r.state with
    | none => 1
    | some a =>
      if a.top = 0 then 1 else
      let extra := if a.state.isSome then 0 else visits a a.last
      1 + extra + (match (request a j r.shift).2 with
        | .done _ => 0
        | .ask p d => work fuel p d)

theorem work_le (fuel : Nat) (g : Good r) (h : 0 < r.top) (lt : r.last < k) :
    work fuel r k ≤ fuel * (k+1) := by
  induction fuel generalizing r k with
  | zero => simp [work]
  | succ fuel ih =>
    rw [work,Nat.succ_mul]
    cases e : r.state with
    | none => simp; omega
    | some a =>
      simp only
      split
      next => omega
      next nz =>
        obtain ⟨_,ck,m⟩ := (g.info h).live a e
        have ga := g.state e
        have ha : 0 < a.top := by omega
        have l := ((ga.info ha).mesh _).mp m
        have u := visits_le a.last a
        obtain ⟨y,_,spec,_⟩ := request_ok ga ha ck lt m
        cases q : (request a k r.shift).2 with
        | done => simp only; split <;> omega
        | ask p d =>
          rw [q] at spec
          obtain ⟨gp,hp,_,pd,dk,_⟩ := spec
          have b : work fuel p d ≤ fuel * (k+1) := Nat.le_trans (ih gp hp pd) (Nat.mul_le_mul_left fuel (Nat.succ_le_succ dk))
          simp only
          split <;> omega


/-- Prefix work includes n+1 initial records and one decision per place.
This is the unrolled scan even if the state is already exhausted. -/
def budget (s : Bool) (t : Rat) (n : Nat) : Nat → Nat
  | 0 => n+1
  | k+1 =>
    let r := scan s t n k
    budget s t n k + (1 + if meets s t (r.x-bit (k+1)) then work r.top r (k+1) else 0)

theorem budget_le {s : Bool} (lo : ¬ meets s t (n:Rat))
    (hi : meets s t ((n:Rat)+1)) (k : Nat) :
    budget s t n k ≤ n+1 + k * (1 + (n+1)*(k+1)) := by
  induction k with
  | zero => simp [budget]
  | succ k ih =>
    obtain ⟨w,u⟩ := scan_ok lo hi k
    have cost := work_le (k:=k+1) w.good w.pos (Nat.lt_succ_of_le w.last) (fuel := (scan s t n k).top)
    have bd := Nat.le_trans cost (Nat.mul_le_mul_right (k+1+1) u)
    have prev := Nat.le_trans ih (Nat.add_le_add_left (Nat.mul_le_mul_left k
      (Nat.add_le_add_left (Nat.mul_le_mul_left (n+1) (Nat.le_succ (k+1))) 1)) (n+1))
    rw [budget,Nat.succ_mul k,Nat.add_assoc (n+1) _ _ |>.symm]
    apply Nat.add_le_add prev
    split <;> omega

def cubic (k : Nat) := k + k*(1+k*(k+1))

theorem budget_small {s : Bool} (lo : ¬ meets s t (n:Rat))
    (hi : meets s t ((n:Rat)+1)) (small : n < k) :
    budget s t n k ≤ cubic k :=
  Nat.le_trans (budget_le lo hi k)
    (Nat.add_le_add small (Nat.mul_le_mul_left k
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ small) 1)))

theorem strict_budget (ht : 0 ≤ t) :
    let k := (strict t).den.log2
    let n := t.floor.toNat
    budget true t n k ≤ cubic k ∧
      ∀ j, (scan true t n j).state = none ↔ k ≤ j := by
  have lo : ¬ meets true t (t.floor.toNat:Rat) := Rat.not_lt.mpr (unit_floor ht).1
  have hi : meets true t ((t.floor.toNat:Rat)+1) := (unit_floor ht).2
  exact ⟨budget_small lo hi (top_le_output ht),fun j => stop_iff (scan_ok lo hi j).1⟩

def weakWork (t : Rat) (k : Nat) :=
  if t < 0 then 0 else
    let n := t.floor.toNat
    if t = (n:Rat) ∨ k ≤ n then 0 else budget false t n k

theorem weak_budget (t : Rat) (k : Nat) : weakWork t k ≤ cubic k := by
  unfold weakWork
  split
  next => omega
  next h =>
    dsimp only
    split
    next => omega
    next l =>
      obtain ⟨u,v⟩ := unit_floor (Rat.not_lt.mp h)
      obtain ⟨ne,lt⟩ := not_or.mp l
      exact budget_small (s:=false) (t:=t) (n:=t.floor.toNat)
        (show ¬ t ≤ (t.floor.toNat:Rat) by grind only) (Rat.le_of_lt v) (by omega)
end ENX.Scan

