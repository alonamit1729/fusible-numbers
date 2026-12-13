import Results.BinaryInput
/-! Section 15. A bit cost model for a sequential list implementation.
The trace is an observer, not a request to repeat the scan. One cell
is one application of the constant-size full subtractor. Charge 16 bit
steps per cell (including its local bit plumbing), 32 whole word passes
per control event or row visit, and 32 W² for conversions, counters,
and input/output tests. W is a uniform upper bound on the lengths
in this run. It need not be known before the run. This is a defined
model, not an instruction count for compiled Lean. -/

namespace ENX.Scan.Flat
open ENX.Binary

variable {x : Int} {y w k N i : Nat} {t : Rat} {a : Ticket}

def passes (t : Rat) : Option (Bool × Nat) → Nat
  | none => 0
  | some (s,j) =>
    let n := t.floor.toNat
    let d := seed t n
    cost s t.den n d j + visits s t.den n d j

def places : Option (Bool × Nat) → Nat
  | none => 0
  | some (_,j) => j

def width (w k : Nat) := 2*(w+k+2)

def bill (cells W events : Nat) := 16*cells + 32*W*(W+events+1)

def bitCost (t : Rat) (w : Nat) (a : Ticket) :=
  bill a.cells (width w (places a.path)) (passes t a.path)

def polynomial (N : Nat) :=
  bill (redBound N + (startCost N + arithmetic N N)) (width N N)
    (cubic N + listBound N)

theorem red_mono (l : w ≤ N) : redBound w ≤ redBound N :=
  Nat.mul_le_mul (by omega) (Nat.mul_le_mul l (by omega))

theorem start_mono (l : w ≤ N) : startCost w ≤ startCost N :=
  Nat.add_le_add (Nat.mul_le_mul l (by omega)) l

theorem arith_mono (l : w ≤ N) : arithmetic w N ≤ arithmetic N N :=
  Nat.add_le_add (Nat.add_le_add (start_mono l) (Nat.mul_le_mul_left N (by omega)))
    (red_mono (by omega))

theorem bill_mono {c e d v z : Nat} (l : c ≤ d) (g : w ≤ v) (b : e ≤ z) :
    bill c w e ≤ bill d v z :=
  Nat.add_le_add (Nat.mul_le_mul_left _ l)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ g) (by omega))

theorem trace_bound (h : Trace t w N a) :
    places a.path ≤ N ∧ passes t a.path ≤ cubic N + listBound N := by
  cases e : a.path with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some v =>
    obtain ⟨s,j⟩ := v
    obtain ⟨l,b,u,r⟩ := h.2 s j e
    have m := Nat.lt_of_lt_of_le b l
    exact ⟨l,Nat.add_le_add (resources u r m l).2.2.2.2.2 (visits_le u r m l)⟩

theorem width_ok (h : Input t w) (r : Trace t w N a) {s : Bool}
    (e : a.path = some (s,k)) (l : i ≤ k) :
    let b := currentRow s t i
    let W := width w k
    idxWidth k ≤ W ∧ b.ptr+1 < 2^idxWidth k ∧ b.rows.length+1 < 2^idxWidth k ∧
    2*b.rem < 2^W ∧ 2*b.num < 2^W ∧ 2^i < 2^W ∧
    ∀ m, m ≤ b.rows.length →
      let d := read b.rows m
      let v := 2^idxWidth k
      d.top+1 < v ∧ d.last+1 < v ∧ d.shift+1 < v ∧ d.parent+1 < v ∧
        ∀ z, d.state = some z → z+1 < v := by
  obtain ⟨_,p,q,u⟩ := r.2 s k e
  obtain ⟨safe,sz,ptr,rem,num,_⟩ := resources q u p l
  have d := addr_lt k
  have g := Nat.log2_le_self (k+1)
  have f : 2^(w+1) ≤ 2^width w k :=
    Nat.pow_le_pow_right (by decide) (by unfold width; omega)
  have j : 2^(2*k+1) ≤ 2^width w k :=
    Nat.pow_le_pow_right (by decide) (by unfold width; omega)
  rw [Nat.pow_succ] at f j
  have := h.y
  unfold rows at d
  simp only [currentRow]
  exact ⟨by unfold idxWidth width; omega,by omega,by omega,by omega,by omega,
    Nat.pow_lt_pow_right (by decide) (by unfold width; omega),fun _ l => row_bits safe sz l⟩

theorem size_le (m : Mode) (t : Rat) (w : Nat) : w ≤ size m t w := by
  cases m <;> simp [size] <;> split <;> omega

theorem bit_bound (m : Mode) (x : Int) (hy : 0 < y) :
    let t := mkRat x y
    let w := lengthIn x y
    bitCost t w (query m x y hy) ≤ polynomial (size m t w) := by
  intro t w
  unfold t
  rw [← (parse_ok x hy).1]
  have h := (ask_spec m (parse_ok x hy).2.1).2
  obtain ⟨l,c⟩ := trace_bound h
  have b := size_le m (parse x y hy).1 w
  exact bill_mono (Nat.add_le_add (Nat.le_trans (parse_ok x hy).2.2 (red_mono b))
    (Nat.le_trans h.1 (Nat.add_le_add (start_mono b) (arith_mono b))))
    (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add b l)))) c


theorem degree_six (n : Nat) : polynomial n =
    384*n^6 + 1280*n^5 + 2816*n^4 + 3872*n^3 + 4240*n^2 + 3200*n + 896 := by
  unfold polynomial bill arithmetic redBound startCost width listBound rows cubic
  grind

theorem poly_mono (l : w ≤ N) : polynomial w ≤ polynomial N := by
  rw [degree_six,degree_six]
  repeat' apply Nat.add_le_add
  all_goals first
    | exact Nat.le_refl _
    | exact Nat.mul_le_mul_left _ l
    | exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)

open Pilot Pilot.Digit

/-- Functional correctness and input or input-plus-output bounds in
the stated bit model. y need not be coprime to x. -/
theorem binary_algorithms (x : Int) (hy : 0 < y) :
    let t := mkRat x y
    let w := lengthIn x y
    let work := fun m => bitCost t w (query m x y hy)
    ((accepts x y hy = true ↔ ENX.F t) ∧ work .membership ≤ polynomial w) ∧
    (∃ z, (query .weak x y hy).Is z ∧ ENX.F z ∧ t ≤ z ∧
      (∀ u, ENX.F u → t ≤ u → z ≤ u) ∧
      (Dyadic t → work .weak ≤ polynomial w) ∧
      work .weak ≤ polynomial (w + lengthIn z.num z.den)) ∧
    (∃ z, (query .strict x y hy).Is z ∧ ENX.F z ∧ t < z ∧
      (∀ u, ENX.F u → t < u → z ≤ u) ∧
      work .strict ≤ polynomial (w + lengthIn z.num z.den)) := by
  intro t w work
  obtain ⟨_,⟨a,b,c⟩,d,e,f⟩ := flat_algorithms t
  have weakB : work .weak ≤ polynomial (size .weak t w) := bit_bound .weak x hy
  have strictB : work .strict ≤ polynomial (size .strict t w) := bit_bound .strict x hy
  refine ⟨⟨(all_queries x hy).1,bit_bound .membership x hy⟩,
    ⟨ceiling t,query_eq .weak x hy,a,b,c,?_,Nat.le_trans weakB (poly_mono ?_)⟩,
    ⟨next t,query_eq .strict x hy,d,e,f,Nat.le_trans strictB (poly_mono ?_)⟩⟩
  · intro h
    simpa only [size,ite_eq_left (den_power h)] using weakB
  · simp only [size,lengthIn]; split <;> omega
  · simp only [size,lengthIn]; omega
end ENX.Scan.Flat

