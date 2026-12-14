import Results.SinglePass
import Results.CarryCost
/-! Refine the existing bit bill without changing any operation or price. -/
namespace ENX.Scan.Flat
open ENX.Binary
variable {x : Int} {y w k N i n : Nat} {t : Rat} {a : Ticket} {s : Bool}

def quartic (k : Nat) := 3*((rows k+1)*square k) + (rows k+1) + rows k*(rows k+1)

theorem visits_quartic (lo : ¬ meets s t (n:Rat)) (hi : meets s t ((n:Rat)+1))
    (nk : n < k) (le : i ≤ k) :
    visits s t.den n (seed t n) i ≤ quartic k := by
  have c := cost_square lo hi nk le
  have l := (resources lo hi nk le).2.1
  have h := Nat.le_trans (reads_le lo hi nk le) (Nat.mul_le_mul_left 3
    (Nat.mul_le_mul_left _ c))
  simp only [visits,writes_eq,quartic]
  exact Nat.add_le_add (Nat.add_le_add h (Nat.le_trans (probes_le ..) (Nat.succ_le_succ l)))
    (Nat.mul_le_mul l (Nat.succ_le_succ l))

def quintic (N : Nat) :=
  bill (redBound N + (startCost N + arithmetic N N)) (width N N)
    (square N + quartic N)

theorem trace_quartic (h : Trace t w N a) :
    places a.path ≤ N ∧ passes t a.path ≤ square N + quartic N := by
  cases e : a.path with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some v =>
    obtain ⟨s,j⟩ := v
    obtain ⟨l,b,u,r⟩ := h.2 s j e
    have m := Nat.lt_of_lt_of_le b l
    exact ⟨l,Nat.add_le_add (cost_square u r m l) (visits_quartic u r m l)⟩

theorem bit_quintic (m : Mode) (x : Int) (hy : 0 < y) :
    let t := mkRat x y
    let w := lengthIn x y
    bitCost t w (query m x y hy) ≤ quintic (size m t w) := by
  intro t w
  unfold t
  rw [← (parse_ok x hy).1]
  have h := (ask_spec m (parse_ok x hy).2.1).2
  obtain ⟨l,c⟩ := trace_quartic h
  have b := size_le m (parse x y hy).1 w
  exact bill_mono (Nat.add_le_add (Nat.le_trans (parse_ok x hy).2.2 (red_mono b))
    (Nat.le_trans h.1 (Nat.add_le_add (start_mono b) (arith_mono b))))
    (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add b l)))) c


theorem degree_five (n : Nat) : quintic n =
    896*n^5 + 2688*n^4 + 4256*n^3 + 4752*n^2 + 3200*n + 896 := by
  unfold quintic bill arithmetic redBound startCost width quartic rows square
  grind

theorem quintic_mono (l : w ≤ N) : quintic w ≤ quintic N := by
  rw [degree_five,degree_five]
  repeat' apply Nat.add_le_add
  all_goals first
    | exact Nat.le_refl _
    | exact Nat.mul_le_mul_left _ l
    | exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)

open Pilot Pilot.Digit

/-- Functional correctness and input or input-plus-output bounds in
the stated bit model. y need not be coprime to x. -/
theorem binary_quintic (x : Int) (hy : 0 < y) :
    let t := mkRat x y
    let w := lengthIn x y
    let work := fun m => bitCost t w (query m x y hy)
    ((accepts x y hy = true ↔ ENX.F t) ∧ work .membership ≤ quintic w) ∧
    (∃ z, (query .weak x y hy).Is z ∧ ENX.F z ∧ t ≤ z ∧
      (∀ u, ENX.F u → t ≤ u → z ≤ u) ∧
      (Dyadic t → work .weak ≤ quintic w) ∧
      work .weak ≤ quintic (w + lengthIn z.num z.den)) ∧
    (∃ z, (query .strict x y hy).Is z ∧ ENX.F z ∧ t < z ∧
      (∀ u, ENX.F u → t < u → z ≤ u) ∧
      work .strict ≤ quintic (w + lengthIn z.num z.den)) := by
  intro t w work
  obtain ⟨_,⟨a,b,c⟩,d,e,f⟩ := flat_algorithms t
  have weakB : work .weak ≤ quintic (size .weak t w) := bit_quintic .weak x hy
  have strictB : work .strict ≤ quintic (size .strict t w) := bit_quintic .strict x hy
  refine ⟨⟨(all_queries x hy).1,bit_quintic .membership x hy⟩,
    ⟨ceiling t,query_eq .weak x hy,a,b,c,?_,Nat.le_trans weakB (quintic_mono ?_)⟩,
    ⟨next t,query_eq .strict x hy,d,e,f,Nat.le_trans strictB (quintic_mono ?_)⟩⟩
  · intro h
    simpa only [size,ite_eq_left (den_power h)] using weakB
  · simp only [size,lengthIn]; split <;> omega
  · simp only [size,lengthIn]; omega
end ENX.Scan.Flat


namespace ENX.Scan.Flat.Counted
open Pilot.Digit
variable {y : Nat}
theorem algorithms_quintic (x : Int) (hy : 0 < y) :
    let t := mkRat x y
    let w := lengthIn x y
    let a := fun m => execute m x y hy
    (((a .membership).accepted = true ↔ ENX.F t) ∧ (a .membership).price ≤ quintic w) ∧
    (∃ z, (a .weak).ticket.Is z ∧ ENX.F z ∧ t ≤ z ∧
      (∀ u, ENX.F u → t ≤ u → z ≤ u) ∧
      (Dyadic t → (a .weak).price ≤ quintic w) ∧
      (a .weak).price ≤ quintic (w + lengthIn z.num z.den)) ∧
    (∃ z, (a .strict).ticket.Is z ∧ ENX.F z ∧ t < z ∧
      (∀ u, ENX.F u → t < u → z ≤ u) ∧
      (a .strict).price ≤ quintic (w + lengthIn z.num z.den)) := by
  simp only [execute_eq]
  exact binary_quintic x hy
end ENX.Scan.Flat.Counted
