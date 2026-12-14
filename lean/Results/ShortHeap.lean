import Results.Quintic
import Results.Saturation

/-! Full meshes constrain strict scans as well as permitting a faster grid test. -/
namespace ENX.Scan.Flat
open Pilot Pilot.Digit ENX.Binary
variable {t : Rat} {i k n w N : Nat} {s : Bool} {a : Ticket}

theorem strict_hole (ht : 0 ≤ t) :
    let d := (strict t).den.log2
    t.floor.toNat < Mesh.start (d+1) := by
  let n := t.floor.toNat
  let y := strict t
  let d := y.den.log2
  have b : Best true t y := strict_ok t
  obtain ⟨lo,hi⟩ := unit_floor ht
  have gt : t < y := b.2.1
  have ny : (n:Rat) < y := by change (n:Rat) ≤ t at lo; grind only
  have my : OnMesh y d := den_mesh (den_power (model_dyadic b.1))
  have v := (scan_ok (s:=true) (n:=n) (t:=t) (Rat.not_lt.mpr lo) hi d).1
  obtain ⟨eq,e⟩ := v.strict b my
  have p := (v.good.info v.pos).pred e
  rw [eq] at p
  have bd := bit_mono v.last
  have low := (my.sub (nat_mesh n d)).minimal (by grind only)
  have half := bit_twice d
  have pos := bit_pos (d+1)
  change n < Mesh.start (d+1)
  apply Nat.lt_of_not_le
  intro h
  have mz := (model_tree _).mpr ((Mesh.exact_tail (d+1) n).1.mp h _
    ((my.finer (Nat.le_succ d)).sub (OnMesh.bit_self _)) (by grind only))
  have := p.2.2 _ mz (by grind only)
  grind only

theorem strict_log (ht : 0 ≤ t) :
    t.floor.toNat < ((next t).den.log2+1).log2 := by
  rw [next_eq]
  exact Nat.lt_of_lt_of_le (strict_hole ht) (Mesh.start_le _)

def cap (k : Nat) := (k+1)*(k+1).log2

theorem short_rows (lo : ¬ meets s t (n:Rat)) (hi : meets s t ((n:Rat)+1))
    (nk : n < k) (l : n < (k+1).log2) (le : i ≤ k) :
    (run s t.den n (seed t n) i).rows.length ≤ cap k :=
  Nat.le_trans (run_ok lo hi nk le).2 (Nat.mul_le_mul (Nat.succ_le_succ le) l)

theorem short_reads (lo : ¬ meets s t (n:Rat)) (hi : meets s t ((n:Rat)+1))
    (nk : n < k) (l : n < (k+1).log2) (le : i ≤ k) :
    reads s t.den n (seed t n) i ≤
      3*((cap k+1)*cost s t.den n (seed t n) i) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h := short_rows lo hi nk l (show j ≤ k by omega)
    rw [reads,cost,Nat.mul_add,Nat.mul_add 3]
    exact Nat.add_le_add (ih (by omega)) (Nat.le_trans (stepReads_le ..)
      (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ (Nat.succ_le_succ h))))

def traffic (k : Nat) := 3*((cap k+1)*square k)+(cap k+1)+cap k*(cap k+1)

theorem short_visits (lo : ¬ meets s t (n:Rat)) (hi : meets s t ((n:Rat)+1))
    (nk : n < k) (l : n < (k+1).log2) (le : i ≤ k) :
    visits s t.den n (seed t n) i ≤ traffic k := by
  have c := cost_square lo hi nk le
  have b := short_rows lo hi nk l le
  have h := Nat.le_trans (short_reads lo hi nk l le) (Nat.mul_le_mul_left 3
    (Nat.mul_le_mul_left _ c))
  simp only [visits,writes_eq,traffic]
  exact Nat.add_le_add (Nat.add_le_add h (Nat.le_trans (probes_le ..) (Nat.succ_le_succ b)))
    (Nat.mul_le_mul b (Nat.succ_le_succ b))

def Small (t : Rat) (a : Ticket) :=
  ∀ s j, a.path = some (s,j) → t.floor.toNat < (j+1).log2

theorem log_le {j k : Nat} (l : j ≤ k) : (j+1).log2 ≤ (k+1).log2 :=
  Nat.le_of_lt_succ ((Nat.log2_lt (Nat.succ_ne_zero j)).mpr
    (Nat.lt_of_le_of_lt (Nat.succ_le_succ l) Nat.lt_log2_self))

theorem short_trace (h : Trace t w N a) (u : Small t a) :
    places a.path ≤ N ∧ passes t a.path ≤ square N + traffic N := by
  cases e : a.path with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some v =>
    obtain ⟨s,j⟩ := v
    obtain ⟨l,b,p,r⟩ := h.2 s j e
    have m := Nat.lt_of_lt_of_le b l
    have d := Nat.lt_of_lt_of_le (u s j e) (log_le l)
    exact ⟨l,Nat.add_le_add (cost_square p r m l) (short_visits p r m d l)⟩

end ENX.Scan.Flat
