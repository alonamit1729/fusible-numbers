import Results.LogFloor
import Results.Exponent
/-! Fixing the integer part bound B removes the iterated logarithm loss.
We keep the actual list charges and allow unreduced numerator pairs. -/
namespace ENX.Scan.Flat.Quick.Compact
open Pilot.Digit ENX.Binary
open Jump (tariff tariff_mono walk first tick tick_cost data cursor_eq
  Result solve report solve_eq events)
variable {t : Rat} {w j y : Nat}

variable {B : Nat}

theorem rows_le {n i k : Nat} {s : Bool}
    (lo : ¬ meets s t (n:Rat)) (hi : meets s t ((n:Rat)+1))
    (nk : n < k) (l : n < B) (le : i ≤ k) :
    (Flat.run s t.den n (seed t n) i).rows.length ≤ (k+1)*B :=
  Nat.le_trans (run_ok lo hi nk le).2 (Nat.mul_le_mul (Nat.succ_le_succ le) l)

theorem walk_cost {s : Bool} {N : Nat} (h : Input t w) (p : 0 ≤ t) (lo : ¬ meets s t (t.floor.toNat:Rat))
    (hi : meets s t ((t.floor.toNat:Rat)+1)) (lt : t.floor.toNat < N)
    (l : t.floor.toNat < B) (le : j ≤ N) :
    (walk s w t.num.toNat t.den j).ticks ≤ (j+1)*tariff ((N+1)*B) B := by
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

def scale (n : Nat) := (n+1)^2*((n+1).log2+1)

theorem estimate {k c e N : Nat} (u : w ≤ N) (v : k ≤ N)
    (a : c ≤ Stein.cost w + (startCost w + (startCost w + work w k)))
    (b : e ≤ (k+1)*tariff ((k+1)*B) B) :
    charge w k c e ≤ (49152+2048*(B+1)^2)*scale N := by
  have z : bill c (width w k) (wide w k) ≤ 49152*scale N := by
    refine Nat.le_trans (bill_mono a (Nat.le_refl _) (Nat.le_refl _))
      (Nat.le_trans (quadratic w k) ?_)
    have d : w+k+2 ≤ 2*(N+1) := by omega
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d 2)) ?_
    unfold scale
    generalize (N+1).log2 = L
    grind
  rw [Nat.add_mul]
  apply Nat.add_le_add z
  have g : idxWidth k ≤ idxWidth N :=
    Nat.mul_le_mul_left 2 (Nat.succ_le_succ (log_le v))
  have p := Nat.mul_le_mul (Nat.succ_le_succ v)
    (tariff_mono (Nat.mul_le_mul_right B (Nat.succ_le_succ v)) (Nat.le_refl B))
  refine Nat.le_trans (Nat.mul_le_mul_left 32 (Nat.mul_le_mul g (Nat.le_trans b p))) ?_
  unfold tariff idxWidth scale
  generalize (N+1).log2 = L
  grind

theorem upper (m : Mode) (x : Int) (hy : 0 < y) {N : Nat}
    (small : (mkRat x y).floor.toNat < B) (budget : Packed.budget m x y ≤ N) :
    (Quick.run m x y hy).price ≤ (49152+2048*(B+1)^2)*scale N := by
  obtain ⟨eq,h,red⟩ := read_ok x hy
  have lim := Nat.le_trans (fits m x y) budget
  rw [← eq] at small lim
  have tr := (Star.spec m h).2.1
  have hc := cert m h
  simp only [Quick.run,hc.path,hc.count]
  refine estimate (Nat.le_trans (size_le ..) lim)
    (Nat.le_trans (local_events h tr (Star.spec m h).2.2).1 lim)
    (Nat.add_le_add red (Nat.add_le_add (Nat.le_refl _) hc.budget)) ?_
  cases e : (Star.ticket m _ _ h).path with
  | none => exact Nat.zero_le _
  | some v =>
    obtain ⟨s,k⟩ := v
    obtain ⟨_,a,l,r⟩ := tr.2 s k e
    have p : 0 ≤ (readPair x y hy).1 := by
      have z : (0:Rat) ≤ (readPair x y hy).1.floor.toNat := Rat.natCast_nonneg
      cases s <;> simp [meets] at l <;> grind only
    exact walk_cost h p l r a small (Nat.le_refl k)

/-- Sharp order on each fixed range with at least two units.
One reduced fusible point witnesses all three lower bounds.
The upper bounds allow arbitrary, even unreduced, input pairs. -/
theorem sharp (B N : Nat) (b : 2 ≤ B) (l : 48 ≤ N) :
    (∀ m x y (hy : 0 < y), (mkRat x y).floor.toNat < B →
      Packed.budget m x y ≤ N →
      (Quick.run m x y hy).price ≤ (49152+2048*(B+1)^2)*scale N) ∧
    (∃ t : Rat, 1 < t ∧ t < 2 ∧ t.floor.toNat < B ∧ ENX.F t ∧
      ∀ m : Mode, Packed.budget m t.num t.den ≤ N ∧
        scale N ≤ (Quick.run m t.num t.den t.den_pos).price) := by
  obtain ⟨t,p,q,h,d⟩ := superquadratic N l
  exact ⟨fun m x _ hy => upper m x hy,
    t,p,q,by rw [second_floor p q]; omega,h,d⟩

end ENX.Scan.Flat.Quick.Compact
