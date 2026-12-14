import Results.Separation

/-! A long suffix of ones forces many stored rows and hence large
reserved list costs. We use the actual scan path in all three modes. -/
namespace ENX.Scan.Flat.Quick
open Pilot Pilot.Digit
variable {t a z : Rat} {s : Bool} {i j n w k : Nat}

-- At place i the old prefix is on the i-grid. It is above a, so it
-- exceeds a by at least one grid step. The closer admissible point z
-- rules out early exhaustion.
theorem grow (lo : ¬ meets s t (n:Rat)) (hi : meets s t ((n:Rat)+1))
    (mesh : OnMesh a i) (l : a < t) (u : t < z) (mz : Model z)
    (b : z ≤ a+bit (i+1)) :
    let f := Flat.run s t.den n (seed t n)
    (f i).rows.length < (f (i+1)).rows.length := by
  let K := n+i+1
  have tr := (run_ok lo hi (show n < K by unfold K; omega)
    (show i ≤ K by unfold K; omega)).1
  have d := divide_ok lo hi i
  have ref := tr.ref
  rw [d.eq] at ref
  obtain ⟨v,top⟩ := scan_ok lo hi i
  have x : t ≤ (scan s t n i).x := by
    have r := v.upper
    cases s <;> simp [meets] at r <;> grind only
  have gap := ((((v.good.info v.pos).mesh i).mpr v.last).sub mesh).minimal (by grind only)
  have h := bit_twice i
  have y := bit_pos (i+1)
  have live : (scan s t n i).state ≠ none := by
    intro e
    have q := (v.exhausted e).2.2 z mz (by cases s <;> simp [meets] <;> grind only)
    grind only
  have take := ((d.live live).test t.den_pos s).mpr (by
    cases s <;> simp [meets] <;> grind only)
  obtain ⟨r,e,_⟩ := append_ok _ _ _ v.good v.pos (Nat.le_refl _) (Nat.lt_succ_of_le v.last) live
  obtain ⟨G,b',q,_⟩ := add_ok _ (Nat.le_trans top (show n+1 ≤ K by unfold K; omega)) tr.safe ref v.good v.pos (Nat.le_refl _)
    (Nat.lt_succ_of_le v.last) (show i+1 ≤ K by unfold K; omega) e
  let A := Flat.run s t.den n (seed t n) i
  have alloc := allocation A.rows (scan s t n i).top A.ptr (i+1)
  rw [q] at alloc
  obtain ⟨ac,ap,_⟩ := alloc
  unfold A at ac ap
  simp only [Flat.run,advance,tr.rem,take,ite_true,ref.fields.1,q]
  omega

open Jump (walk data tariff tick_cost cursor_eq)

theorem suffix (h : Input t w) (p : 0 ≤ t) (lo : ¬ meets s t (t.floor.toNat:Rat))
    (hi : meets s t ((t.floor.toNat:Rat)+1))
    (mesh : OnMesh a j) (l : a < t) (u : t < z) (mz : Model z)
    (b : z ≤ a+bit (j+i)) :
    let f := walk s w t.num.toNat t.den (j+i)
    i ≤ f.db.rows.length ∧ 8*i^2 ≤ f.ticks := by
  induction i with
  | zero => exact ⟨Nat.zero_le _,by simp⟩
  | succ i ih =>
    rw [← Nat.add_assoc] at b
    obtain ⟨d,c⟩ := ih (by have := bit_mono (Nat.le_succ (j+i)); grind only)
    let r := walk s w t.num.toNat t.den (j+i)
    constructor
    · change i+1 ≤ (data (walk s w t.num.toNat t.den (j+i+1))).1.rows.length
      change i ≤ (data (walk s w t.num.toNat t.den (j+i))).1.rows.length at d
      rw [cursor_eq h p lo hi] at d ⊢
      exact Nat.lt_of_le_of_lt d (grow lo hi (mesh.finer (Nat.le_add_right ..)) l u mz b)
    · change 8*(i+1)^2 ≤ (walk s w t.num.toNat t.den (j+i+1)).ticks
      rw [walk,tick_cost]
      refine Nat.le_trans ?_ (Nat.add_le_add c (Jump.tariff_mono d (Nat.zero_le _)))
      unfold tariff
      grind

theorem ticks_mono (s : Bool) (w x y : Nat) (h : j ≤ k) :
    (walk s w x y j).ticks ≤ (walk s w x y k).ticks := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [walk,tick_cost]; exact Nat.le_trans ih (Nat.le_add_right ..)

theorem row_lower (h : Input t w) (p : 0 ≤ t)
    (lo : ¬ meets s t (t.floor.toNat:Rat)) (hi : meets s t ((t.floor.toNat:Rat)+1))
    (mesh : OnMesh a j) (l : a < t) (u : t < z) (mz : Model z)
    (b : z ≤ a+bit (j+i)) (r : j+i ≤ k) :
    8*i^2 ≤ Jump.events t w (some (s,k)) :=
  Nat.le_trans (suffix h p lo hi mesh l u mz b).2 (ticks_mono s _ _ _ r)

end ENX.Scan.Flat.Quick
