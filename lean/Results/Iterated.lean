import Results.Cached

/-! An iterated binary length bound on the first full mesh.
Only depth and cutoff are needed at run time. -/
namespace ENX.Mesh
open Pilot.Digit ENX.Ord

theorem shrink {k : Nat} (p : 1 < k) : k.log2 < k :=
  (Nat.log2_lt (by omega)).mpr (Nat.lt_two_pow_self)

def depth (k : Nat) : Nat :=
  if p : 1 < k then depth k.log2 + 1 else 0
termination_by k
decreasing_by exact shrink p

def ladder : Nat → Nat
  | 0 => 2
  | j+1 => 2^ladder j

theorem ladder_ge (j : Nat) : j+2 ≤ ladder j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [ladder]
    have u : ladder j < 2^ladder j := Nat.lt_two_pow_self
    omega

theorem depth_iff (k j : Nat) : depth k ≤ j ↔ k < ladder j := by
  induction j generalizing k with
  | zero =>
    rw [depth,ladder]
    split <;> omega
  | succ j ih =>
    rw [depth]
    split
    next p =>
      rw [Nat.succ_le_succ_iff,ih,ladder,Nat.log2_lt (by omega)]
    next => have := ladder_ge (j+1); omega

theorem depth_mono {a b : Nat} (h : a ≤ b) : depth a ≤ depth b :=
  (depth_iff _ _).mpr (Nat.lt_of_le_of_lt h ((depth_iff _ _).mp (Nat.le_refl _)))

theorem depth_le (k : Nat) : depth k ≤ k :=
  (depth_iff _ _).mpr (by have := ladder_ge k; omega)

theorem raised (i j : Nat) : 2^(j+3) ≤ fast (tower (i+1)) (j+2) := by
  induction j with
  | zero => exact tower_floor i
  | succ j ih =>
    rw [Nat.pow_succ]
    have := tower_double i (t:=j+2) (by omega)
    change 2^(j+3)*2 ≤ fast (tower (i+1)) (j+2+1)
    omega

theorem reservoir (k : Nat) :
    2*(k+2) ≤ exponent ((depth k + 3 : Nat) : Rat)+1 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [depth]
    split
    next p =>
      let j := k.log2
      have e := ih j (shrink p)
      have h := Stretch.sharp_wall (depth j+1) (j+2) (by omega) e
      have u := raised (depth j) j
      have l : k < 2^(j+1) := Nat.lt_log2_self
      rw [show j+3 = (j+1)+2 by omega,Nat.pow_add] at u
      change 2*(k+2) ≤ exponent ((depth j+1+3 : Nat) : Rat)+1
      omega
    next =>
      have e := capacity 3
      change 16 ≤ exponent ((3:Nat):Rat)+2 at e
      change 2*(k+2) ≤ exponent ((3:Nat):Rat)+1
      omega

def cutoff (k : Nat) := min k.log2 (depth k + 3)

theorem cutoff_ok (k : Nat) : start k ≤ cutoff k := by
  have e := reservoir k
  exact Nat.le_min.mpr ⟨start_le k, start_iff.mpr (by omega)⟩

theorem cutoff_le (k : Nat) : cutoff k ≤ depth k+3 := Nat.min_le_right _ _

theorem strict_cut (t : Rat) (p : 0 ≤ t) :
    t.floor.toNat < depth ((Scan.strict t).den.log2+1)+3 :=
  Nat.lt_of_lt_of_le (Scan.Flat.strict_hole p)
    (Nat.le_trans (cutoff_ok _) (cutoff_le _))
end ENX.Mesh
