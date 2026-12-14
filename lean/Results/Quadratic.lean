import Results.Amortize

namespace ENX.Sharing.Emit
open Pilot Pilot.Digit ENX.Scan
variable {x t : Rat} {n k j : Nat}

/-- Charge per position i is 2(n+1) + k + i. -/
def bill (k n j : Nat) := j*(2*(n+1)+k) + j*(j+1)/2

theorem bill_step (k n j : Nat) :
    bill k n (j+1) = bill k n j + 2*(n+1)+k+(j+1) := by
  unfold bill
  have e : (j+1)*(j+1+1) = j*(j+1)+2*(j+1) := by grind
  rw [e,Nat.succ_mul j]
  omega

theorem ledger (lo : ¬ meets false t (n:Rat)) (hi : meets false t ((n:Rat)+1)) (l : j ≤ k) :
    Balanced (scan false t n j) ∧
    (produce t n j).length + k*(n+1) ≤ 2*(n+1)+bill k n j+k*links (scan false t n j) := by
  induction j with
  | zero =>
    have u := whole_ready k (n+1)
    rw [produce,scan,(balanced_whole (n+1)).2]
    exact ⟨(balanced_whole _).1,by have := u.1; omega⟩
  | succ j ih =>
    obtain ⟨s,c⟩ := ih (by omega)
    obtain ⟨w,e⟩ := scan_ok lo hi j
    have ready := (produce_ok lo hi (show j ≤ k by omega)).2
    rw [produce,scan,step,bill_step]
    split
    · cases eq : Scan.append (scan false t n j).top (scan false t n j) (j+1) with
      | none => exact ⟨s,by simp only [Option.getD]; omega⟩
      | some b =>
        obtain ⟨z,a⟩ := charge _ k _ s ready w.good w.pos (Nat.le_refl _) (Nat.succ_le_succ w.last) l eq
        refine ⟨z,?_⟩
        dsimp only
        rw [List.length_append]; simp only [Option.getD]; simp only [Nat.succ_eq_add_one] at a
        omega
    · exact ⟨s,by omega⟩

theorem produce_bound (lo : ¬ meets false t (n:Rat)) (hi : meets false t ((n:Rat)+1)) :
    (produce t n k).length ≤ 2*(n+1)+bill k n k := by
  have a := (ledger lo hi (Nat.le_refl k)).2
  obtain ⟨w,e⟩ := scan_ok lo hi k
  have := Nat.mul_le_mul_left k (Nat.le_trans (links_top w.good) e)
  omega

theorem local_bound (l : (n:Rat) ≤ x) (hi : x < (n:Rat)+1) :
    (localPlan x n k).length ≤ 2*(n+1)+bill k n k := by
  unfold localPlan
  split
  · have := (whole_ready k n).1
    omega
  next neq =>
    exact produce_bound (show ¬ x ≤ (n:Rat) by grind only) (Rat.le_of_lt hi)

theorem bill_mono {a b : Nat} (h : a ≤ b) (k : Nat) : bill k a k ≤ bill k b k :=
  Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) _

theorem bill_simple (k : Nat) : bill k k k ≤ 4*k*(k+1) := by
  unfold bill
  have a : k*(2*(k+1)+k)+k*(k+1) ≤ 4*k*(k+1) := by grind
  omega
end ENX.Sharing.Emit
