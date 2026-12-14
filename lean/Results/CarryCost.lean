import Results.FlatCost
/-! Each extra carry visit reduces the precision passed to the recursive call. -/
namespace ENX.Scan
open Pilot.Digit
variable {s : Bool} {t : Rat} {r : R} {n k i : Nat}

def remainingIndex : Plan → Nat
  | .done _ => 0
  | .ask _ d => d

theorem carry_conservation (r : R) (j : Nat) :
    visits r j + remainingIndex (carry r j) = j+1 := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    rw [visits,carry]
    split
    · have := ih r.parent; omega
    · rw [remainingIndex]; omega

theorem work_linear (fuel : Nat) (g : Good r) (h : 0 < r.top) (lt : r.last < k) :
    work fuel r k ≤ fuel+k := by
  induction fuel generalizing r k with
  | zero => simp [work]
  | succ fuel ih =>
    rw [work]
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
        have u : (if a.state.isSome then 0 else visits a a.last) +
            remainingIndex (request a k r.shift).2 ≤ k := by
          cases st : a.state with
          | none =>
            simp only [request,st,Option.isSome_none,Bool.false_eq_true,ite_false]
            rw [carry_conservation]; omega
          | some b => simp [request,st,remainingIndex]
        obtain ⟨y,_,spec,_⟩ := request_ok ga ha ck lt m
        cases q : (request a k r.shift).2 with
        | done =>
          rw [q,remainingIndex] at u
          simp only; omega
        | ask p d =>
          rw [q,remainingIndex] at u
          rw [q] at spec
          obtain ⟨gp,hp,_,pd,_,_⟩ := spec
          have := ih gp hp pd
          simp only; omega

def square (k : Nat) := k + k*(1+2*k)

theorem budget_prefix (lo : ¬ meets s t (n:Rat))
    (hi : meets s t ((n:Rat)+1)) (nk : n < k) (le : i ≤ k) :
    budget s t n i ≤ k+i*(1+2*k) := by
  induction i with
  | zero => simp [budget]; omega
  | succ j ih =>
    obtain ⟨w,u⟩ := scan_ok lo hi j
    have cost := work_linear (k:=j+1) (scan s t n j).top w.good w.pos (by have := w.last; omega)
    have prev := ih (by omega)
    rw [budget,Nat.succ_mul j]
    split <;> omega

theorem strict_square (ht : 0 ≤ t) :
    let k := (strict t).den.log2
    let n := t.floor.toNat
    budget true t n k ≤ square k ∧
      ∀ j, (scan true t n j).state = none ↔ k ≤ j := by
  have lo : ¬ meets true t (t.floor.toNat:Rat) := Rat.not_lt.mpr (unit_floor ht).1
  have hi : meets true t ((t.floor.toNat:Rat)+1) := (unit_floor ht).2
  exact ⟨budget_prefix lo hi (top_le_output ht) (Nat.le_refl _),(strict_budget ht).2⟩

theorem weak_square (t : Rat) (k : Nat) : weakWork t k ≤ square k := by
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
      exact budget_prefix (s:=false) (t:=t) (n:=t.floor.toNat)
        (show ¬ t ≤ (t.floor.toNat:Rat) by grind only) (Rat.le_of_lt v) (by omega) (Nat.le_refl k)

namespace Flat

theorem cost_square (lo : ¬ meets s t (n:Rat)) (hi : meets s t ((n:Rat)+1))
    (nk : n < k) (le : i ≤ k) :
    cost s t.den n (seed t n) i ≤ square k := by
  have bound : ∀ j, j ≤ k →
      cost s t.den n (seed t n) j ≤ k + j*(1+2*k) := by
    intro j lj
    induction j with
    | zero => simp [cost]; omega
    | succ j ih =>
      have prev := ih (by omega)
      have ref := (run_ok lo hi nk (show j ≤ k by omega)).1.ref
      rw [(divide_ok lo hi j).eq] at ref
      obtain ⟨w,u⟩ := scan_ok lo hi j
      have c := work_linear (k:=j+1) (scan s t n j).top w.good w.pos (Nat.lt_succ_of_le w.last)
      rw [cost,Nat.succ_mul j,charge,ref.fields.1,meter_eq ref]
      split <;> omega
  exact Nat.le_trans (bound _ le) (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) k)
end Flat
end ENX.Scan
