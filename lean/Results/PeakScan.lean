import Results.TipBounds
import Results.SinglePass
import Results.Weak
namespace ENX.Scan
open Pilot Pilot.Digit

theorem answer_precision {x : Rat} (m : Model x) :
    (strict x).den.log2 = exponent x + 1 := by
  have g := gap_exp m
  have e := (strict_ok x).unique (show Best true x (x + bit (exponent x+1)) from
    ⟨g.1.1,g.1.2.2.1,fun _ h l => g.1.le h l⟩)
  rw [e]
  have mesh := (g.2.finer (Nat.le_succ _)).add (OnMesh.bit_self _)
  have i := (isolated_mesh ⟨g.1.1,pred_not_limit g.1.2⟩
    (by have := nonneg m; have := bit_pos (exponent x+1); grind only)).2.1
  have b := (i _).mp (den_mesh (den_power (model_dyadic g.1.1)))
  have a := g.halve.unique (gap_exp g.1.1)
  exact Nat.le_antisymm (precision_le mesh) (Nat.le_trans (Nat.le_of_eq a) b)

theorem miss_precision {x : Rat} {j : Nat} (m : OnMesh x j) (f : ¬ Model x) :
    (strict x).den.log2 ≤ j := by
  obtain ⟨a,l,b⟩ := strict_ok x
  have u : Best false x (strict x) := by
    refine ⟨a,Rat.le_of_lt l,?_⟩
    intro y hy le
    have ne : x ≠ y := fun e => f (e ▸ hy)
    change x ≤ y at le
    exact b y hy (show x < y by grind only)
  exact precision_le (Search.mesh_answer m u)

/-- Output precision for every query on the half-open grid, including
nonmembers. The unique maximum is the input immediately before the integer. -/
theorem peak_precision (n j : Nat) :
    (strict (tip n j)).den.log2 = exponent (tip n j)+1 ∧
    ∀ x : Rat, OnMesh x j → x < (n:Rat)+1 → x ≠ tip n j →
      (strict x).den.log2 < (strict (tip n j)).den.log2 := by
  refine ⟨answer_precision (tip_mem n j),?_⟩
  intro x g lt ne
  rw [answer_precision (tip_mem n j)]
  by_cases m : Model x
  · rw [answer_precision m]
    have h : x < tip n j := by
      have := (((nat_mesh n j).add (OnMesh.one _)).sub g).minimal (by grind only)
      unfold tip at ne ⊢; grind only
    exact Nat.succ_lt_succ (tip_strict m g h)
  · have := miss_precision g m
    have := tip_depth n j
    omega

theorem second_precision (n j : Nat) (x : Rat) (m : OnMesh x (j+1))
    (lt : x < tip n (j+1)) :
    (strict x).den.log2 ≤ (strict (tip n j)).den.log2 := by
  rw [answer_precision (tip_mem n j)]
  by_cases a : Model x
  · rw [answer_precision a]
    exact Nat.succ_le_succ (runner_up a m lt)
  · have := miss_precision m a
    have := tip_depth n j
    omega

namespace Flat
/-- At depth h the last grid query is the sole one still scanning.
At depth h+1 it too has halted. -/
theorem last_query (n j : Nat) :
    let h := exponent (tip n j)
    (∀ d, done (currentRow true (tip n j) d) = true ↔ h < d) ∧
    ∀ x : Rat, 0 ≤ x → OnMesh x j → x < (n:Rat)+1 →
      (done (currentRow true x h) = false ↔ x = tip n j) := by
  have e := peak_precision n j
  refine ⟨fun d => ?_,?_⟩
  · rw [halt (nonneg (tip_mem n j)),e.1]; exact Iff.rfl
  intro x p m l
  rw [← Bool.not_eq_true,halt p]
  constructor
  · intro b
    by_cases a : x = tip n j
    · exact a
    have := e.2 x m l a
    have := e.1
    omega
  · intro a
    rw [a,e.1]
    omega
end Flat
end ENX.Scan
