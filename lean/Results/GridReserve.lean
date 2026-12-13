import Results.TowerGrowth
import Results.GridLevel

namespace ENX
open Pilot.Digit ENX.Ord Rank

/-- Allow the two extra units of norm for a finite leading exponent.
In return this estimate covers N=2 as well. -/
theorem grid_reserve (n j : Nat) (hn : 2 ≤ n) :
    2^(exponent (tip n j)+1) ≤ H (tower n) (j+5) := by
  obtain ⟨k,a,h,nk,c,f⟩ := tip_chain n j
  have e := f (by omega)
  have top (d : Nat) (l : d ≤ k) : a d ≤ (n:Rat) := by
    induction d with
    | zero => rw [c.start]; exact Rat.le_refl
    | succ d ih => exact Rat.le_trans (Rat.le_of_lt (c.drops d l)) (ih (by omega))
  cases k with
  | zero => omega
  | succ k =>
    let r := fun i => rank n (a (i+1))
    have ok (i : Nat) (d : i ≤ k) : OK (r i) ∧ norm (r i) ≤ j+1+i+1 := by
      obtain ⟨m,b⟩ := c.point (i+1) (by omega)
      have le := top (i+1) (by omega)
      refine ⟨((profile n).sound _ m le).1,(profile n).mesh _ _ m le ?_⟩
      rwa [show j+1+i=j+(i+1) by omega]
    have drops (i : Nat) (d : i < k) : r (i+1) < r i :=
      (profile n).mono _ _ (c.point (i+1+1) (by omega)).1
        (c.point (i+1) (by omega)).1 (c.drops (i+1) (by omega)) (top _ (by omega))
    have lt : r 0 < tower n := by
      have v := (profile n).mono _ _ (c.point 1 (by omega)).1 (integer_model n)
        (by rw [e]; have := bit_pos (j+1); grind only) Rat.le_refl
      rw [(profile n).ints n (Nat.le_refl _)] at v
      exact v
    have fix : pad (tower n) = tower n := by
      match n with
      | 0 | 1 => omega
      | m+2 =>
        rw [tower,pow,pad,tower,pow,raise,ite_eq_right (by cases m <;> simp [tower,pow]),pad]
    have lo := reserve_cmp (ok 0 (by omega)).1 (tower_ok _) lt
    rw [fix] at lo
    have sm : norm (reserve (r 0)) < j+5 := by
      have := reserve_norm (r 0)
      have := (ok 0 (by omega)).2
      omega
    rw [h,show j+(k+1)+1=j+1+k+1 by omega]
    rcases lo with l|e'
    · obtain ⟨t,tj,eq⟩ := visit_value (tower_ok n) (reserve_ok (ok 0 (by omega)).1) l sm
      rw [eq]
      exact charge r (j+1) k t (by omega) (by omega) ok drops
    · rw [← e']
      exact charge r (j+1) k (j+5) (by omega) (by omega) ok drops

theorem grid_pair (m : Nat) :
    let h := exponent ((m+2:Nat):Rat)
    2^(h+1) ≤ fast (tower (m+1)) 5 ∧
    2^(exponent ((m+3:Nat):Rat)+1) ≤ 2*fast (tower (m+1)) (h+6) := by
  dsimp only
  rw [fast_eq (tower_ok _) (by decide), fast_eq (tower_ok _) (by omega)]
  have u := grid_reserve (m+2) 0 (by omega)
  rw [show tip (m+2) 0=((m+2:Nat):Rat) by unfold tip; rw [bit]; grind only] at u
  refine ⟨u,?_⟩
  rw [show ((m+3:Nat):Rat)=((m+2:Nat):Rat)+1 by grind,wall_exact,Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (grid_reserve (m+2) _ (by omega))
end ENX
