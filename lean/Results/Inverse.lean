import Results.Rank
import Results.Reserve

namespace ENX
open Pilot.Digit ENX.Ord Rank

theorem Chain.upper {k n : Nat} {a : Nat → Rat} (c : Chain 0 k (n:Rat) a)
    (j : Nat) (h : j ≤ k) : a j ≤ (n:Rat) := by
  induction j with
  | zero => rw [c.start]; exact Rat.le_refl
  | succ j ih => exact Rat.le_trans (Rat.le_of_lt (c.drops j h)) (ih (by omega))

theorem above_omega {u : ENX.Ord} (h : tower 1 < u) : raise u = u := by
  cases u with
  | z => exact False.elim (not_lt_zero _ h)
  | node a i v =>
    rw [raise,ite_eq_right]
    intro e
    subst a
    have := lex.mp (show node (tower 0) 0 z < node z i v from h)
    rcases this with l|⟨g,_⟩
    · exact not_lt_zero _ l
    · cases g

/-- At the first drop the reserve still fits at norm two. -/
theorem first_target (n : Nat) (hn : 3 ≤ n) :
    let c := rank n ((n:Rat)-1/2)
    reserve c < tower n ∧ norm (reserve c) ≤ 2 := by
  cases n with
  | zero => omega
  | succ n =>
    have lo : ((2:Nat):Rat) ≤ (n:Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have m : Model ((n:Rat)-1/2) := by
      cases n with
      | zero => omega
      | succ n =>
        rw [Rat.natCast_add,show ((1:Nat):Rat)=1 from rfl]
        exact one_bit_model n 1
    have mid : ((1:Nat):Rat) < (n:Rat)-1/2 := by simp at lo ⊢; grind only
    have l : (n:Rat)-1/2 < (n:Rat) := by grind
    let u := rank n ((n:Rat)-1/2)
    have gt : tower 1 < u := by
      have h := (profile n).mono _ _ (integer_model 1) m mid (Rat.le_of_lt l)
      rw [(profile n).ints 1 (by omega)] at h
      exact h
    have lt : u < tower n := by
      have h := (profile n).mono _ _ m (integer_model n) l Rat.le_refl
      rw [(profile n).ints n (Nat.le_refl _)] at h
      exact h
    have ne : u ≠ z := by intro e; rw [e] at gt; exact not_lt_zero _ gt
    have hm : OnMesh ((n:Rat)-1/2) 1 :=
      (nat_mesh n 1).sub (OnMesh.bit_self 1)
    have b : norm u ≤ 2 := (profile n).mesh _ _ m (Rat.le_of_lt l) hm
    dsimp only
    rw [Rat.natCast_add,show ((1:Nat):Rat)=1 from rfl,Rank.half n (by omega)]
    change reserve (node u 1 z) < tower (n+1) ∧ norm (reserve (node u 1 z)) ≤ 2
    rw [reserve,ite_eq_right ne,above_omega gt]
    refine ⟨lex.mpr (.inl lt),?_⟩
    have e : norm (reserve z) = 2 := rfl
    rw [norm,e]; omega

theorem chain_bound (n k t : Nat) (hn : 3 ≤ n) (nk : n ≤ k) (ht : 3 ≤ t)
    (a : Nat → Rat) (c : Chain 0 k (n:Rat) a) (e : a 1 = (n:Rat)-1/2) :
    2^(k+1) ≤ H (tower n) t := by
  cases k with
  | zero => omega
  | succ k =>
    let r := fun j => rank n (a (j+1))
    have ok (j : Nat) (h : j ≤ k) : OK (r j) ∧ norm (r j) ≤ 1+j+1 := by
      obtain ⟨m,b⟩ := c.point (j+1) (by omega)
      have le := c.upper (j+1) (by omega)
      refine ⟨((profile n).sound _ m le).1,(profile n).mesh _ _ m le ?_⟩
      rwa [show 1+j=0+(j+1) by omega]
    have drops (j : Nat) (h : j < k) : r (j+1) < r j :=
      (profile n).mono _ _ (c.point (j+1+1) (by omega)).1
        (c.point (j+1) (by omega)).1 (c.drops (j+1) (by omega)) (c.upper _ (by omega))
    have target : reserve (r 0) < tower n ∧ norm (reserve (r 0)) ≤ 2 := by
      dsimp only [r]
      rw [e]
      exact first_target n hn
    obtain ⟨j,tj,eq⟩ := visit_value (tower_ok n) (reserve_ok (ok 0 (by omega)).1)
      target.1 (show norm (reserve (r 0)) < t by have := target.2; omega)
    rw [eq,show k+1+1=1+k+1 by omega]
    exact charge r 1 k j (by decide) (by omega) ok drops

/-- The upper bound for the reciprocal of the actual largest gap.
Here H is the well-founded Hardy descent on hereditary CNFs. -/
theorem hardy_upper (n t : Nat) (hn : 3 ≤ n) (ht : 3 ≤ t) :
    1 / spacing (integerPoint n) ≤ (H (tower n) t : Rat) := by
  obtain ⟨k,a,g,nk,c,h⟩ := integer_chain n
  have le := Rat.natCast_le_natCast.mpr (chain_bound n k t hn nk ht a c (h (by omega)))
  rw [Rat.natCast_pow] at le
  rw [g,Rat.div_def,Rat.div_def,Rat.one_mul,Rat.one_mul,Rat.inv_inv]
  exact le

theorem inverse_gap_upper (n : Nat) (hn : 4 ≤ n) :
    1 / spacing (integerPoint n) ≤ (Ord.F (tower (n-1)) 3 : Rat) ∧
    Ord.F (tower (n-1)) 3 ≤ Feps (n-1) := by
  refine ⟨?_,tower_mono _ _ _ (by decide) (by omega)⟩
  have h := hardy_upper n 3 (by omega) (by decide)
  have e : tower n = pow (tower (n-1)) := by
    cases n with
    | zero => omega
    | succ => rfl
  rw [e] at h
  exact h

end ENX

