import Results.GridPeak
namespace ENX
open Pilot Pilot.Digit ENX.Ord Rank

/-- Drop the first j places in the unit before testing the all-ones word.
The length counts transitions, so the final digit needs no step. -/
theorem tip_chain (n j : Nat) :
    ∃ k a, exponent (tip n j) = j+k ∧ n ≤ k ∧ Chain j k (n:Rat) a ∧
      (0 < n → a 1 = (n:Rat) - bit (j+1)) := by
  have bound := tip_depth n j
  have room := Stretch.room_nat n
  let k := exponent (tip n j)-j
  have eq : exponent (tip n j) = j+k := by unfold k; omega
  have g := gap_exp (tip_mem n j)
  rw [eq] at g
  have test (d : Nat) : Accept Model n (ones j d) ↔ Model (tip n j + bit (j+d)) := by
    have hv := finer_word (ones_valid j d).zero (d:=0)
      (by have := value_lt (ones_valid j d); have := bit_mono (Nat.zero_le j); grind only)
    rw [←integer_test n hv,ones_value,show (n:Rat)+1-(bit j-bit (j+d)) =
       tip n j+bit (j+d) by unfold tip; grind only]
  have yes := (test (k+1)).mpr g.1.1
  have no : ¬ Accept Model n (ones j (k+2)) := by
    intro f
    have := bit_pos (j+(k+2))
    have := g.1.le ((test _).mp f) (by grind only)
    have := bit_lt (show j+k+1 < j+(k+2) by omega)
    grind only
  obtain ⟨a,c,f⟩ := read_chain (integer_model n) (Nat.zero_le j) (nat_mesh n _) yes no
  refine ⟨k,a,eq,by omega,c,?_⟩
  intro p
  have lim : Limit Model (n:Rat) := by
    cases n with
    | zero => omega
    | succ n => simpa using integer_limit n
  exact f (by omega) lim

theorem tip_rank (n j : Nat) (hn : 0 < n) :
    rank (n+1) (tip n (j+1)) = node (rank n ((n:Rat)-bit (j+1))) (j+1) z := by
  have pos : 0 < (n:Rat) := by simpa using Rat.natCast_lt_natCast.mpr hn
  have lim : Limit Model (n:Rat) := by
    cases n with
    | zero => omega
    | succ n => simpa using integer_limit n
  have h := on_word (rank n) n (w:=[j+1]) ⟨by omega,True.intro⟩
  rw [Pilot.Digit.value,Pilot.Digit.value,Rat.add_zero,B,ite_eq_right
    (show (n:Rat) ≠ 0 by grind only),attach,dest,ite_eq_left lim] at h
  exact h

theorem tip_target (n j : Nat) (hn : 3 ≤ n) :
    let c := rank n ((n:Rat)-bit (j+1))
    reserve c < tower n ∧ norm (reserve c) ≤ j+2 := by
  cases n with
  | zero => omega
  | succ n =>
    have lo : ((2:Nat):Rat) ≤ (n:Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have m : Model ((n:Rat)-bit (j+1)) := by
      cases n with
      | zero => omega
      | succ n =>
        rw [Rat.natCast_add,Rat.natCast_ofNat]
        exact tip_mem n (j+1)
    have p := bit_pos (j+1)
    have q : bit (j+1) < 1 := bit_lt (Nat.succ_pos j)
    have mid : ((1:Nat):Rat) < (n:Rat)-bit (j+1) := by simp at lo ⊢; grind only
    have l : (n:Rat)-bit (j+1) < (n:Rat) := by grind only
    let u := rank n ((n:Rat)-bit (j+1))
    have gt : tower 1 < u := by
      have h := (profile n).mono _ _ (integer_model 1) m mid (Rat.le_of_lt l)
      rw [(profile n).ints 1 (by omega)] at h
      exact h
    have lt : u < tower n := by
      have h := (profile n).mono _ _ m (integer_model n) l Rat.le_refl
      rw [(profile n).ints n (Nat.le_refl _)] at h
      exact h
    have ne : u ≠ z := by intro e; rw [e] at gt; exact not_lt_zero _ gt
    have hm := (nat_mesh n (j+1)).sub (OnMesh.bit_self (j+1))
    have b : norm u ≤ j+2 := (profile n).mesh _ _ m (Rat.le_of_lt l) hm
    dsimp only
    rw [Rat.natCast_add,Rat.natCast_ofNat]
    change reserve (rank (n+1) (tip n (j+1))) < tower (n+1) ∧ norm (reserve (rank (n+1) (tip n (j+1)))) ≤ j+2
    rw [tip_rank n j (by omega)]
    change reserve (node u (j+1) z) < tower (n+1) ∧
      norm (reserve (node u (j+1) z)) ≤ j+2
    rw [reserve,ite_eq_right ne,above_omega gt]
    refine ⟨lex.mpr (.inl lt),?_⟩
    have e : norm (reserve z) = 2 := rfl
    rw [norm,e]; omega

theorem tip_upper (n j : Nat) (hn : 3 ≤ n) :
    2^(exponent (tip n j)+1) ≤ H (tower n) (j+3) := by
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
    have target : reserve (r 0) < tower n ∧ norm (reserve (r 0)) ≤ j+2 := by
      dsimp only [r]
      rw [e]
      exact tip_target n j hn
    obtain ⟨t,tj,eq⟩ := visit_value (tower_ok n) (reserve_ok (ok 0 (by omega)).1)
      target.1 (show norm (reserve (r 0)) < j+3 by have := target.2; omega)
    rw [eq,h,show j+(k+1)+1=j+1+k+1 by omega]
    exact charge r (j+1) k t (by omega) tj ok drops

/-- The parameter j of the grid is unrestricted here. The same tip
maximizes the height and minimizes the ordinary outgoing gap. -/
theorem grid_gap_bounds (n j : Nat) (p : 0 < j) :
    let u := tipPoint (n+3) j
    ∃ t, legal t ∧ ENX.value t = u.val ∧
      (∀ v, legal v → OnMesh (ENX.value v) j → ENX.value v < ((n+3:Nat):Rat)+1 →
        height v ≤ height t ∧ (height v = height t → ENX.value v = u.val)) ∧
      1/spacing u = ((2^(height t+1):Nat):Rat) ∧
      fast (tower n) j ≤ height t ∧
      2^(height t+1) ≤ fast (tower (n+2)) (j+3) := by
  let u := tipPoint (n+3) j
  have m := tip_mem (n+3) j
  obtain ⟨t,ht,_,e,v⟩ := canonical_exists m
  refine ⟨t,ht,e,?_,?_,?_,?_⟩
  · intro w l a b
    have s := height_upper l
    rw [v]
    by_cases eq : ENX.value w = tip (n+3) j
    · rw [eq] at s
      exact ⟨s,fun _ => eq⟩
    have d : ENX.value w < tip (n+3) j := by
      have := (((nat_mesh (n+3) j).add (OnMesh.one _)).sub a).minimal (by grind only)
      unfold tip at eq ⊢; grind only
    have := tip_strict (tree_model l) a d
    exact ⟨by omega,fun _ => by omega⟩
  · rw [spacing_eq (tipPoint (n+3) j) (gap_exp m),bit_formula,
      Rat.natCast_pow,Rat.natCast_ofNat,Rat.div_def,Rat.div_def,
      Rat.one_mul,Rat.one_mul,Rat.inv_inv,v]
    rfl
  · rw [v,tip,show ((n+3:Nat):Rat)=(n:Rat)+1+1+1 by rw [Rat.natCast_add,Rat.natCast_ofNat]; grind]
    exact Stretch.approach n j p
  · rw [v,fast_eq (tower_ok _) (by omega)]
    exact tip_upper (n+3) j (by omega)

/-- Bounds for two consecutive integers in terms of the same input.
The height is one less than the binary logarithm of the reciprocal gap. -/
theorem adjacent_gap_bounds (n : Nat) :
    let j := exponent ((n+3:Nat):Rat)+1
    let k := exponent ((n+4:Nat):Rat)
    1/spacing (integerPoint (n+3)) = ((2^j:Nat):Rat) ∧
    1/spacing (integerPoint (n+4)) = ((2^(k+1):Nat):Rat) ∧
    fast (tower n) j < k ∧ 2^k ≤ fast (tower (n+2)) (j+3) := by
  refine ⟨Stretch.reciprocal _,Stretch.reciprocal _,?_,?_⟩
  · have e := Stretch.wall_step n (exponent ((n+3:Nat):Rat)+1) (Nat.succ_pos _)
      (by rw [show (n:Rat)+1+1+1=((n+3:Nat):Rat) by rw [Rat.natCast_add,Rat.natCast_ofNat]; grind]; omega)
    rw [show (n:Rat)+1+1+1+1=((n+4:Nat):Rat) by rw [Rat.natCast_add,Rat.natCast_ofNat]; grind] at e
    exact e
  · have e : ((n+4:Nat):Rat)=((n+3:Nat):Rat)+1 := by grind
    rw [e,wall_exact,fast_eq (tower_ok _) (by omega)]
    exact tip_upper (n+3) _ (by omega)

end ENX
