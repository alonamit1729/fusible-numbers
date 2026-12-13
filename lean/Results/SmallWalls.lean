import Results.IndexCut

namespace ENX
open Pilot.Digit ENX.Ord

theorem tip_test_one (i d : Nat) :
    Model (tip 1 i+bit (i+(d+1))) ↔ d ≤ i+2 := by
  have len (k j : Nat) : (ones k j).length = j := by
    induction j generalizing k with
    | zero => rfl
    | succ j ih => rw [ones,List.length_cons,ih]
  have h : Valid 1 (ones i (d+1)) := ⟨by omega,ones_valid _ _⟩
  have eq : tip 1 i+bit (i+(d+1)) = 2-Pilot.Digit.value (ones i (d+1)) := by
    rw [ones_value,tip]; grind
  rw [eq,ones,second_unit h,len]

theorem tip_height_one (i : Nat) : exponent (tip 1 i) = 2*i+2 := by
  have m := tip_mem 1 i
  have a := (tip_test_one i (i+2)).mpr (by omega)
  have b := (gap_exp m).1.le a (by have := bit_pos (i+(i+2+1)); grind only)
  have lo : i+(i+2+1) ≤ exponent (tip 1 i)+1 := by
    apply Classical.byContradiction; intro g
    have := bit_lt (show exponent (tip 1 i)+1 < i+(i+2+1) by omega)
    grind only
  by_cases q : i+(i+3+1) ≤ exponent (tip 1 i)+1
  · have := (tip_test_one i (i+3)).mp (Stretch.up m ((tip_mesh 1 i).finer (by omega)) q)
    omega
  · omega

theorem height_two : exponent ((2:Nat):Rat) = 9 := by
  have h := tip_height_one 0
  rw [show tip 1 0=((1:Nat):Rat) by unfold tip; rw [bit]; grind] at h
  rw [show ((2:Nat):Rat)=((1:Nat):Rat)+1 by grind,wall_exact,h,tip_height_one]

theorem omega_two : fast (tower 1) 2 = 8 := by
  rw [fast_limit (tower_ok _) (tower_nonzero _) rfl]
  change fast two 2 = 8
  rw [fast_eq two_ok (by decide)]
  exact F_two 2 (by decide)

/-- The level A+1 upper estimate for n ≥ 4 fails at n=3. -/
theorem third_wall :
    fast (succ (tower 1)) 2 < exponent ((3:Nat):Rat) ∧
    1/spacing (integerPoint 3) < (fast (succ (succ (tower 1))) 2 : Rat) := by
  have h := lower_wall 0
  rw [height_two] at h
  constructor
  · rw [fast_succ (tower_ok _),Ord.iter,Ord.iter,Ord.iter,omega_two]
    exact h
  · rw [Stretch.reciprocal,Rat.natCast_lt_natCast]
    have v := input_two 0
    have l (a : ENX.Ord) (o : OK a) (nz : a ≠ z) (lim : a.inc = false) :
        fast a 2 = fast (down 2 a) 2 := fast_limit o nz lim _
    rw [l (tower 2) (tower_ok _) (tower_nonzero _) rfl] at v
    change _ < fast (pow two) 2 at v
    rw [l (pow two) (pow_ok two_ok) (by simp [pow]) rfl] at v
    change _ < fast (node (tower 0) 1 z) 2 at v
    rw [l (node (tower 0) 1 z) ⟨tower_ok _,True.intro,True.intro⟩ (by simp) rfl] at v
    exact v

theorem second_wall :
    1/spacing (integerPoint 2) = 1024 ∧
    (fast (tower 1) 2 : Rat) < 1/spacing (integerPoint 2) ∧
    1/spacing (integerPoint 2) < (fast (tower 1) 3 : Rat) := by
  rw [Stretch.reciprocal,height_two,omega_two,Rat.natCast_lt_natCast,Rat.natCast_lt_natCast]
  refine ⟨by grind,by decide,?_⟩
  rw [fast_limit (tower_ok _) (tower_nonzero _) rfl]
  change 1024 < fast (succ two) 3
  rw [fast_succ two_ok,Ord.iter,Ord.iter,Ord.iter,Ord.iter]
  have e : fast two 3 = 24 := (fast_eq two_ok (by decide : 0 < 3)).trans (F_two 3 (by decide))
  have f : fast two 24 = 24*2^24 := (fast_eq two_ok (by decide : 0 < 24)).trans (F_two 24 (by decide))
  rw [e,f]
  exact Nat.lt_of_lt_of_le (by decide : 1024 < 24*2^24) (Stretch.fast_ge two_ok (by decide))
end ENX
