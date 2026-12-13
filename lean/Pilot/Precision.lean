import Pilot.Concrete

/-! Precision is defined directly by the outgoing gap. At a positive
isolated point the incoming gap is twice as large. We use the affine
correspondence to transport the predecessor, treating the left endpoint
of a block separately. -/
namespace Pilot.Digit
open Pilot.Exchange
variable {x y t : Rat}

theorem wall_limit (mx : Model x) : Limit Model (x+1) := by
  intro r lt
  obtain ⟨k,a⟩ := model_dyadic mx
  obtain ⟨d,kd,h⟩ := fine_bit (show 0 < x+1-r by grind only) k
  have := bit_pos d
  exact ⟨_,one_bit_below mx (a.finer kd),by grind only,by grind only⟩

theorem Cell.left_mem (B : Cell) : Model B.left := by
  exact one_bit_below B.g.1.1
    ((B.g.2.finer (Nat.le_succ _)).add (OnMesh.bit_self (B.k+1)) |>.finer B.kd)

theorem Cell.left_limit (B : Cell) : Limit Model B.left := by
  have h := B.kd
  by_cases eq : B.d = B.k+1
  · rw [show B.left = B.base+1 by unfold left top; rw [eq]; grind only]
    exact wall_limit B.base_mem
  have ge : B.k+1 ≤ B.d-1 := by omega
  have twice : bit B.d + bit B.d = bit (B.d-1) := by
    simpa only [show B.d-1+1 = B.d by omega] using bit_twice (B.d-1)
  intro r lt
  unfold left at lt ⊢
  obtain ⟨j,dj,small⟩ := fine_bit (show 0 < B.top-bit B.d-r by grind only) B.d
  have := bit_pos j
  have := bit_mono dj
  have := bit_twice j
  have ax := B.g.2.finer (show B.k ≤ B.d-1 by omega)
  have ay := (B.g.2.finer (Nat.le_succ _)).add (OnMesh.bit_self (B.k+1))
  have m := (block_test B.g.1 ax (ay.finer ge) (bit_pos j) (by grind only)).mpr
    (one_bit_below B.base_mem (B.g.2.finer (by omega)))
  unfold top at *
  refine ⟨_,m,?_,?_⟩ <;> grind

theorem has_pred (iso : Isolated Model x) (pos : 0 < x) :
    ∃ y, Succ y x := by
  apply Classical.byContradiction
  intro no
  apply iso.2
  intro r lt
  by_cases h : 0 ≤ r
  · obtain ⟨y,my,yr,best⟩ := modelFloor h
    apply Classical.byContradiction
    intro skip
    refine no ⟨y,iso.1,my,by grind only,?_⟩
    intro z mz zx
    apply best _ mz
    by_cases rz : r < z
    · exact False.elim (skip ⟨z,mz,rz,zx⟩)
    · grind only
  · exact ⟨0,zero_model,by grind only,pos⟩

theorem Cell.transfer (B : Cell) (hx : B.Contains x) (s : Succ y x) :
    B.Contains y ∧ Succ (A y) (A x) ∧ A x-A y = 2*(x-y) := by
  have yx := s.2.2.1
  have lt : B.left < x := by
    have ne : B.left ≠ x := fun eq => pred_not_limit s.2 (eq ▸ B.left_limit)
    have := hx.1
    grind only
  have hy : B.Contains y := ⟨s.2.2.2 _ B.left_mem lt,by have := hx.2; grind only⟩
  refine ⟨hy,?_,?_⟩
  · refine ⟨child_mem s.1,child_mem s.2.1,?_,?_⟩
    · rw [A_on B hy,A_on B hx]; unfold child; grind only
    intro z mz zx
    rw [A_on B hx] at zx
    rw [A_on B hy]
    by_cases a : B.child y < z
    · let r := (z+1+B.fixed)/2
      have eq : B.child r = z := by unfold child r; grind
      have yr : y < r := by unfold child at eq a; grind only
      have rx : r < x := by unfold child at eq zx; grind only
      have hr : B.Contains r :=
        ⟨by have := hy.1; grind only,by have := hx.2; grind only⟩
      have mr := (B.affine hr).mpr (eq.symm ▸ mz)
      have := s.2.2.2 _ mr rx
      grind only
    · grind only
  · rw [A_on B hx,A_on B hy]; unfold child; grind only

noncomputable def exponent (x : Rat) : Nat := by
  classical
  exact if h : Model x then Classical.choose (gap_exists h) else 0

theorem gap_exp (mx : Model x) : Gap x (exponent x) := by
  unfold exponent
  rw [dite_eq_left mx]
  exact Classical.choose_spec (gap_exists mx)

theorem incoming (s : Succ y x) : x-y = bit (exponent x) := by
  obtain ⟨k,g,eq⟩ := s.gap
  have h : Gap x (k+1) := eq.symm ▸ g.halve
  rw [(gap_exp s.1).unique h]
  grind only

theorem exponent_zero : exponent 0 = 0 := by
  have g : Gap 0 0 := by
    have twice := bit_twice 0
    rw [show bit 0 = 1 by rfl] at twice
    refine ⟨⟨?_,?_⟩,OnMesh.integer 0 0⟩
    · exact (first_unit (by grind only)).mpr ⟨1,by grind only⟩
    · have p := first_pred 0
      rwa [show 1-bit 0 = 0 by rw [bit]; grind only,show 1-bit (0+1) = 0+bit (0+1) by grind only] at p
  exact (gap_exp zero_model).unique g

theorem modelPrecision : Precision Model A exponent where
  zero := exponent_zero
  step := by
    intro p iso pos
    obtain ⟨y,s⟩ := has_pred iso pos
    have e := incoming s
    have pre : Pred Model p (p-bit (exponent p)) := by
      rw [show p-bit (exponent p) = y by grind only]
      exact s.2
    by_cases h : 1 ≤ p
    · obtain ⟨B,hp⟩ := Cell.exists_cell h
      obtain ⟨_,sa,eq⟩ := B.transfer hp s
      have := incoming sa
      have := bit_twice (exponent (A p))
      exact ⟨⟨sa.1,pred_not_limit sa.2⟩,bit_inj (by grind only),pre⟩
    have lt : p < 1 := by grind only
    obtain ⟨j,ej⟩ := (first_unit lt).mp iso.1
    cases j with
    | zero => rw [bit] at ej; grind only
    | succ j =>
      have := bit_twice j
      have a : A p = 1-bit j := by rw [A_small lt pos]; grind only
      have sp : Succ (A p) p := by
        refine ⟨iso.1,?_⟩
        rw [a,ej]
        exact first_pred j
      obtain ⟨i,g,eq⟩ := sp.gap
      have ei := (gap_exp (child_mem iso.1)).unique g
      have ep := (gap_exp iso.1).unique (show Gap p (i+1) by rw [eq]; exact g.halve)
      refine ⟨⟨child_mem iso.1,?_⟩,by omega,pre⟩
      rw [a]
      cases j with
      | zero =>
        rw [bit,show (1:Rat)-1=0 by grind only]
        intro lim
        obtain ⟨z,mz,_,_⟩ := lim (-1) (by decide)
        have := nonneg mz
        grind only
      | succ j => exact pred_not_limit (first_pred j)

end Pilot.Digit
