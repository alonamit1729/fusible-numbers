import Results.Shell
/-! The largest height on a dyadic grid strictly below an integer.
The last grid point is fusible even though the whole grid need not be. -/
namespace ENX
open Pilot Pilot.Digit

def tip (n j : Nat) : Rat := (n:Rat)+1-bit j

theorem tip_mem (n j : Nat) : Model (tip n j) := one_bit_model n j

theorem tip_mesh (n j : Nat) : OnMesh (tip n j) j :=
  ((nat_mesh n j).add (OnMesh.one _)).sub (OnMesh.bit_self _)

theorem tip_rises (n j : Nat) : exponent (tip n j) < exponent (tip n (j+1)) := by
  have := bit_pos j
  have := below_unit j
  have := bit_twice j
  exact (Stretch.edge (integer_model n) (tip_mem n j)
    (by unfold tip; grind only) (by unfold tip; grind only)
    (x:=tip n (j+1)) (by unfold tip; grind only)).2

theorem tip_depth (n j : Nat) : exponent (n:Rat)+j ≤ exponent (tip n j) := by
  induction j with
  | zero => rw [show tip n 0=(n:Rat) by unfold tip; rw [bit]; grind only]; exact Nat.le_refl _
  | succ j ih => have := tip_rises n j; omega

/-- A strictly earlier grid point in the same unit has height at most
that of the tip of the coarser grid, one position shorter. -/
theorem coarse_cap {x : Rat} {n j : Nat} (m : Model x) (u : OnMesh x (j+1))
    (lo : (n:Rat) ≤ x) (lt : x < tip n (j+1)) :
    exponent x ≤ exponent (tip n j) := by
  have b := tip_depth n j
  by_cases sm : exponent x ≤ j
  · omega
  let k := exponent x - (j+1)
  have ek : j+1+(k+1) = exponent x+1 := by unfold k; omega
  let y := x + bit (exponent x+1)
  have p := bit_pos (exponent x+1)
  have q := bit_lt (show j+1 < exponent x+1 by omega)
  have a : Model y := (gap_exp m).1.1
  obtain ⟨w,v,h,e⟩ := (unit_iff (n:=n)).mpr
    (show Model y ∧ (n:Rat) < y ∧ y ≤ (n:Rat)+1 from
      ⟨a,by unfold y; grind only,by unfold y; unfold tip at lt; grind only⟩)
  have o := ones_valid (j+1) (k+1)
  have d := keep_one_coarse v.zero o.zero ((tip_mesh n (j+1)).sub u)
    (by grind only) (value_lt o) (by
      rw [ones_value,ek]; unfold y at e; unfold tip; grind only)
  have s : Valid 1 ((j+1) :: ones (j+1) (k+1)) := ⟨by omega,o⟩
  have out := nested (integer_model n) (integer_model n) Rat.le_refl (nat_mesh n 0)
    (nat_mesh n 0) v.zero s.zero (Rat.le_of_lt (value_lt v)) (Rat.le_of_lt (value_lt s)) d h
  have r := (integer_test n s).mpr out
  rw [Pilot.Digit.value,ones_value,ek,
    show (n:Rat)+1-(bit (j+1)+(bit (j+1)-bit (exponent x+1))) =
      tip n j+bit (exponent x+1) by unfold tip; have := bit_twice j; grind only] at r
  have c := (gap_exp (tip_mem n j)).1.le r (by grind only)
  by_cases l : exponent x ≤ exponent (tip n j)
  · exact l
  have := bit_lt (show exponent (tip n j)+1 < exponent x+1 by omega)
  grind only

theorem tip_strict {x : Rat} {n j : Nat} (m : Model x) (u : OnMesh x j)
    (lt : x < tip n j) : exponent x < exponent (tip n j) := by
  have localStep (i : Nat) (lo : (i:Rat) ≤ x) (gt : x < tip i j) :
      exponent x < exponent (tip i j) := by
    cases j with
    | zero => unfold tip at gt; rw [bit] at gt; grind only
    | succ j => exact Nat.lt_of_le_of_lt (coarse_cap m u lo gt) (tip_rises i j)
  induction n with
  | zero => exact localStep 0 (by simpa using nonneg m) lt
  | succ n ih =>
    by_cases le : ((n+1:Nat):Rat) ≤ x
    · exact localStep _ le lt
    rw [Rat.natCast_add,Rat.natCast_ofNat] at le
    have l : x ≤ tip n j := by
      have := (((nat_mesh n j).add (OnMesh.one _)).sub u).minimal (by grind only)
      unfold tip; grind only
    have rise := Stretch.wall_double (tip_mem n j)
    rw [show tip n j+1=tip (n+1) j by unfold tip; rw [Rat.natCast_add,Rat.natCast_ofNat]; grind only] at rise
    by_cases eq : x = tip n j
    · rw [eq]; omega
    have := ih (by grind only)
    omega

def tipPoint (n j : Nat) : Point :=
  ⟨tip n j,(tree_iff _).mpr (model_subset_fusible (tip_mem n j))⟩

/-- The minimum of the ordinary gaps whose *left endpoints* are
on the grid. The successors need not be on the grid. -/
theorem grid_minimum (n j : Nat) :
    let u := tipPoint n j
    OnMesh u.val j ∧ u.val < (n:Rat)+1 ∧
    ∀ x : Point, OnMesh x.val j → x.val < (n:Rat)+1 →
      x.val = u.val ∨ 2*spacing u ≤ spacing x := by
  refine ⟨tip_mesh n j,?_,?_⟩
  · change (n:Rat)+1-bit j < (n:Rat)+1
    have := bit_pos j; grind only
  intro x hx lt
  change x.val = tip n j ∨ _
  by_cases e : x.val = tip n j
  · exact .inl e
  right
  have m := (model_eq_fusible _).mpr (ordinary x)
  have s : x.val < tip n j := by
    have := (((nat_mesh n j).add (OnMesh.one _)).sub hx).minimal (by grind only)
    unfold tip at *; grind only
  have := bit_mono (tip_strict m hx s)
  have := bit_twice (exponent (tip n j))
  rw [spacing_eq (tipPoint n j) (gap_exp (tip_mem n j)),spacing_eq x (gap_exp m)]
  change 2*bit (exponent (tip n j)+1) ≤ bit (exponent x.val+1)
  grind

/-- At positive n the height increases by at least two per grid refinement.
Offset both inputs by the same gap in opposite directions. -/
theorem tip_two (n j : Nat) (p : 0 < n) :
    exponent (tip n j)+2 ≤ exponent (tip n (j+1)) := by
  let k := exponent (tip n j)+1
  have d : j+1 < k := by
    have := Stretch.room_nat n
    have := tip_depth n j
    unfold k; omega
  have a : Model ((n:Rat)-bit k) := by
    cases n with
    | zero => omega
    | succ n =>
      rw [Rat.natCast_add,Rat.natCast_ofNat]
      exact tip_mem n k
  have g := (gap_exp (tip_mem n j)).halve
  have y := g.1.2.1
  have e := g.unique (gap_exp y)
  have h := bit_lt d
  have l := bit_pos k
  have := below_unit j
  have := bit_twice j
  change Model (tip n j+bit k) at y
  have f := (Stretch.edge a y (by unfold tip; grind only) (by unfold tip; grind only)
    (x:=tip n (j+1)) (by unfold tip; grind only)).2
  unfold k at f
  omega

theorem wall_exact (n : Nat) :
    exponent ((n:Rat)+1) = exponent (tip n (exponent (n:Rat)+1))+1 := by
  let k := exponent (n:Rat)
  let B : Cell := ⟨n,k,k+1,gap_exp (integer_model n),Nat.le_refl _⟩
  have v : B.Contains ((n:Rat)+1) := by
    have := bit_twice (k+1)
    have := bit_pos (k+1+1)
    simp only [Cell.Contains,Cell.left,Cell.top,Cell.edge,B]
    grind only
  rw [height_step (model_add_one (integer_model n)) (by have := nonneg (integer_model n); grind only),
    A_on B v]
  have a : B.child ((n:Rat)+1) = tip n (k+1) := by
    simp only [Cell.child,Cell.fixed,B,tip]
    have := bit_twice k
    grind only
  rw [a]

theorem tip_mono (n : Nat) {i j : Nat} (le : i ≤ j) :
    exponent (tip n i) ≤ exponent (tip n j) := by
  induction le with
  | refl => exact Nat.le_refl _
  | step l ih => exact Nat.le_trans ih (Nat.le_of_lt (tip_rises n _))

/-- The ambient gap at the upper integer is skipped by the grid minima.
The switching index is the reciprocal gap's binary exponent at the lower integer. -/
theorem tip_switch (n j : Nat) (p : 0 < n) :
    (j ≤ exponent (n:Rat)+1 → exponent (tip n j) < exponent ((n:Rat)+1)) ∧
    (exponent (n:Rat)+1 < j → exponent ((n:Rat)+1) < exponent (tip n j)) := by
  rw [wall_exact]
  constructor
  · intro l; exact Nat.lt_succ_of_le (tip_mono n l)
  · intro l; exact Nat.lt_of_lt_of_le (tip_two n _ p) (tip_mono n l)

/-- Even the finer tip in the preceding unit is beaten by the coarser
tip in the current one. -/
theorem tip_cross (n j : Nat) :
    exponent (tip n (j+1)) < exponent (tip (n+1) j) := by
  let y := tip n (j+1)
  let b := (n:Rat)+1+1-3*bit (j+1)
  have z : Model b := by
    cases j with
    | zero =>
      rw [show b=tip n 1 by unfold b tip; rw [bit,bit]; grind]
      exact tip_mem n 1
    | succ j =>
      have m := tip_mem (n+1) j
      unfold tip at m
      rw [Rat.natCast_add,Rat.natCast_ofNat] at m
      have := bit_twice j
      have := bit_twice (j+1)
      have := below_unit j
      have := bit_pos (j+1)
      exact (Stretch.edge (tip_mem n (j+1)) m (by unfold tip; grind only)
        (by unfold tip; grind only) (x:=b) (by unfold b tip; grind only)).1
  have := bit_twice j
  have := below_unit j
  have := bit_pos j
  exact (Stretch.edge z (tip_mem n (j+1)) (by unfold b tip; grind only)
    (by unfold b tip; grind only) (x:=tip (n+1) j)
    (by unfold b tip; rw [Rat.natCast_add,Rat.natCast_ofNat]; grind only)).2

theorem runner_up {x : Rat} {n j : Nat} (m : Model x) (u : OnMesh x (j+1))
    (lt : x < tip n (j+1)) : exponent x ≤ exponent (tip n j) := by
  by_cases l : (n:Rat) ≤ x
  · exact coarse_cap m u l lt
  cases n with
  | zero => exact False.elim (l (by simpa using nonneg m))
  | succ n =>
    rw [Rat.natCast_add,Rat.natCast_ofNat] at l
    have a : x ≤ tip n (j+1) := by
      have := (((nat_mesh n (j+1)).add (OnMesh.one _)).sub u).minimal (by grind only)
      unfold tip; grind only
    apply Nat.le_trans _ (Nat.le_of_lt (tip_cross n j))
    by_cases eq : x = tip n (j+1)
    · rw [eq]; exact Nat.le_refl _
    exact Nat.le_of_lt (tip_strict m u (by grind only))

theorem grid_second (n j : Nat) :
    let u := tipPoint n (j+1)
    let v := tipPoint n j
    OnMesh v.val (j+1) ∧ v.val < u.val ∧ spacing u < spacing v ∧
    ∀ x : Point, OnMesh x.val (j+1) → x.val < u.val → spacing v ≤ spacing x := by
  refine ⟨(tip_mesh n j).finer (Nat.le_succ _),?_,?_,?_⟩
  · change tip n j < tip n (j+1)
    have := bit_lt (Nat.lt_succ_self j)
    unfold tip; grind only
  · rw [spacing_eq _ (gap_exp (tip_mem n (j+1))),spacing_eq _ (gap_exp (tip_mem n j))]
    exact bit_lt (Nat.succ_lt_succ (tip_rises n j))
  intro x hx l
  have m := (model_eq_fusible _).mpr (ordinary x)
  rw [spacing_eq _ (gap_exp (tip_mem n j)),spacing_eq _ (gap_exp m)]
  exact bit_mono (Nat.succ_le_succ (runner_up (n:=n) m hx l))

/-- The exact point attaining the smallest outgoing gap on the closed grid.
The choice can be made using the spacing at n. -/
theorem closed_grid_minimum (n j : Nat) (p : 0 < n) :
    let u := if bit j ≥ spacing (integerPoint n) then integerPoint (n+1) else tipPoint n j
    OnMesh u.val j ∧ u.val ≤ (n:Rat)+1 ∧
    ∀ x : Point, OnMesh x.val j → x.val ≤ (n:Rat)+1 →
      x.val = u.val ∨ 2*spacing u ≤ spacing x := by
  have cast : ((n+1:Nat):Rat) = (n:Rat)+1 := by grind
  have sw := tip_switch n j p
  have cond : bit j ≥ spacing (integerPoint n) ↔ j ≤ exponent (n:Rat)+1 := by
    rw [spacing_eq (integerPoint n) (gap_exp (integer_model n))]
    change bit (exponent (n:Rat)+1) ≤ bit j ↔ _
    exact ⟨fun l => by
      by_cases h : j ≤ exponent (n:Rat)+1
      · exact h
      have := bit_lt (show exponent (n:Rat)+1 < j by omega)
      grind only,fun l => bit_mono l⟩
  have m := grid_minimum n j
  have ht : spacing (tipPoint n j) = bit (exponent (tip n j)+1) :=
    spacing_eq _ (gap_exp (tip_mem n j))
  have he : spacing (integerPoint (n+1)) = bit (exponent ((n:Rat)+1)+1) := by
    rw [←cast]
    exact spacing_eq _ (gap_exp (integer_model _))
  have edgeval : (integerPoint (n+1)).val = (n:Rat)+1 := cast
  dsimp only
  split
  next h =>
    have l := bit_mono (sw.1 (cond.mp h))
    have a := bit_twice (exponent ((n:Rat)+1))
    refine ⟨nat_mesh _ _,by rw [edgeval]; exact Rat.le_refl,?_⟩
    intro x g b
    by_cases eq : x.val = (integerPoint (n+1)).val
    · exact .inl eq
    right
    rcases m.2.2 x g (by grind only) with e|e
    · rw [show x = tipPoint n j from Subtype.ext e,he,ht]; grind only
    · have := bit_pos (exponent (tip n j)+1)
      rw [ht] at e
      rw [he]; grind only
  next h =>
    refine ⟨m.1,Rat.le_of_lt m.2.1,?_⟩
    intro x g b
    by_cases eq : x.val = (integerPoint (n+1)).val
    · right
      have lt := sw.2 (by have := mt cond.mpr h; omega)
      have := bit_mono lt
      have := bit_twice (exponent (tip n j))
      rw [show x = integerPoint (n+1) from Subtype.ext eq,ht,he]
      grind only
    exact m.2.2 x g (by grind only)
end ENX
