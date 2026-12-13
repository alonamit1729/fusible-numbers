import Results.Gaps

/-! Tree heights in the unified article. We derive maximality from the
model successor law, keeping the definition of height independent. -/
namespace ENX
open Pilot Pilot.Digit

def height : Tree → Nat
  | .leaf => 0
  | .join l r => max (height l) (height r) + 1

def Attains (x : Rat) (h : Nat) : Prop :=
  ∃ t, legal t ∧ ENX.value t = x ∧ height t = h

theorem tree_model {t : Tree} (h : legal t) : Model (ENX.value t) :=
  (model_eq_fusible _).mpr ((tree_iff _).mp ⟨t,h,rfl⟩)

theorem tree_bounds (t : Tree) :
    OnMesh (ENX.value t) (height t) ∧ 2*ENX.value t ≤ (height t:Rat) := by
  induction t with
  | leaf => exact ⟨OnMesh.integer 0 0,by change 2*(0:Rat) ≤ ((0:Nat):Rat); grind⟩
  | join l r il ir =>
    have ml := Nat.le_max_left (height l) (height r)
    have mr := Nat.le_max_right (height l) (height r)
    refine ⟨(((il.1.finer ml).add (ir.1.finer mr)).add (OnMesh.one _)).half,?_⟩
    have := il.2
    have := ir.2
    have := Rat.natCast_le_natCast.mpr ml
    have := Rat.natCast_le_natCast.mpr mr
    rw [ENX.value,height]
    grind

theorem raise_left {a b : Rat} {h : Nat}
    (ma : OnMesh a h) (mb : OnMesh b h)
    (ab : a < b+1) (ba : b < a+1)
    (p : Model (a+bit (h+1))) (q : Model b) :
    Model ((a+b+1)/2 + bit (h+1+1)) := by
  have := ((mb.add (OnMesh.one h)).sub ma).minimal (by grind only)
  have := bit_twice h
  have := bit_pos (h+1)
  have := bit_twice (h+1)
  exact modelClosure ⟨p,q,by grind only,by grind only,by grind⟩

theorem tree_raise (t : Tree) (ht : legal t) :
    Model (ENX.value t + bit (height t+1)) := by
  induction t with
  | leaf =>
    change Model (0+bit 1)
    exact (gap_exp zero_model).1.1 |> fun h => by rwa [exponent_zero] at h
  | join l r il ir =>
    rw [legal,strict_distance] at ht
    obtain ⟨hl,hr,ab,ba⟩ := ht
    rw [ENX.value,height]
    by_cases h : height r ≤ height l
    · rw [Nat.max_eq_left h]
      exact raise_left (tree_bounds l).1 ((tree_bounds r).1.finer h) ab ba (il hl) (tree_model hr)
    · have le : height l ≤ height r := by omega
      rw [Nat.max_eq_right le,Rat.add_comm (ENX.value l) (ENX.value r)]
      exact raise_left (tree_bounds r).1 ((tree_bounds l).1.finer le) ba ab (ir hr) (tree_model hl)

theorem height_upper {t : Tree} (ht : legal t) : height t ≤ exponent (ENX.value t) := by
  have := bit_pos (height t+1)
  have := (gap_exp (tree_model ht)).1.le (tree_raise t ht) (by grind only)
  by_cases h : height t ≤ exponent (ENX.value t)
  · exact h
  have := bit_lt (show exponent (ENX.value t)+1 < height t+1 by omega)
  grind only

theorem height_step {x : Rat} (mx : Model x) (pos : 0 < x) :
    exponent x = exponent (A x) + 1 := by
  by_cases h : 1 ≤ x
  · obtain ⟨B,hx⟩ := Cell.exists_cell h
    let y := x + bit (exponent x + 1)
    have sxy : Succ x y := (gap_exp mx).1
    have hy : B.Contains y := by
      obtain ⟨u,mu,xu,ue⟩ := B.edge_lim _ hx.2
      have := sxy.le mu xu
      have := sxy.2.2.1
      have := hx.1
      exact ⟨by grind only,by grind only⟩
    obtain ⟨_,s,eq⟩ := B.transfer hy sxy
    have same := s.unique (gap_exp (child_mem mx)).1
    have := bit_twice (exponent (A x)+1)
    have h' : bit (exponent x+1) = bit (exponent (A x)+1+1) := by
      unfold y at eq same
      grind only
    exact Nat.succ.inj (bit_inj h')
  · have iso : Exchange.Isolated Model x :=
      ⟨mx,fun lim => h (limit_ge_one lim)⟩
    exact (modelPrecision.step iso pos).2.1

/-- Every fork follows the prescribed right child. The left child is
then fixed by the sum. The zero leaf has no condition. -/
def Canonical : Tree → Prop
  | .leaf => True
  | .join l r => Canonical l ∧ Canonical r ∧ ENX.value r = A (ENX.value (.join l r))

theorem canonical_exists {x : Rat} (mx : Model x) :
    ∃ t, legal t ∧ Canonical t ∧ ENX.value t = x ∧ height t = exponent x := by
  let P := fun y => ∃ t, legal t ∧ Canonical t ∧ ENX.value t = y ∧ height t = exponent y
  change P x
  apply Classical.byContradiction
  intro fail
  obtain ⟨y,my,bad,least⟩ := modelOrdered (fun y => ¬ P y) ⟨x,mx,fail⟩
  have ih : ∀ z, Model z → z < y → P z := by
    intro z mz zy
    apply Classical.byContradiction
    intro miss
    have := least z mz miss
    grind only
  apply bad
  by_cases h : y = 0
  · subst y
    exact ⟨.leaf,trivial,trivial,rfl,exponent_zero.symm⟩
  have := nonneg my
  have pos : 0 < y := by grind only
  obtain ⟨c,mc,ma,ca,ac,e⟩ := splitA my pos
  obtain ⟨l,hl,cl,el,_⟩ := ih c mc (by grind only)
  obtain ⟨r,hr,cr,er,htr⟩ := ih _ ma (by grind only)
  have ht : legal (.join l r) :=
    ⟨hl,hr,(strict_distance _ _).mpr ⟨by grind only,by grind only⟩⟩
  have val : ENX.value (.join l r) = y := by rw [ENX.value,el,er]; grind
  refine ⟨_,ht,⟨cl,cr,by rw [val,er]⟩,val,?_⟩
  have bound := height_upper ht
  rw [val] at bound
  have step := height_step my pos
  rw [height] at bound ⊢
  omega

theorem maximum_height (x : Point) :
    ∃ t, legal t ∧ Canonical t ∧ ENX.value t = x.val ∧
    spacing x = bit (height t+1) ∧
    ∀ u, legal u → ENX.value u = x.val → height u ≤ height t := by
  have mx := (model_eq_fusible _).mpr (ordinary x)
  obtain ⟨t,ht,ct,et,h⟩ := canonical_exists mx
  refine ⟨t,ht,ct,et,by rw [h]; exact spacing_eq x (gap_exp mx),?_⟩
  intro u hu eu
  have b := height_upper hu
  rwa [h,←eu]

end ENX
