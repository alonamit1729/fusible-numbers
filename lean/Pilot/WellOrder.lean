import Pilot.Bridge

/-! Well-ordering of ordinary fusibles. The good initial segments
have well-ordered union. A first obstruction could be obtained by
minimizing sums of good children, but cannot itself be bad. -/
namespace Pilot
open Exchange

private def Good (x : Rat) : Prop :=
  Fusible x ∧ OrderedSet (fun y => Fusible y ∧ y ≤ x)

private theorem goodOrdered : OrderedSet Good := by
  rintro P ⟨x,gx,px⟩
  obtain ⟨y,⟨fy,yx⟩,⟨gy,py⟩,low⟩ :=
    gx.2 (fun t => Good t ∧ P t) ⟨x,⟨gx.1,Rat.le_refl⟩,gx,px⟩
  refine ⟨y,gy,py,?_⟩
  intro z gz pz
  by_cases h : z ≤ x
  · exact low z ⟨gz.1,h⟩ ⟨gz,pz⟩
  · grind only

private theorem extend_good {x : Rat} (fx : Fusible x)
    (prev : ∀ y, Fusible y → y < x → Good y) : Good x := by
  refine ⟨fx,?_⟩
  rintro P ⟨a,⟨fa,ax⟩,pa⟩
  by_cases ex : ∃ z, Good z ∧ z < x ∧ P z
  · obtain ⟨z,gz,⟨zx,pz⟩,low⟩ := goodOrdered (fun z => z < x ∧ P z) ex
    refine ⟨z,⟨gz.1,by grind only⟩,pz,?_⟩
    rintro y ⟨fy,_⟩ py
    by_cases h : y < x
    · exact low y (prev y fy h) ⟨h,py⟩
    · grind only
  · refine ⟨a,⟨fa,ax⟩,pa,?_⟩
    rintro y ⟨fy,_⟩ py
    by_cases h : y < x
    · exact False.elim (ex ⟨y,prev y fy h,h,py⟩)
    · grind only

theorem fusible_nonneg {x : Rat} (fx : Fusible x) : 0 ≤ x := by
  induction fx with
  | zero => exact Rat.le_refl
  | fuse => grind

private theorem bad_below {x : Rat} (fx : Fusible x) (bad : ¬ Good x) :
    ∃ a b, Good a ∧ Good b ∧ (∃ t, Split Good t a b ∧ ¬ Good t) ∧ a+b+1 ≤ 2*x := by
  induction fx with
  | zero =>
    exact False.elim (bad (extend_good .zero fun y fy lt => by
      have := fusible_nonneg fy; grind only))
  | fuse a b fa fb ab ba ia ib =>
    by_cases ga : Good a
    · by_cases gb : Good b
      · exact ⟨a,b,ga,gb,⟨_,⟨ga,gb,ab,ba,by grind⟩,bad⟩,by grind⟩
      · obtain ⟨u,v,gu,gv,e,le⟩ := ib gb
        exact ⟨u,v,gu,gv,e,by grind⟩
    · obtain ⟨u,v,gu,gv,e,le⟩ := ia ga
      exact ⟨u,v,gu,gv,e,by grind⟩

private theorem fusible_good {x : Rat} (fx : Fusible x) : Good x := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,b,ga,gb,e,_⟩ := bad_below fx bad
  obtain ⟨u,v,gu,gv,⟨t,⟨_,_,uv,vu,eq⟩,ng⟩,low⟩ :=
    minimumPair goodOrdered (fun i j => ∃ t, Split Good t i j ∧ ¬ Good t)
      ⟨a,b,ga,gb,e⟩
  have ft : Fusible t := by
    rw [show t = (u+v+1)/2 by grind]
    exact .fuse u v gu.1 gv.1 uv vu
  apply ng
  apply extend_good ft
  intro y fy lt
  apply Classical.byContradiction
  intro ny
  obtain ⟨i,j,gi,gj,h,le⟩ := bad_below fy ny
  have := low i j gi gj h
  grind only

theorem fusibleOrdered : OrderedSet Fusible := by
  rintro P ⟨x,fx,px⟩
  obtain ⟨y,gy,py,low⟩ := goodOrdered P ⟨x,fusible_good fx,px⟩
  exact ⟨y,gy.1,py,fun z fz pz => low z (fusible_good fz) pz⟩

end Pilot
