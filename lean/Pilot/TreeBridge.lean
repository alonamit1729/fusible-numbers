import Pilot.TreeSpec
import Pilot.Target

/-! Both directions of the statement comparison, before proving closure.
The only order theorem used for existence is well-order of ordinary fusibles. -/
namespace ENX
open Pilot

theorem strict_distance (x y : Rat) :
    (x-y).abs < 1 ↔ x < y+1 ∧ y < x+1 := by
  by_cases h : 0 ≤ x-y
  · rw [Rat.abs_of_nonneg h]; grind only
  · rw [Rat.abs_of_nonpos (show x-y ≤ 0 by grind only)]; grind only

theorem tree_iff (x : Rat) : F x ↔ Fusible x := by
  constructor
  · rintro ⟨t,h,rfl⟩
    induction t with
    | leaf => exact .zero
    | join l r il ir =>
      rw [legal,strict_distance] at h
      exact .fuse _ _ (il h.1) (ir h.2.1) h.2.2.1 h.2.2.2
  · intro fx
    induction fx with
    | zero => exact ⟨.leaf, trivial, rfl⟩
    | fuse a b _ _ ab ba ia ib =>
      obtain ⟨l,hl,rfl⟩ := ia
      obtain ⟨r,hr,rfl⟩ := ib
      exact ⟨.join l r,⟨hl,hr,(strict_distance _ _).mpr ⟨ab,ba⟩⟩,rfl⟩

theorem ordinary (x : Point) : Fusible x.val := (tree_iff _).mp x.property

theorem next_spec (x : Point) : Next x (s x) := by
  have fx := ordinary x
  have large := Fusible.fuse _ _ fx fx (by grind only) (by grind only)
  obtain ⟨y,fy,xy,best⟩ :=
    fusibleOrdered (fun t => x.val < t) ⟨_,large,by grind⟩
  have ex : ∃ y, Next x y :=
    ⟨⟨y,(tree_iff _).mpr fy⟩,xy,fun z => best _ (ordinary z)⟩
  unfold s
  rw [dite_eq_left ex]
  exact Classical.choose_spec ex

theorem steps_iter (x : Point) (n : Nat) : Steps Fusible x.val n (iter x n).val := by
  induction n with
  | zero => exact ⟨ordinary x,rfl⟩
  | succ n ih =>
    rw [Steps,iter]
    have h := next_spec (iter x n)
    refine ⟨_,ih,ordinary _,ordinary _,h.1,?_⟩
    intro t ft lt
    by_cases e : (iter x n).val < t
    · have ne : (s (iter x n)).val ≤ t := h.2 ⟨t,(tree_iff _).mpr ft⟩ e
      grind only
    · grind only

theorem gap (x : Point) : HasGap Fusible x.val ((s x).val-x.val) := by
  have h := next_spec x
  have := h.1
  unfold HasGap
  rw [show x.val+((s x).val-x.val)=(s x).val by grind only]
  exact ⟨ordinary x,by grind only,ordinary _,fun y fy => h.2 ⟨y,(tree_iff _).mpr fy⟩⟩

theorem width_succ (x : Point) (j : Nat) :
    width x (j+1) = ((s x).val-x.val)/(2:Rat)^j := by
  unfold width
  rw [Rat.pow_succ]
  grind

theorem endpoints (x : Point) (j : Nat) :
    let m := (s x).val-x.val
    let w := m/(2:Rat)^j
    width x (j+1) = w ∧ ell x (j+1) = x.val+1+m-w ∧
      ell x (j+1+1) = x.val+1+m-w/2 := by
  dsimp only [ell]
  rw [width_succ,width_succ,Rat.pow_succ]
  grind

theorem statement_iff : Statement ↔ Pilot.Conjecture71 := by
  constructor
  · intro H x m gm j r fr w lo hi
    let X : Point := ⟨x,(tree_iff _).mpr gm.1⟩
    have h := next_spec X
    have xy : x < (s X).val := h.1
    have le := gm.2.2.2 _ (ordinary (s X)) xy
    have ge : (s X).val ≤ x+m :=
      h.2 ⟨x+m,(tree_iff _).mpr gm.2.2.1⟩ (by change x < x+m; have := gm.2.1; grind only)
    have me : (s X).val-X.val = m := by change (s X).val-x=m; grind only
    obtain ⟨we,el,er⟩ := endpoints X j
    rw [me] at we el er
    obtain ⟨z,zl,zh,leg,eq⟩ := H.2 X (j+1) (by omega) ⟨r,(tree_iff _).mpr fr⟩
      (by rw [el]; exact lo) (by rw [er]; exact hi)
    rw [we] at zl
    obtain ⟨az,za⟩ := (strict_distance _ _).mp leg
    change r = _ at eq
    exact ⟨_,z.val,steps_iter X (j+1),⟨ordinary _,ordinary z,az,za,by grind⟩,zl,zh⟩
  · intro H
    refine ⟨next_spec,?_⟩
    rintro x (_|j) hn r lo hi
    · omega
    obtain ⟨we,el,er⟩ := endpoints x j
    rw [el] at lo
    rw [er] at hi
    obtain ⟨a,z,st,⟨_,fz,az,za,eq⟩,zl,zh⟩ := H _ _ (gap x) j _ (ordinary r) lo hi
    have ea := st.unique (steps_iter x (j+1))
    rw [we,← ea]
    exact ⟨⟨z,(tree_iff _).mpr fz⟩,zl,zh,(strict_distance _ _).mpr ⟨az,za⟩,by
      change r.val = (a+z+1)/2; grind⟩

end ENX
