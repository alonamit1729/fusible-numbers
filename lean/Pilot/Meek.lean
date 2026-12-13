import Pilot.Target

/-! The tree interpretation and the potential ambiguity about which
successors to use. All proofs here precede the proof of modelClosure. -/
namespace Pilot
open Digit Exchange

/-- Allowed last step, indexed by the set S in which successors are read.
No membership condition on the output is imposed. -/
def Allowed (S : Rat → Prop) (r a z : Rat) : Prop :=
  ∃ x m, HasGap S x m ∧ ∃ j : Nat,
    let w := m/(2:Rat)^j
    x+1+m-w ≤ r ∧ r < x+1+m-w/2 ∧ Steps S x (j+1) a ∧
    x+1-w ≤ z ∧ z < x+1 ∧ (a-z).abs < 1 ∧ r = (a+z+1)/2

/-- A finite tree, with the elementary chain as the base cases. -/
inductive Meek : Rat → Prop where
  | base (j : Nat) : Meek (1-bit j)
  | join {r a z} : Meek a → Meek z → Allowed Fusible r a z → Meek r

theorem meek_fusible {r : Rat} (h : Meek r) : Fusible r := by
  induction h with
  | base j =>
    exact model_subset_fusible ((first_unit (by have := bit_pos j; grind only)).mpr ⟨j,rfl⟩)
  | @join r a z _ _ h ia iz =>
    obtain ⟨x,m,g,j,_,_,_,_,_,lt,e⟩ := h
    have leg : a < z+1 ∧ z < a+1 := by
      by_cases s : 0 ≤ a-z
      · rw [Rat.abs_of_nonneg s] at lt; grind only
      · rw [Rat.abs_of_nonpos (show a-z ≤ 0 by grind only)] at lt; grind only
    rw [e]
    exact .fuse a z ia iz leg.1 leg.2

/-- X can use its own successors, the ordinary ones, or those of any
intermediate S. Below the least omission the required successors agree. -/
theorem equality_by_initial_segment (closed : ClosedUnderFusion Model)
    {X S : Rat → Prop} (xs : ∀ t, X t → S t) (sf : ∀ t, S t → Fusible t)
    (base : ∀ j, X (1-bit j))
    (build : ∀ r a z, X a → X z → Allowed S r a z → X r) :
    ∀ r, Model r ↔ X r := by
  have eq := model_eq_iff_closure.mpr closed
  have sm : ∀ t, S t → Model t := fun t h => (eq t).mpr (sf t h)
  intro t
  refine ⟨?_,fun h => sm t (xs t h)⟩
  intro mt
  apply Classical.byContradiction
  intro nt
  obtain ⟨r,mr,nr,least⟩ := modelOrdered (fun t => ¬ X t) ⟨t,mt,nt⟩
  have low : ∀ a, Model a → a < r → X a := by
    intro a ma lt
    exact Classical.byContradiction fun bad => (by have := least a ma bad; grind only)
  by_cases small : r < 1
  · obtain ⟨j,e⟩ := (first_unit small).mp mr
    exact nr (e.symm ▸ base j)
  obtain ⟨B,h⟩ := Cell.exists_cell (show 1 ≤ r by grind only)
  have br := (B.bounds h).1
  have bs : S B.base := xs _ (low _ B.base_mem (by grind only))
  have gm : HasGap S B.base (bit (B.k+1)) := by
    have := bit_mono (Nat.zero_le B.k)
    rw [bit] at this
    have := bit_twice B.k
    exact ⟨bs,bit_pos _,xs _ (low _ B.g.1.1 (by grind only)),
      fun y hy => B.g.1.le (sm _ hy)⟩
  let j := B.d-(B.k+1)
  have ew : bit (B.k+1) / (2:Rat)^j = bit B.d := by
    rw [width,show B.k+(j+1) = B.d by unfold j; have := B.kd; omega]
  have st : Steps S B.base (j+1) B.fixed := by
    have e : B.fixed = chain B.base B.k (j+1) := by
      unfold Cell.fixed
      rw [chain_formula,ew]
      have := bit_twice B.k
      grind only
    rw [e]
    have u := bit_mono (Nat.zero_le B.k)
    rw [bit] at u
    have below : ∀ n, S (chain B.base B.k n) := fun n =>
      xs _ (low _ (B.g.chain_succ n).2.1 (by have := bit_pos (B.k+n); unfold chain; grind only))
    suffices ∀ n, Steps S B.base n (chain B.base B.k n) from this _
    intro n
    induction n with
    | zero => exact ⟨bs,chain_zero⟩
    | succ i ih =>
      have s := B.g.chain_succ i
      exact ⟨_,ih,below _,below _,s.2.2.1,fun c sc => s.2.2.2 _ (sm _ sc)⟩
  have range := B.range h
  unfold Cell.cap at range
  have strict := B.strict h
  have xa := low _ B.fixed_mem (by grind only)
  have xz := low _ ((B.affine h).mp mr) (by grind only)
  apply nr
  apply build _ _ _ xa xz
  refine ⟨_,_,gm,j,?_⟩
  dsimp only
  rw [ew]
  unfold Cell.Contains Cell.left Cell.edge Cell.top at h
  have := bit_twice B.d
  refine ⟨by grind only,by grind,st,range.1,range.2,?_,by unfold Cell.child; grind⟩
  rw [Rat.abs_of_nonpos (by grind only)]
  grind only

end Pilot
