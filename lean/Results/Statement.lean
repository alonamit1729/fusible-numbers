import Results.Interpolation

/-! End-to-end statement of the representation theorem. The statement
uses the finite trees, the gap in their ordered set, and the original
prescription with the successors of ordinary fusible numbers. -/
namespace ENX
open Pilot Pilot.Digit

def PrescribedTree : Tree → Prop
  | .leaf => True
  | .join l r => PrescribedTree l ∧ PrescribedTree r ∧
      (if ENX.value (.join l r) < 1 then ENX.value l = 0
       else Allowed Fusible (ENX.value (.join l r)) (ENX.value l) (ENX.value r))

theorem canonical_prescribed {t : Tree} (ht : legal t) (c : Canonical t) :
    PrescribedTree t := by
  induction t with
  | leaf => trivial
  | join l r il ir =>
    let y := ENX.value (.join l r)
    have sy : 2*y = ENX.value l+ENX.value r+1 := by unfold y; rw [ENX.value]; grind
    have a : ENX.value r = A y := c.2.2
    refine ⟨il ht.1 c.1,ir ht.2.1 c.2.1,?_⟩
    split
    next low =>
      have pos : 0 < y := by
        have := nonneg (tree_model ht.1)
        have := nonneg (tree_model ht.2.1)
        grind only
      rw [A_small low pos] at a
      grind only
    next high =>
      obtain ⟨B,h⟩ := Cell.exists_cell (show 1 ≤ y from Rat.not_lt.mp high)
      rw [A_on B h] at a
      have left : ENX.value l = B.fixed := by unfold Cell.child at a; grind only
      have gm : HasGap Fusible B.base (bit (B.k+1)) :=
        ⟨model_subset_fusible B.base_mem,bit_pos _,model_subset_fusible B.g.1.1,
          fun z hz => B.g.1.le ((model_eq_fusible _).mpr hz)⟩
      let j := B.d-(B.k+1)
      have dj : B.k+(j+1) = B.d := by unfold j; have := B.kd; omega
      have ew : bit (B.k+1) / (2:Rat)^j = bit B.d := by
        rw [Pilot.width,dj]
      have st : Steps Fusible B.base (j+1) (ENX.value l) := by
        have e : ENX.value l = chain B.base B.k (j+1) := by
          rw [left,chain,dj]; rfl
        rw [e]
        exact chain_steps B.g model_subset_fusible
          (fun z fz _ => (model_eq_fusible z).mpr fz) _
      have range := B.range h
      unfold Cell.cap at range
      refine ⟨_,_,gm,j,?_⟩
      dsimp only
      rw [ew]
      unfold Cell.Contains Cell.left Cell.edge Cell.top at h
      have := bit_twice B.d
      change B.base+1+bit (B.k+1)-bit B.d ≤ y ∧ y < _ ∧ _
      exact ⟨by grind only,by grind,st,by grind only,by grind only,ht.2.2,rfl⟩

/-- The lower cutoff is stated as two inequalities with no rounding
conventions. The upper cutoff H is itself witnessed by a prescribed tree. -/
theorem representation_heights (x : Point) :
    ∃ H : Nat, (∃ t, legal t ∧ PrescribedTree t ∧ ENX.value t = x.val ∧ height t = H) ∧
      spacing x = 1/(2:Rat)^(H+1) ∧
      ∀ h : Nat, Attains x.val h ↔
        (∃ z : Int, x.val = (z:Rat) * (1/(2:Rat)^h)) ∧ 2*x.val ≤ (h:Rat) ∧ h ≤ H := by
  have mx := (model_eq_fusible _).mpr (ordinary x)
  obtain ⟨t,ht,ct,et,h⟩ := canonical_exists mx
  refine ⟨exponent x.val,⟨_,ht,canonical_prescribed ht ct,et,h⟩,?_,?_⟩
  · rw [spacing_eq x (gap_exp mx),bit_formula]
  · intro i
    rw [height_interval,OnMesh,bit_formula]

end ENX
