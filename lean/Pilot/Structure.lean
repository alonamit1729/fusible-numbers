import Pilot.Application

/-! A rational, guarded-model counterpart of the structural results
in the streamlined proof, Theorem 3.2 and Corollary 3.4. The argument
uses the existing Lean digit development. It does not assume fusion
closure. Mesh index d means step 2^(-d), including the unit mesh. -/
namespace Pilot.Digit
open Pilot.Exchange

variable {x t g : Rat} {d : Nat}

/-- S2. For positive isolated x the exponent defined by its outgoing
gap is precisely the least exponent of a grid containing x. -/
theorem isolated_mesh (i : Isolated Model x) (pos : 0 < x) :
    0 < exponent x ∧ (∀ j, OnMesh x j ↔ exponent x ≤ j) ∧
    Pred Model x (x-bit (exponent x)) ∧
    Succ x (x+bit (exponent x+1)) := by
  obtain ⟨n,u,k,v,a,e⟩ := isolatedWord i.1 pos i.2
  have p := (modelPrecision.step i pos).2.2
  have q : Pred Model x (x-bit (k+1)) := by
    have iso := i.2
    rw [e] at iso ⊢
    exact isolatedPredecessor v a iso
  have eq := pred_unique p q
  have ex : exponent x = k+1 := bit_inj (by grind only)
  refine ⟨by omega,?_,p,(gap_exp i.1).1⟩
  intro j
  rw [ex,e]
  exact mesh_iff v

/-- If a nonnegative mesh point is absent, the empty gap around it
has both endpoints on that same mesh. Therefore no model point is
strictly closer than one step. -/
theorem round_near (mt : Model t) (mg : OnMesh g d) (ng : 0 ≤ g)
    (lo : g-bit d < t) (hi : t < g+bit d) : Model g := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨a,ma,ag,best⟩ := modelFloor ng
  obtain ⟨k,h⟩ := gap_exists ma
  have lt : a < g := by
    have ne : a ≠ g := fun e => miss (e ▸ ma)
    grind only
  have gt : g < a+bit (k+1) := by
    by_cases le : a+bit (k+1) ≤ g
    · have := best _ h.1.1 le
      have := bit_pos (k+1)
      grind only
    · grind only
  have kd : k+1 < d := by
    by_cases le : d ≤ k+1
    · have := ((mg.finer le).sub (h.2.finer (Nat.le_succ _))).minimal
        (by grind only)
      grind only
    · omega
  have am := h.2.finer (show k ≤ d by omega)
  have bm := am.add ((OnMesh.bit_self (k+1)).finer (by omega))
  have := (mg.sub am).minimal (by grind only)
  have := (bm.sub mg).minimal (by grind only)
  have := h.1.le mt (by grind only)
  grind only

/-- A strict upper rounding is a limit. -/
theorem round_up_limit (mt : Model t) (mg : OnMesh g d)
    (lo : g-bit d < t) (lt : t < g) : Limit Model g := by
  have := nonneg mt
  have := bit_pos d
  have m := round_near mt mg (by grind only) lo (by grind only)
  apply Classical.byContradiction
  intro iso
  obtain ⟨_,mesh,p,_⟩ := isolated_mesh ⟨m,iso⟩ (by grind only)
  have := bit_mono ((mesh d).mp mg)
  have := p.2.2 _ mt lt
  grind only

/-- S3, including the power 1 and the largest admissible power. -/
theorem limit_sub_bit (lim : Limit Model x) (ax : OnMesh x d) :
    Model (x-bit d) := by
  have pos : 0 < x := by have := limit_ge_one lim; grind only
  have := ax.minimal pos
  have := bit_pos d
  obtain ⟨t,mt,lo,hi⟩ := lim (x-bit d) (by grind only)
  exact round_near mt (ax.sub (OnMesh.bit_self d))
    (by grind only) (by grind only) (by grind only)

/-- Corollary 3.4. The witnesses are the two mesh neighbours of t.
They coincide when t already lies on the grid. -/
theorem mesh_rounding (mt : Model t) (d : Nat) :
    ∃ a b, OnMesh a d ∧ OnMesh b d ∧ Model a ∧ Model b ∧
      a ≤ t ∧ t < a+bit d ∧ b-bit d < t ∧ t ≤ b ∧
      (t < b → Limit Model b) := by
  let z := (t / bit d).floor
  let a := (z:Rat)*bit d
  have am : OnMesh a d := ⟨z,rfl⟩
  have pos := bit_pos d
  have le : a ≤ t := by
    have h := Rat.floor_le (t / bit d)
    apply Classical.byContradiction
    intro n
    have l : t / bit d < (z:Rat) := (Rat.div_lt_iff pos).mpr (Rat.not_le.mp n)
    exact Rat.not_le.mpr l h
  have hi : t < a+bit d := by
    have l := (Rat.div_lt_iff pos).mp (Rat.lt_floor_add_one (t / bit d))
    rw [Rat.intCast_add,Rat.intCast_one,Rat.add_mul,Rat.one_mul] at l
    exact l
  have na : 0 ≤ a := by
    have := nonneg mt
    by_cases h : a < 0
    · have ax : OnMesh 0 d := OnMesh.integer 0 d
      have := (ax.sub am).minimal (by grind only)
      grind only
    · grind only
  have ma := round_near mt am na (by grind only) hi
  by_cases eq : a = t
  · exact ⟨a,a,am,am,ma,ma,le,hi,by grind only,by grind only,by grind only⟩
  have bm := am.add (OnMesh.bit_self d)
  have low : a+bit d-bit d < t := by grind only
  have lim := round_up_limit mt bm low hi
  exact ⟨a,a+bit d,am,bm,ma,modelClosed lim,le,hi,low,by grind only,fun _ => lim⟩

/-- The structural facts in one place. Rational closure means that
each rational approached from below belongs to the model. -/
structure ModelStructure : Prop where
  ordered : OrderedSet Model
  closed : ∀ {x}, Limit Model x → Model x
  unit : ∀ {x : Rat}, x < 1 → (Model x ↔ ∃ j, x = 1-bit j)
  integers : ∀ n : Nat, Limit Model ((n:Rat)+1)
  isolated : ∀ {x}, Isolated Model x → 0 < x →
    0 < exponent x ∧ (∀ j, OnMesh x j ↔ exponent x ≤ j) ∧
    Pred Model x (x-bit (exponent x)) ∧ Succ x (x+bit (exponent x+1))
  subtract : ∀ {x d}, Limit Model x → OnMesh x d → Model (x-bit d)
  wallTest : ∀ {x D}, Model x → Dyadic D → 0 ≤ D →
    (∃ e, OnMesh x e ∧ D ≤ bit e) → (Model (x+1-D) ↔ AcceptValue x D)
  wall : ∀ {x}, Model x → Model (x+1) ∧ Limit Model (x+1)

theorem model_structure : ModelStructure where
  ordered := modelOrdered
  closed := modelClosed
  unit := first_unit
  integers := integer_limit
  isolated := isolated_mesh
  subtract := limit_sub_bit
  wallTest := arbitrary_test
  wall := fun mx => ⟨model_add_one mx,wall_limit mx⟩

end Pilot.Digit
