import Pilot.Overlay

/-! Numeric forms of deletion and the single carry comparison. -/
namespace Pilot.Digit
variable {x f K : Rat} {k d j : Nat}

theorem deficit_dyadic (mx : Model x) (m : Model (x+1-f)) : Dyadic f := by
  have h := (model_dyadic (model_add_one mx)).sub (model_dyadic m)
  rwa [show x+1-(x+1-f) = f by grind only] at h

theorem below_unit (k : Nat) : bit k ≤ 1 := by
  have h := bit_mono (Nat.zero_le k)
  rwa [bit] at h

theorem finer_word {v : List Nat} (hv : Valid 0 v) (h : value v < bit d) :
    Valid (d+1) v := by
  rcases tail_alternatives (d := d) (by grind only : value v ≤ bit d) hv with e|e
  · rw [e,value,value] at h; grind only
  · exact e

/-- At an aligned state, a coarse mesh prefix can be deleted. If the
prefix is nonzero, it can also be replaced by the mesh unit. -/
theorem trim_prefix (mx : Model x) (ax : OnMesh x k)
    (mk : OnMesh K d) (nk : 0 ≤ K) (nf : 0 ≤ f) (sm : f < bit d)
    (le : K+f ≤ bit k) (m : Model (x+1-(K+f))) :
    Model (x+1-f) ∧ (0 < K → Model (x+1-(bit d+f))) := by
  have df := deficit_dyadic mx m
  have sub := df.sub (show Dyadic K from ⟨d,mk⟩)
  rw [show K+f-K = f by grind only] at sub
  obtain ⟨E,ve,ee,src⟩ := (arbitrary_test mx df (by grind only) ⟨k,ax,le⟩).mp m
  have := below_unit k
  obtain ⟨F,vf,ef⟩ := expansion sub nf (by grind only)
  have pull : ∀ D, Valid 0 D → Dom 0 0 E D → value D ≤ bit k →
      Model (x+1-value D) := by
    intro D vd dom bd
    exact (model_test mx ax vd bd).mpr
      (nested mx mx Rat.le_refl ax ax ve vd (by grind only) bd dom src)
  constructor
  · rw [← ef]
    exact pull F vf (drop_coarse ve vf mk nk (by grind only) (by grind only)) (by grind only)
  · intro pos
    have := mk.minimal pos
    have vd : Valid 0 (d::F) := ⟨Nat.zero_le _,finer_word vf (by grind only)⟩
    have dom := keep_one_coarse ve vf mk pos (by grind only) (by grind only)
    have dst := pull _ vd dom (by rw [value]; grind only)
    rwa [value,ef] at dst

/-- Replacing a subtracted power by a larger power. The small deficit
can cross the smaller power. No assumption on the number of carries. -/
theorem repay_bit (mx : Model x) (ax : OnMesh x k) (dj : d ≤ j)
    (nf : 0 ≤ f) (sm : f < bit d) (le : bit d-bit j+f ≤ bit k)
    (m : Model (x+1-(bit d-bit j+f))) : Model (x+1-f) := by
  have bd := bit_mono dj
  by_cases h : f < bit j
  · exact (trim_prefix mx ax (((OnMesh.bit_self d).finer dj).sub (OnMesh.bit_self j))
      (by grind only) nf h le m).1
  have df := deficit_dyadic mx m
  have dg := df.sub (show Dyadic (bit d) from ⟨d,OnMesh.bit_self d⟩)
  rw [show bit d-bit j+f-bit d = f-bit j by grind only] at dg
  have ff := dg.add (show Dyadic (bit j) from ⟨j,OnMesh.bit_self j⟩)
  rw [show f-bit j+bit j=f by grind only] at ff
  have := bit_pos j
  have := below_unit d
  obtain ⟨G,vg,eg⟩ := expansion dg (by grind only) (by grind only)
  obtain ⟨F,vf,ef⟩ := expansion ff nf (by grind only)
  have vs : Valid 0 (d::G) := ⟨Nat.zero_le _,finer_word vg (by grind only)⟩
  have es : value (d::G) = bit d-bit j+f := by rw [value]; grind only
  have dom := carry_dom (j := j) (d := d) vg vf (by grind only) (by grind only)
  have src := (model_test mx ax vs (by grind only)).mp (by rwa [es])
  have dst := nested mx mx Rat.le_refl ax ax vs vf (by grind only) (by grind only) dom src
  rw [← ef]
  exact (model_test mx ax vf (by grind only)).mpr dst

end Pilot.Digit
