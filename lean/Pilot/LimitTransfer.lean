import Pilot.Projection

/-! If half a deficit is accepted at T, an intervening limit allows
the full deficit. We round the limit upwards to the grid of x. -/
namespace Pilot.Digit
open Pilot.Exchange
variable {z T x f : Rat} {d k : Nat}

theorem half_tail_dom {i : Nat} {v : List Nat} (h : Valid (i+1) v) :
    Dom 0 0 ((i::v).map Nat.succ) v := by
  induction v generalizing i with
  | nil => exact True.intro
  | cons j js ih =>
    rw [List.map_cons]
    exact ⟨by have := h.1; omega,ih h.2⟩

theorem recover_at_limit (mt : Model T) (atT : OnMesh T (d+1))
    (lim : Limit Model z) (az : OnMesh z d) (lt : T < z)
    (pos : 0 < f) (sm : f < bit d) (m : Model (T+1-f/2)) :
    Model (z+1-f) := by
  have dy := deficit_dyadic mt m
  have df := dy.add dy
  rw [show f/2+f/2=f by grind] at df
  obtain ⟨F,hF,eq⟩ := expansion df (by grind only) (by have := below_unit d; grind only)
  cases F with
  | nil => rw [value] at eq; grind only
  | cons i v =>
    have di := (finer_word hF (d := d) (by grind only)).1
    have gap := ((az.finer (Nat.le_succ _)).sub atT).minimal (by grind only)
    have := bit_mono di
    have zi := az.finer (show d ≤ i by omega)
    have dest := limit_sub_bit lim zi
    have hd := zi.sub (OnMesh.bit_self i)
    have eh : value ((i::v).map Nat.succ) = f/2 := by
      have := value_half (i::v)
      grind
    have vh := (valid_half hF).zero
    have bh : value ((i::v).map Nat.succ) ≤ bit (d+1) := by
      have := bit_twice d; grind
    have src := (model_test mt atT vh bh).mp (by rwa [eh])
    have tail := nested mt dest (by grind only) atT hd vh hF.2.zero bh
      (by have := value_lt hF.2; grind only) (half_tail_dom hF.2) src
    have run := (run_limit lim (by have := limit_ge_one lim; grind only)
      0 i v dest).mpr tail
    rw [← eq]
    exact (model_test (modelClosed lim) az hF (by grind only)).mpr run

theorem limit_transfer (mt : Model T) (atT : OnMesh T (d+1))
    (mx : Model x) (ax : OnMesh x d) (lim : Limit Model z) (lt : T < z) (le : z ≤ x)
    (pos : 0 < f) (sm : f < bit d) (m : Model (T+1-f/2)) :
    Model (x+1-f) := by
  obtain ⟨_,a,_,ma,_,sa,_,_,lo,hi,al⟩ := mesh_rounding (modelClosed lim) d
  have ax' : a ≤ x := by
    by_cases h : x < a
    · have := (ma.sub ax).minimal (by grind only)
      grind only
    · grind only
  have la : Limit Model a := by
    by_cases e : a = z
    · rwa [e]
    exact al (by grind only)
  have out := recover_at_limit mt atT la ma (by grind only) pos sm m
  exact move_deficit sa mx ax' ma ax (by grind only) (by grind only) (by grind only) out

theorem earlier_mesh (mt : Model T) (gx : Gap x k) (le : T ≤ x)
    (none : ∀ z, T < z → z ≤ x → ¬ Limit Model z) :
    ∃ i, Gap T i ∧ i ≤ k := by
  obtain ⟨i,g⟩ := gap_exists mt
  have lt : x < T+bit i := by
    by_cases h : T+bit i ≤ x
    · exact False.elim (none _ g.nextLimit.1 h g.nextLimit.2.2.1)
    · grind only
  obtain ⟨j,e⟩ := g.exhaust gx.1.2.1 le lt
  have eq := gx.unique (show Gap x (i+j) by rw [e]; exact g.chain_gap j)
  exact ⟨i,g,by omega⟩

end Pilot.Digit
