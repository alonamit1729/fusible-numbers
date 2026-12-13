import Pilot.Blocks
import Pilot.Bridge

/-! The prescribed split for the actual digit model. The choice of a
cell is immaterial by Cell.unique. Only A on model points is needed
below 1. -/
namespace Pilot.Digit
open Pilot.Exchange
variable {p q t : Rat}

noncomputable def cell (t : Rat) (h : 1 ≤ t) : Cell :=
  Classical.choose (Cell.exists_cell h)

theorem cell_spec (t : Rat) (h : 1 ≤ t) : (cell t h).Contains t :=
  Classical.choose_spec (Cell.exists_cell h)

noncomputable def A (t : Rat) : Rat :=
  if h : 1 ≤ t then (cell t h).child t else if t = 0 then 0 else 2*t-1

noncomputable def cap (t : Rat) : Rat :=
  if h : 1 ≤ t then (cell t h).cap else 1

def Wall (w : Rat) : Prop := Model (w-1)

theorem A_on (B : Cell) (ht : B.Contains t) : A t = B.child t := by
  have h := B.large ht
  rw [A, dite_eq_left h, ← B.unique ht (cell_spec t h)]

theorem cap_on (B : Cell) (ht : B.Contains t) : cap t = B.cap := by
  have h := B.large ht
  rw [cap, dite_eq_left h, ← B.unique ht (cell_spec t h)]

theorem A_zero : A 0 = 0 := by simp [A, show ¬ (1:Rat) ≤ 0 by decide]

theorem A_small (lt : t < 1) (pos : 0 < t) : A t = 2*t-1 := by
  rw [A, dite_eq_right (by grind only), ite_eq_right (by grind only)]

theorem splitA (mt : Model t) (pos : 0 < t) :
    ∃ c, Model c ∧ Model (A t) ∧ c ≤ A t ∧ A t < c+1 ∧ 2*t = c+A t+1 := by
  by_cases h : 1 ≤ t
  · obtain ⟨B,ht⟩ := Cell.exists_cell h
    rw [A_on B ht]
    exact ⟨B.fixed,B.fixed_mem,(B.affine ht).mp mt,(B.strict ht).1,
      (B.strict ht).2,by unfold Cell.child; grind only⟩
  have lt : t < 1 := by grind only
  rw [A_small lt pos]
  obtain ⟨d,e⟩ := (first_unit lt).mp mt
  cases d with
  | zero => rw [bit] at e; grind only
  | succ d =>
    have eq : 2*t-1 = 1-bit d := by have := bit_twice d; grind only
    have m : Model (2*t-1) := (first_unit (by grind only)).mpr ⟨d,eq⟩
    exact ⟨0,zero_model,m,nonneg m,by grind only,by grind only⟩

theorem positive_split (t : Rat) (mt : Model t) (pos : 0 < t) :
    ∃ c d, Split Model t c d := by
  obtain ⟨c,mc,ma,ca,ac,eq⟩ := splitA mt pos
  exact ⟨c,A t,mc,ma,by grind only,ac,eq⟩

theorem model_subset_fusible (mt : Model t) : Fusible t :=
  model_fusible positive_split mt

theorem model_eq_iff_closure :
    (∀ t, Model t ↔ Fusible t) ↔ ClosedUnderFusion Model :=
  equality_iff_closure positive_split

theorem child_mem (mt : Model t) : Model (A t) := by
  by_cases z : t = 0
  · rwa [z,A_zero,← z]
  have := nonneg mt
  exact (splitA mt (by grind only)).choose_spec.2.1

theorem child_lt (mt : Model t) (pos : 0 < t) : A t < t := by
  obtain ⟨c,_,_,_,_,_⟩ := splitA mt pos
  grind only

theorem modelBlocks : Blocks Model A cap Wall where
  nonneg := nonneg
  child := child_mem
  down := by
    intro p mp
    by_cases z : p = 0
    · rw [z,A_zero]; exact Rat.le_refl
    have := nonneg mp
    have := child_lt mp (by grind only)
    grind only
  strict := child_lt
  small := by
    intro p q mp mq pq q1
    by_cases z : p = 0
    · rw [z,A_zero]; exact nonneg (child_mem mq)
    have := nonneg mp
    rw [A_small (by grind only) (by grind only), A_small q1 (by grind only)]
    grind only
  split := by
    intro p mp pos
    obtain ⟨c,mc,_,ca,ac,eq⟩ := splitA mp pos
    exact ⟨c,mc,ca,ac,eq⟩
  wall := by
    intro q _ h
    obtain ⟨B,ht⟩ := Cell.exists_cell h
    rw [cap_on B ht,Wall,Cell.cap,show B.base+1-1 = B.base by grind only]
    exact B.base_mem
  capLow := by
    intro q _ h
    obtain ⟨B,ht⟩ := Cell.exists_cell h
    rw [cap_on B ht,Cell.cap]
    have := nonneg B.base_mem
    grind only
  capMono := by
    intro p q _ _ h pq
    obtain ⟨B,hp⟩ := Cell.exists_cell h
    obtain ⟨D,hq⟩ := Cell.exists_cell (show 1 ≤ q by grind only)
    rw [cap_on B hp,cap_on D hq,Cell.cap,Cell.cap]
    have := (B.bounds hp).1
    have := D.maximal hq B.base_mem (by grind only)
    grind only
  block := by
    intro q _ h
    obtain ⟨B,hq⟩ := Cell.exists_cell h
    rw [A_on B hq,cap_on B hq]
    refine ⟨B.edge,hq.2,?_,?_,?_⟩
    · have := B.formula q
      have := bit_twice B.d
      unfold Cell.edge
      grind only
    · intro w mw qw
      have := (B.bounds hq).1
      have := B.g.1.le (show Model (w-1) from mw) (by grind only)
      have := bit_pos (B.d+1)
      unfold Cell.edge Cell.top
      grind only
    · intro t qt te
      have ht : B.Contains t := ⟨by have := hq.1; grind only,te⟩
      rw [A_on B ht]
      exact ⟨by unfold Cell.child; grind only,B.affine ht⟩

end Pilot.Digit
