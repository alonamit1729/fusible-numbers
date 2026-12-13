import Pilot.Successor
import Pilot.Bridge

/-! The affine correspondence on each half-open block. -/
namespace Pilot.Digit
open Pilot.Exchange

variable {x y t f : Rat} {k d : Nat}

theorem Dyadic.add (a : Dyadic x) (b : Dyadic y) : Dyadic (x+y) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,g⟩ := b
  exact ⟨i+j,(h.finer (by omega)).add (g.finer (by omega))⟩

theorem Dyadic.sub (a : Dyadic x) (b : Dyadic y) : Dyadic (x-y) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,g⟩ := b
  exact ⟨i+j,(h.finer (by omega)).sub (g.finer (by omega))⟩

theorem model_dyadic (m : Model x) : Dyadic x := by
  obtain ⟨n,hn⟩ := m
  induction n with
  | zero =>
    rw [Stage] at hn
    rw [hn]; exact ⟨0,OnMesh.integer 0 0⟩
  | succ n ih =>
    rw [Stage] at hn
    rcases hn with h | ⟨w,v,_,rfl⟩
    · exact ih h
    rcases last_cases w with rfl | ⟨u,d,rfl⟩
    · refine ⟨0,?_⟩
      rw [value,show (n:Rat)+1-0 = (n:Rat)+1 by grind only]
      simpa [Rat.intCast_natCast] using OnMesh.integer ((n:Int)+1) 0
    · exact ⟨d,(mesh_iff v).mpr (Nat.le_refl _)⟩

theorem valid_half {v : List Nat} (h : Valid d v) : Valid (d+1) (v.map Nat.succ) := by
  induction v generalizing d with
  | nil => exact True.intro
  | cons i is ih => exact ⟨Nat.succ_le_succ h.1,ih h.2⟩

theorem value_half (v : List Nat) : 2 * value (v.map Nat.succ) = value v := by
  induction v with
  | nil => rw [List.map_nil,value]; grind only
  | cons i is ih =>
    rw [List.map_cons,value,value]
    have := bit_twice i
    grind only

/-- Compensate one extra doubling by shifting all remaining positions. -/
theorem run_half (v : List Nat) (p : Nat) (a : Rat) :
    Run Model a (p+1) (v.map Nat.succ) ↔ Run Model a p v := by
  induction v generalizing p a with
  | nil => simp [Run]
  | cons i is ih =>
    rw [List.map_cons,Run,Run]
    simp only [List.map_eq_nil_iff,Nat.succ_sub_succ_eq_sub,ih]

theorem one_bit_below (m : Model x) (aligned : OnMesh x d) :
    Model (x+1-bit d) := by
  have v : Valid 0 [d] := ⟨Nat.zero_le _,True.intro⟩
  have eq : value [d] = bit d := by rw [value,value,Rat.add_zero]
  have h := (model_test m aligned v (by rw [eq]; grind only)).mpr (Or.inl rfl)
  rwa [eq] at h

/-- If y immediately follows x and both are aligned to w, moving from
the deficit f below x+1 to (w+f)/2 below y+1 preserves membership.
At f = w use the singleton word on each side. -/
theorem block_test (s : Succ x y) (ax : OnMesh x d) (ay : OnMesh y d)
    (pos : 0 < f) (le : f ≤ bit d) :
    Model (y+1-(bit d+f)/2) ↔ Model (x+1-f) := by
  by_cases edge : f = bit d
  · rw [edge,show (bit d+bit d)/2=bit d by grind]
    exact iff_of_true (one_bit_below s.1 ay) (one_bit_below s.2.1 ax)
  by_cases ex : Model (y+1-(bit d+f)/2) ∨ Model (x+1-f)
  case neg => exact ⟨fun h => False.elim (ex (.inl h)),fun h => False.elim (ex (.inr h))⟩
  have df : Dyadic f := by
    rcases ex with m | m
    · have u := (model_dyadic (model_add_one s.1)).sub (model_dyadic m)
      have h := (u.add u).sub (show Dyadic (bit d) from ⟨d,OnMesh.bit_self d⟩)
      rwa [show y+1-(y+1-(bit d+f)/2)+(y+1-(y+1-(bit d+f)/2))-bit d = f by grind] at h
    · have h := (model_dyadic (model_add_one s.2.1)).sub (model_dyadic m)
      rwa [show x+1-(x+1-f) = f by grind only] at h
  have b := bit_mono (Nat.zero_le d)
  rw [bit] at b
  obtain ⟨v,hv,ev⟩ := expansion df (by grind only) (by grind only)
  have fine : Valid (d+1) v := by
    rcases tail_alternatives (d := d) (v := v) (by grind only) hv with e | e
    · rw [e,value,value,Rat.add_zero] at ev; grind only
    · exact e
  let w := (d+1) :: v.map Nat.succ
  have hw : Valid 0 w := ⟨Nat.zero_le _,valid_half fine⟩
  have ew : value w = (bit d+f)/2 := by
    have := value_half v
    have := bit_twice d
    unfold w
    rw [value]
    grind
  have hy : 0 < y := by have := s.2.2.1; have := nonneg s.2.1; grind only
  have test := model_test s.1 ay hw (by grind)
  have other := model_test s.2.1 ax hv (by grind only)
  rw [ew] at test
  rw [ev] at other
  rw [test,other]
  exact (run_pred s.2 hy 0 (d+1) (v.map Nat.succ)).trans (run_half v 0 x)

end Pilot.Digit
