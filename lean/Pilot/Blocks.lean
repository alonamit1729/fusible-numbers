import Pilot.Affine

/-! The half-open blocks of the rational model. Every parameter d is
an absolute binary exponent. The first block has d = k+1. -/
namespace Pilot.Digit
open Pilot.Exchange

variable {x t q : Rat} {k d : Nat}

theorem band {f : Rat} (pos : 0 < f) (le : f ≤ bit k) :
    ∃ d, k ≤ d ∧ bit (d+1) < f ∧ f ≤ bit d := by
  obtain ⟨m,km,h⟩ := fine_bit pos k
  induction m with
  | zero =>
    have := bit_mono km
    grind only
  | succ m ih =>
    by_cases a : f ≤ bit m
    · have : k ≤ m := by
        by_cases b : k ≤ m
        · exact b
        · have : k = m+1 := by omega
          subst k
          grind only
      exact ⟨m,this,h,a⟩
    · have : k ≤ m := by
        by_cases b : k ≤ m
        · exact b
        · have : k = m+1 := by omega
          subst k
          grind only
      exact ih this (by grind only)

structure Cell where
  base : Rat
  k : Nat
  d : Nat
  g : Gap base k
  kd : k+1 ≤ d

namespace Cell
variable (B : Cell)

def cap := B.base + 1
def top := B.base + bit (B.k+1) + 1
def left := B.top - bit B.d
def edge := B.top - bit (B.d+1)
def fixed := B.base + bit B.k - bit B.d
def child (r : Rat) := 2*r - 1 - B.fixed
def Contains (r : Rat) := B.left ≤ r ∧ r < B.edge

theorem base_mem : Model B.base := B.g.1.2.1

theorem bounds (ht : B.Contains t) : B.base+1 ≤ t ∧ t < B.top := by
  have := bit_mono B.kd
  have := bit_pos (B.d+1)
  unfold Contains left edge top at ht
  unfold top
  grind only

theorem large (ht : B.Contains t) : 1 ≤ t := by
  have := nonneg B.base_mem
  have := (B.bounds ht).1
  grind only

theorem maximal (ht : B.Contains t) (mx : Model x) (h : x+1 ≤ t) : x ≤ B.base := by
  by_cases a : B.base < x
  · have := B.g.1.le mx a
    have lt := (B.bounds ht).2
    unfold top at lt
    grind only
  · grind only

theorem fixed_mem : Model B.fixed := by
  have eq : B.fixed = chain B.base B.k (B.d-B.k) := by
    unfold fixed chain
    rw [Nat.add_sub_of_le (show B.k ≤ B.d by have := B.kd; omega)]
  rw [eq]
  exact (B.g.chain_succ _).2.1

theorem fixed_pos : 0 < B.fixed := by
  have := bit_lt (show B.k < B.d from B.kd)
  have := nonneg B.base_mem
  unfold fixed
  grind only

theorem formula (r : Rat) :
    B.cap - B.child r = 2*(B.top - r) - bit B.d := by
  have := bit_twice B.k
  unfold cap child top fixed
  grind only

theorem range (ht : B.Contains t) :
    B.cap - bit B.d ≤ B.child t ∧ B.child t < B.cap := by
  have := B.formula t
  have := bit_twice B.d
  unfold Contains left edge at ht
  grind only

theorem strict (ht : B.Contains t) :
    B.fixed ≤ B.child t ∧ B.child t < B.fixed+1 := by
  have := B.range ht
  have := bit_lt (show B.k < B.d from B.kd)
  have b := bit_mono (Nat.zero_le B.k)
  rw [bit] at b
  unfold fixed
  unfold cap at *
  grind only

theorem affine (ht : B.Contains t) : Model t ↔ Model (B.child t) := by
  have lim := B.range ht
  have ax := B.g.2.finer (show B.k ≤ B.d by have := B.kd; omega)
  have ay := (B.g.2.finer (Nat.le_succ _)).add (OnMesh.bit_self (B.k+1))
  have eq := B.formula t
  have test := block_test (f := B.cap - B.child t) B.g.1 ax (ay.finer B.kd)
    (by grind only) (by grind only)
  change Model (B.top - (bit B.d + (B.cap-B.child t))/2) ↔
    Model (B.cap - (B.cap-B.child t)) at test
  rwa [show B.top - (bit B.d + (B.cap-B.child t))/2 = t by grind,
    show B.cap - (B.cap-B.child t) = B.child t by grind only] at test

theorem exists_cell (h : 1 ≤ t) : ∃ B : Cell, B.Contains t := by
  obtain ⟨x,mx,le,best⟩ := modelFloor (x := t-1) (by grind only)
  obtain ⟨k,g⟩ := gap_exists mx
  have pos : 0 < x + bit (k+1) + 1 - t := by
    by_cases a : x + bit (k+1) ≤ t-1
    · have := best _ g.1.1 a
      have := bit_pos (k+1)
      grind only
    · grind only
  obtain ⟨d,kd,lo,hi⟩ := band (k := k+1) pos (by grind only)
  refine ⟨⟨x,k,d,g,kd⟩,?_⟩
  change x + bit (k+1) + 1 - bit d ≤ t ∧ t < x + bit (k+1) + 1 - bit (d+1)
  grind only

theorem unique {D : Cell} (ht : B.Contains t) (hd : D.Contains t) : B = D := by
  have eb := Rat.le_antisymm (D.maximal hd B.base_mem (B.bounds ht).1)
    (B.maximal ht D.base_mem (D.bounds hd).1)
  have ek := B.g.unique (show Gap B.base D.k by rw [eb]; exact D.g)
  have et : B.top = D.top := by unfold top; rw [eb,ek]
  have ed : B.d = D.d := by
    unfold Contains left edge at ht hd
    by_cases l : B.d < D.d
    · have := bit_mono (show B.d+1 ≤ D.d from l)
      grind only
    by_cases r : D.d < B.d
    · have := bit_mono (show D.d+1 ≤ B.d from r)
      grind only
    omega
  cases B; cases D; simp_all only

end Cell
end Pilot.Digit
