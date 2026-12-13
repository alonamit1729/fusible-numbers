import Pilot.Deficits

/-! Section 4, cutoff, for every ordered split of a least missing output.
Minimality of the first input enters only at the subsequent exchange. -/
namespace Pilot.Digit
open Pilot.Exchange
variable {r u v f : Rat} {j : Nat}

theorem double_bit {d : Nat} (p : 0 < d) : 2*bit d = bit (d-1) := by
  have h := bit_twice (d-1)
  rw [show d-1+1=d by omega] at h
  grind only

/-- w < b ≤ m/2. Apply the affine test to v with first width m.
The excess K = m-2b+2w is aligned to 2w and hence can be deleted. -/
theorem middle_width (B : Cell) (lo : B.k+1 < j) (hi : j < B.d)
    (pos : 0 < f) (sm : f < bit B.d)
    (mv : Model (B.base+1+bit j-bit B.d-f)) : Model (B.base+1-f) := by
  let K := bit (B.k+1)-2*bit j+2*bit B.d
  have w := double_bit (d := B.d) (by omega)
  have b := double_bit (d := j) (by omega)
  have := bit_mono (show B.k+1 ≤ j-1 by omega)
  have := bit_mono (show B.d-1 ≥ j by omega)
  have := bit_pos B.d
  have nk : 0 ≤ K := by unfold K; grind only
  have mk : OnMesh K (B.d-1) := by
    unfold K
    rw [b,w]
    exact (((OnMesh.bit_self (B.k+1)).finer (by omega)).sub
      ((OnMesh.bit_self (j-1)).finer (by omega))).add (OnMesh.bit_self (B.d-1))
  have bound : K+2*f ≤ bit (B.k+1) := by unfold K; grind only
  have ax := B.g.2.finer (Nat.le_succ _)
  have ay := ax.add (OnMesh.bit_self _)
  have test := block_test (f := K+2*f) B.g.1 ax ay (by grind only) bound
  have out := test.mp (by
    rw [show B.base+bit (B.k+1)+1-(bit (B.k+1)+(K+2*f))/2 =
      B.base+1+bit j-bit B.d-f by unfold K; grind]
    exact mv)
  have mid := (trim_prefix B.base_mem ax mk nk (by grind only) (by grind only) bound out).1
  have last := halve_deficit B.base_mem ax (by grind only) (by grind only) mid
  rwa [show 2*f/2=f by grind] at last

theorem chain_output (B : Cell) (hr : B.Contains r)
    (pair : Split Model r u v) (lo : B.k+1 ≤ j)
    (eq : u = B.base+bit B.k-bit j) : Model r := by
  by_cases left : r = B.left
  · rw [left]; exact B.left_mem
  by_cases first : j = B.k+1
  · have := bit_twice B.k
    exact exclude_first B hr pair (by rw [first] at eq; grind only)
  let f := B.cap - B.child r
  have ran := B.range hr
  have pos : 0 < f := by unfold f; grind only
  have sm : f < bit B.d := by
    have := B.formula r
    have := hr.1
    unfold Cell.left at *
    unfold f
    grind only
  have ev : v = B.base+1+bit j-bit B.d-f := by
    have := pair.2.2.2.2
    unfold f Cell.cap Cell.child Cell.fixed
    grind only
  have m := pair.2.1
  rw [ev] at m
  apply (B.affine hr).mpr
  rw [show B.child r = B.base+1-f by unfold f Cell.cap; grind only]
  by_cases h : j < B.d
  · exact middle_width B (by omega) h pos sm m
  have := bit_twice B.k
  have := bit_mono B.kd
  have := bit_pos j
  apply repay_bit B.base_mem B.g.2 (show B.d ≤ j by omega)
    (by grind only) sm (by grind only)
  rwa [show B.base+1-(bit B.d-bit j+f)=B.base+1+bit j-bit B.d-f by grind only]

theorem cutoff (B : Cell) (hr : B.Contains r) (missing : ¬ Model r)
    (early : Earlier Model r) (pair : Split Model r u v) : B.base+bit B.k < u := by
  have iso := missing_isolated modelClosed missing early pair
  have ne : B.base+bit B.k ≠ u := fun e => iso.2 (e ▸ B.g.nextLimit.2.2.1)
  have lo : B.base < u := by
    have := (B.bounds hr).1
    have := pair.2.2.2.1
    have := pair.2.2.2.2
    grind only
  by_cases cut : B.base+bit B.k < u
  · exact cut
  obtain ⟨i,eq⟩ := B.g.exhaust iso.1 (by grind only) (by grind only)
  cases i with
  | zero => rw [chain_zero] at eq; grind only
  | succ i =>
    exact False.elim (missing (chain_output B hr pair (j := B.k+(i+1)) (by omega) eq))

theorem after_cutoff (H : Minimal Model r u v) (B : Cell) (hr : B.Contains r) :
    B.base + bit B.k < u ∧ 1 < u ∧ v < B.cap ∧
    ∃ D : Cell, D.Contains v ∧ D.fixed < u ∧
      (∀ n, path A (n+1) u ≤ path A n D.fixed) ∧ bit D.d ≤ bit (exponent u) := by
  have cut := cutoff B hr H.missing H.earlier H.pair
  have := limit_ge_one B.g.nextLimit.2.2.1
  obtain ⟨D,hv,du,paths,ineq⟩ := concreteExchange H B hr cut
  have vc : v < B.cap := by
    have h := (B.bounds hr).2
    unfold Cell.top at h
    have := H.pair.2.2.2.2
    have := bit_twice B.k
    unfold Cell.cap
    grind only
  have ed : exponent u ≤ D.d := by
    by_cases e : exponent u ≤ D.d
    · exact e
    have := bit_mono (show D.d+1 ≤ exponent u by omega)
    grind only
  exact ⟨cut,by grind only,vc,D,hv,du,paths,bit_mono ed⟩

end Pilot.Digit
