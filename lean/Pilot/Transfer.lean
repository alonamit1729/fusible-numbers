import Pilot.LimitTransfer

/-! Transfer from an intermediate support point.
Oddness of a multiple of w is expressed by its residue on the 2w grid. -/
namespace Pilot.Digit
open Pilot.Exchange
variable {r u v Q y c ξ T : Rat} {B D : Cell}

theorem Cell.nonwall_transfer (B : Cell) (mt : OnMesh (T+1) (B.d+1))
    (nw : ¬ Wall (T+1)) (lt : T < B.base+bit (B.k+1))
    (pf : 0 < B.deficit r) (sf : B.deficit r < bit B.d)
    (m : Model (T+1-B.deficit r/2)) : Model (B.cap-B.deficit r) := by
  have := bit_twice B.d
  have lim := round_up_limit m mt (by grind) (by grind)
  obtain ⟨L,h⟩ := Cell.end_exists lim nw
  have data := L.support h mt (by grind) (by grind) m
  have cl := (L.end_bounds h).1
  unfold Cell.cap at cl
  have le : L.base ≤ B.base := by
    by_cases l : B.base < L.base
    · have := B.g.1.le L.base_mem l; grind only
    · grind only
  have w := data.width
  have := bit_mono (show L.d ≤ B.d by omega)
  have supp := data.base
  rw [show 2*(B.deficit r/2) = B.deficit r by grind] at supp
  exact move_deficit L.base_mem B.base_mem le L.base_mesh B.base_mesh
    (by grind only) (by grind only) (by grind only) supp

structure TransferData (B : Cell) (Q y c ξ T : Rat) : Prop where
  member : Model T
  lower : T ≤ B.base
  none : ∀ z, T < z → z ≤ B.base → ¬ Limit Model z
  align : OnMesh T (B.d-1)
  sum : ξ+y = 2*T+c
  shift : Q-ξ = 2*(B.base-T)+bit B.k-bit B.d
  odd : OnMesh (Q-ξ+bit B.d) (B.d-1)
  off : ¬ OnMesh (Q-ξ) (B.d-1)

theorem Projection.transfer (P : Projection B D r u v Q y c)
    (grid : OnMesh ξ B.d) (lo : y < ξ) (hi : ξ < Q) (ms : Model (ξ-(Q-u))) :
    TransferData B Q y c ξ ((ξ+y-c)/2) := by
  let T := (ξ+y-c)/2
  have sum : ξ+y = 2*T+c := by unfold T; grind
  have shift : Q-ξ = 2*(B.base-T)+bit B.k-bit B.d := by
    have := P.sum; grind only
  have ac : OnMesh c B.d := by
    rcases P.carry with h|h
    · rw [h]; exact OnMesh.integer 0 _
    · rw [h]; exact OnMesh.bit_self _
  have atT : OnMesh T (B.d+1) := ((grid.add P.my).sub ac).half
  have lo' := (grid.sub P.my).minimal (by grind only)
  have hi' := (P.mq.sub grid).minimal (by grind only)
  have sep := P.sep
  have pb := P.first
  have pj := P.second
  have eq := P.pair.pair.2.2.2.2
  have := P.deficits
  have earlier : Model (T+1-B.deficit r/2) :=
    P.pair.earlier ms P.pair.pair.2.1 (by grind only) (by grind only)
      (by grind) (by grind)
  obtain ⟨pf,sf,bad⟩ := B.missing_deficit P.outBlock P.pair.missing
  have := bit_twice B.k
  have := bit_pos B.d
  have lt : T < B.base+bit (B.k+1) := by grind only
  have m : Model T := by
    by_cases h : Wall (T+1)
    · unfold Wall at h
      rwa [show T+1-1=T by grind only] at h
    exact False.elim (bad (B.nonwall_transfer (atT.add (OnMesh.one _)) h lt pf sf earlier))
  have lower : T ≤ B.base := by
    by_cases h : B.base < T
    · have := B.g.1.le m h; grind only
    · grind only
  have none : ∀ z, T < z → z ≤ B.base → ¬ Limit Model z := by
    intro z tz zx lim
    exact bad (limit_transfer m atT B.base_mem B.base_mesh lim tz zx pf sf earlier)
  obtain ⟨i,g,ik⟩ := earlier_mesh m B.g lower none
  have kd := B.kd
  have co : B.k ≤ B.d-1 := by omega
  have align := g.2.finer (show i ≤ B.d-1 by omega)
  have a := (B.g.2.finer co).sub align
  have odd : OnMesh (Q-ξ+bit B.d) (B.d-1) := by
    rw [show Q-ξ+bit B.d = (B.base-T)+(B.base-T)+bit B.k by grind only]
    exact (a.add a).add ((OnMesh.bit_self _).finer co)
  refine ⟨m,lower,none,align,sum,shift,odd,?_⟩
  intro even
  have := (odd.sub even).minimal (by grind only)
  have := bit_lt (show B.d-1 < B.d by omega)
  grind only

end Pilot.Digit
