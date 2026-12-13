import Pilot.Descent
/-! One-step lifting. The conclusions needed from the original transfer
lemma propagate locally. No global inverse or powers of a scale factor
are required. -/
namespace Pilot.Digit
open Pilot.Exchange

variable {q a G r t z : Rat} {d : Nat} {B : Cell}

theorem Cell.length_eq (B : Cell) : B.edge-B.left = bit (B.d+1) := by
  have := bit_twice B.d
  unfold edge left
  grind only

theorem Cell.slope (B : Cell) (t z : Rat) :
    B.child t-B.child z = 2*(t-z) := by unfold child; grind only

theorem Cell.pull (B : Cell) (h : B.EndsAt q) (lo : B.left ≤ a)
    (wd : B.d ≤ d) (ma : OnMesh a (d+1)) (small : G < bit (d+1)) (pos : 0 < G)
    (an : Anchor (B.child q) (B.child a) (2*G) d t) :
    ∃ s, B.child s = t ∧ Anchor q a G (d+1) s := by
  obtain ⟨mt,at',tq,m⟩ := an
  let s := (t+1+B.fixed)/2
  have e : B.child s = t := by unfold child s; grind
  have ms := B.mesh_back wd (show OnMesh (B.child s) d by rwa [e])
  have := B.slope s a
  have := B.slope q s
  have sa := (ms.sub ma).minimal (by grind only)
  have := h.2
  have hs : B.Contains (s-G) := ⟨by grind only,by grind only⟩
  refine ⟨s,e,ms,by grind only,by grind only,(B.affine hs).mpr ?_⟩
  rw [show B.child (s-G)=t-2*G by have := B.slope s (s-G); grind only]
  exact m

theorem Descent.lift_rules (S : Descent r q a G (d+1))
    (h : B.EndsAt q) (lo : B.left ≤ a) :
    Restrictions (B.child q) (B.child a) (2*G) d := by
  have := B.end_index h S.mq
  have wd : B.d < d := by
    by_cases l : B.d < d
    · exact l
    have e : B.d = d := by omega
    have len := B.length_eq
    rw [e] at len
    have := bit_pos (d+1)
    have := S.sep
    have := h.2
    grind only
  have pull := fun {t} (an : Anchor (B.child q) (B.child a) (2*G) d t) =>
    B.pull h lo (by omega) S.ma S.small S.pos an
  have db := bit_twice d
  have idx : d-1+1=d := by omega
  constructor
  · intro t an even
    obtain ⟨s,e,anc⟩ := pull an
    apply S.rules.off anc
    have ev := even.half
    rw [idx,← e,B.slope,show 2*(q-s)/2=q-s by grind] at ev
    exact ev
  · intro t an align
    obtain ⟨s,e,anc⟩ := pull an
    rw [← e] at align
    have ms := B.mesh_back (by omega) align
    rw [idx] at ms
    have := S.rules.room anc ms
    rw [← e,B.slope]
    grind only
  · intro t z at' az zt
    obtain ⟨s,e,anc⟩ := pull at'
    obtain ⟨w,f,anw⟩ := pull az
    have := B.slope s w
    have := S.rules.spacing anc anw (by grind only)
    grind only

end Pilot.Digit
