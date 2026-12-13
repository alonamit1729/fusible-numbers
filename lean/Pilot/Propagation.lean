import Pilot.Lifting

/-! Propagating the midpoint and path comparisons. The lower
endpoint may be the left edge. A positive base is needed precisely
in that case to ensure that a limit maps to a limit. -/
namespace Pilot.Digit
open Pilot.Exchange
variable {q a G r : Rat} {d : Nat} {B : Cell}

theorem Cell.at_left (B : Cell) : B.child B.left = B.cap-bit B.d := by
  have h := B.formula B.left
  unfold left at *
  grind only

theorem Cell.limit_forward (B : Cell) (lo : B.left ≤ a) (hi : a ≤ B.edge)
    (pos : 0 < B.base) (lim : Limit Model a) : Limit Model (B.child a) := by
  by_cases e : a = B.left
  · rw [e,B.at_left]
    exact B.cap_sub_limit pos
  exact (B.limit_child ⟨by grind only,hi⟩).mp lim

theorem Descent.aq (S : Descent r q a G d) : a < q := by
  have := bit_pos d
  have := S.sep
  grind only

theorem Descent.mid_step (S : Descent r q a G (d+1))
    (h : B.EndsAt q) (lo : B.left ≤ a) :
    Midpoint (B.child q) (B.child a) (2*G) d := by
  have := h.2
  have := S.aq
  have inside : B.Contains ((q+a)/2) := ⟨by grind,by grind⟩
  have ending : B.EndsAt ((q+a)/2) := ⟨by grind,by grind⟩
  have avg : (B.child q+B.child a)/2 = B.child ((q+a)/2) := by unfold Cell.child; grind
  unfold Midpoint
  rw [avg]
  rcases S.mid with absent|⟨lim,nlim,hole,many⟩
  · exact .inl (fun m => absent ((B.affine inside).mpr m))
  right
  have pos : 0 < B.base := by
    have nn := nonneg B.base_mem
    by_cases e : B.base = 0
    · have mm := (B.support h S.mq S.pos S.small S.supp).base
      unfold Cell.cap at mm
      rw [e] at mm
      have := S.pos
      obtain ⟨j,ej⟩ := (first_unit (by grind only)).mp mm
      have := bit_twice j
      exact False.elim (many (j+1) (by grind only))
    · grind only
  refine ⟨B.limit_forward lo (by grind only) pos lim,
    fun l => nlim ((B.limit_child ending).mpr l),?_,?_⟩
  · have := S.sep
    have := bit_pos (d+1)
    have := bit_twice d
    have hs : B.Contains ((q+a)/2-bit (d+1)/2) := ⟨by grind,by grind⟩
    rw [show B.child ((q+a)/2)-bit d/2 = B.child ((q+a)/2-bit (d+1)/2) by
      unfold Cell.child; grind]
    exact fun m => hole ((B.affine hs).mpr m)
  · intro i eq
    have := bit_twice i
    exact many (i+1) (by grind only)

theorem PathBound.forward (paths : PathBound q a G) (h : B.EndsAt q)
    (lo : B.left ≤ a) (aq : a < q) (pos : 0 < B.base) (inside : B.Contains (q-G)) :
    PathBound (B.child q) (B.child a) (2*G) := by
  intro iso
  have hi := h.2
  have no : ¬ Limit Model a := fun l => iso (B.limit_forward lo (by grind only) pos l)
  obtain ⟨b,ab,free,compare⟩ := paths no
  have lt : b < B.edge := by
    by_cases e : B.edge ≤ b
    · exact False.elim (free _ (by grind only) e B.edge_lim)
    · grind only
  have hb : B.Contains b := ⟨by grind only,lt⟩
  refine ⟨B.child b,by have := B.slope b a; grind only,?_,?_⟩
  · intro t l u lim
    let s := (t+1+B.fixed)/2
    have e : B.child s=t := by unfold Cell.child s; grind
    have := B.slope s a
    have := B.slope b s
    apply free s (by grind only) (by grind only)
    exact (B.limit_child (show B.EndsAt s from ⟨by grind only,by grind only⟩)).mpr (e.symm ▸ lim)
  · intro n
    have c := compare (n+1)
    change path A (n+1) (A (q-G)) ≤ path A n (A b) at c
    rw [A_on B inside,A_on B hb,show B.child (q-G)=B.child q-2*G by
      unfold Cell.child; grind only] at c
    exact c

theorem Descent.step (S : Descent r q a G (d+1)) (h : B.EndsAt q) (lo : B.left ≤ a) :
    Descent r (B.child q) (B.child a) (2*G) d := by
  have L := B.support h S.mq S.pos S.small S.supp
  have wd : B.d ≤ d := by have := L.width; omega
  have := B.end_bounds h
  have qr : B.child q < r := by have := S.upper; grind only
  have hi := h.2
  have := S.aq
  have low := (B.closed_affine lo (by grind only : a ≤ B.edge)).mp S.low
  have slope := B.slope q a
  have dbl := bit_twice d
  have dist : B.child q-B.child a ≤ 1 := by
    have := B.length_eq
    have := bit_twice B.d
    have := below_unit B.d
    grind only
  have mid := S.mid_step h lo
  have nw := midpoint_no_wall S.early qr low (by grind only) dist mid
  have pos : 0 < B.base := by
    have := limit_ge_one L.lim
    have := (B.end_bounds h).2.1
    unfold Cell.cap at this
    by_cases e : B.base ≤ 0
    · apply False.elim
      apply nw
      unfold Wall
      rw [show B.child q-1=0 by grind only]
      exact zero_model
    · grind only
  exact ⟨S.early,qr,L.lim,low,L.image,B.child_mesh wd S.ma,
    by have := S.sep; grind only,dist,by have := S.pos; grind only,
    by have := S.small; grind only,L.supported,mid,S.lift_rules h lo,
    S.paths.forward h lo S.aq pos ⟨by have := L.inside.1; grind only,L.inside.2⟩⟩

end Pilot.Digit
