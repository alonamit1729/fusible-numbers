import Pilot.Interval
import Pilot.Order

/-! How the two halves of the pilot fit together. -/
namespace Pilot
open Digit Exchange

/-- The two strict inequalities spell out the absolute value condition.
This is a local rational definition, independent of the digit model. -/
inductive Fusible : Rat → Prop where
  | zero : Fusible 0
  | fuse (a b : Rat) : Fusible a → Fusible b → a < b+1 → b < a+1 →
      Fusible ((a+b+1)/2)

def ClosedUnderFusion (M : Rat → Prop) : Prop :=
  ∀ {t x y}, Split M t x y → M t

/-- The easy inclusion needs only the prescribed split at positive
points. It does not require any of the block or exponent hypotheses. -/
theorem model_fusible
    (split : ∀ t, Model t → 0 < t → ∃ c d, Split Model t c d)
    {x : Rat} (hx : Model x) : Fusible x := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨t,mt,nt,low⟩ := modelOrdered (fun t => ¬ Fusible t) ⟨x,hx,bad⟩
  have tp : 0 < t := by
    have := (stage_bounds mt.choose_spec).1
    have ne : t ≠ 0 := fun h => nt (h.symm ▸ Fusible.zero)
    grind only
  obtain ⟨c,d,mc,md,cd,dc,eq⟩ := split t mt tp
  have smaller : ∀ a, Model a → a < t → Fusible a := by
    intro a ma lt
    apply Classical.byContradiction
    intro na
    have := low a ma na
    grind only
  apply nt
  have ht : t = (c+d+1)/2 := by
    have : 2*((c+d+1)/2) = c+d+1 := by grind
    grind only
  rw [ht]
  exact .fuse c d (smaller c mc (by grind only)) (smaller d md (by grind only)) cd dc

theorem equality_iff_closure
    (split : ∀ t, Model t → 0 < t → ∃ c d, Split Model t c d) :
    (∀ t, Model t ↔ Fusible t) ↔ ClosedUnderFusion Model := by
  constructor
  · rintro iff t a b ⟨ma,mb,ab,ba,eq⟩
    apply (iff t).mpr
    have ht : t = (a+b+1)/2 := by
      have : 2*((a+b+1)/2) = a+b+1 := by grind
      grind only
    rw [ht]
    exact .fuse a b ((iff a).mp ma) ((iff b).mp mb) ab ba
  · intro close t
    refine ⟨model_fusible split,?_⟩
    intro ht
    induction ht with
    | zero => exact zero_model
    | fuse a b _ _ ab ba ma mb =>
      exact close (x := a) (y := b) ⟨ma,mb,ab,ba,by grind⟩

/-- At a missing output, approximation of either input from below
would approximate the output by earlier legal fusions. -/
theorem missing_isolated {M : Rat → Prop} {r u v : Rat}
    (closed : ∀ {x}, Limit M x → M x)
    (missing : ¬ M r) (early : Earlier M r) (pair : Split M r u v) :
    Isolated M u := by
  obtain ⟨mu,mv,uv,vu,eq⟩ := pair
  refine ⟨mu,?_⟩
  intro lim
  apply missing
  apply closed
  intro t lt
  have get : ∃ w, M w ∧ v-1 < w ∧ 2*t-v-1 < w ∧ w < u := by
    by_cases h : v-1 ≤ 2*t-v-1
    · obtain ⟨w,mw,h₁,h₂⟩ := lim (2*t-v-1) (by grind only)
      exact ⟨w,mw,by grind only⟩
    · obtain ⟨w,mw,h₁,h₂⟩ := lim (v-1) (by grind only)
      exact ⟨w,mw,by grind only⟩
  obtain ⟨w,mw,lo,hi,wu⟩ := get
  let s := (w+v+1)/2
  have hs : 2*s = w+v+1 := by unfold s; grind
  exact ⟨s,early mw mv (by grind only) (by grind only) hs (by grind only),
    by grind only,by grind only⟩

end Pilot
