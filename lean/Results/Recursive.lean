import Results.Search

/-! The corrected Table 3 recursion in the unified paper, Section 15.
We use the inequalities defining a ceiling power of two instead of logs. -/
namespace ENX.Recursive
open Pilot Pilot.Digit Scan

def Width (f : Rat) (d : Nat) := bit (d+1) < f ∧ f ≤ bit d
def fixed (y : Rat) (d : Nat) := y + 1/(y.den:Rat) - bit d

inductive Eval : Rat → Rat → Prop where
  | neg : r < 0 → Eval r 0
  | small : 0 ≤ r → r < 1 → Width (1-r) d → Eval r (1-bit (d+1))
  | step : 1 ≤ r → Eval (r-1) y → Width (y+1-r) d →
      Eval (2*r-fixed y d-1) z → Eval r ((fixed y d+z+1)/2)

variable {r y z f : Rat} {d j : Nat} {B : Cell}

theorem Width.unique (a : Width f d) (b : Width f j) : d = j := by
  unfold Width at *
  by_cases l : d < j
  · have := bit_mono (show d+1 ≤ j from l)
    grind only
  by_cases h : j < d
  · have := bit_mono (show j+1 ≤ d from h)
    grind only
  omega

theorem Width.exists (p : 0 < f) (h : f ≤ 1) : ∃ d, Width f d := by
  obtain ⟨d,_,lo,hi⟩ := band (k:=0) p h
  exact ⟨d,lo,hi⟩

theorem small (w : Width (1-r) d) : strict r = 1-bit (d+1) := by
  obtain ⟨lo,hi⟩ := w
  apply (strict_ok _).unique
  refine ⟨(first_unit (by have := bit_pos (d+1); grind only)).mpr ⟨_,rfl⟩,
    show r < _ by grind only,?_⟩
  intro t m h
  change r < t at h
  by_cases a : t < 1-bit (d+1)
  · have := (first_pred d).2.2 _ m a
    grind only
  · grind only

theorem parent (h : B.Contains r) : strict (r-1) = B.base+bit (B.k+1) := by
  have high := (B.bounds h).2
  have low := (B.bounds h).1
  unfold Cell.top at high
  exact (strict_ok _).unique ⟨B.g.1.1,show r-1 < _ by grind only,fun t mt l =>
    B.g.1.le mt (by change r-1 < t at l; grind only)⟩

theorem param (h : B.Contains r) : Width (strict (r-1)+1-r) B.d := by
  rw [parent h]
  unfold Cell.Contains Cell.left Cell.edge Cell.top at h
  unfold Width
  grind only

theorem fixed_eq (h : B.Contains r) (w : Width (strict (r-1)+1-r) d) :
    fixed (strict (r-1)) d = B.fixed := by
  have p := strict_ok (r-1)
  have pr : 0 < strict (r-1) := by
    have l : r-1 < strict (r-1) := p.2.1
    have := B.large h
    grind only
  have pred := Search.reset_pred p p.2.1 pr
  have gap := B.g.1.2
  rw [← parent h] at gap
  have eq := pred_unique pred gap
  unfold Search.reset at eq
  have := parent h
  have := bit_twice B.k
  rw [w.unique (param h)]
  unfold fixed Cell.fixed
  grind only

theorem stays (h : B.Contains r) : B.Contains (strict r) := by
  obtain ⟨t,m,rt,te⟩ := B.edge_lim _ h.2
  have p := strict_ok r
  have le := p.2.2 _ m rt
  have gt : r < strict r := p.2.1
  have := h.1
  exact ⟨by grind only,by grind only⟩

theorem commute (h : B.Contains r) : strict (B.child r) = B.child (strict r) := by
  have q := stays h
  have p := strict_ok r
  have gt : r < strict r := p.2.1
  apply (strict_ok _).unique
  refine ⟨(B.affine q).mp p.1,show B.child r < _ by unfold Cell.child; grind only,?_⟩
  intro t mt lt
  change B.child r < t at lt
  by_cases ne : t < B.child (strict r)
  · let u := (B.fixed+t+1)/2
    have ru : r < u := by unfold u; unfold Cell.child at lt; grind only
    have us : u < strict r := by unfold u; unfold Cell.child at ne; grind only
    have hu : B.Contains u := ⟨by have := h.1; grind only,by have := q.2; grind only⟩
    have eq : B.child u = t := by unfold u Cell.child; grind only
    have mu := (B.affine hu).mpr (eq.symm ▸ mt)
    have := p.2.2 _ mu ru
    grind only
  · grind only


/-- Both recursive outputs decrease strictly. The two last inputs are
fusible and strictly less than one apart, even at the left endpoint. -/
theorem corrected (hr : 1 ≤ r) (w : Width (strict (r-1)+1-r) d) :
    let y := strict (r-1)
    let c := fixed y d
    let z := strict (2*r-c-1)
    y < strict r ∧ z < strict r ∧ F c ∧ F z ∧ c ≤ z ∧ z < c+1 ∧
      strict r = (c+z+1)/2 := by
  obtain ⟨B,h⟩ := Cell.exists_cell hr
  have q := stays h
  dsimp only
  rw [fixed_eq h w,show 2*r-B.fixed-1 = B.child r by unfold Cell.child; grind only,
    commute h]
  have ylt : strict (r-1) < strict r := by
    rw [parent h]
    have := (B.bounds q).1
    have := bit_lt (show 0 < B.k+1 by omega)
    rw [bit] at this
    grind only
  obtain ⟨lo,hi⟩ := B.strict q
  refine ⟨ylt,?_,(model_tree _).mp B.fixed_mem,
    (model_tree _).mp ((B.affine q).mp (strict_ok r).1),lo,hi,?_⟩
  · unfold Cell.child at hi ⊢
    grind only
  · unfold Cell.child
    grind only

theorem Eval.correct (g : Eval r z) : strict r = z := by
  induction g with
  | neg h => exact (strict_ok _).unique ⟨zero_model,h,fun _ m _ => nonneg m⟩
  | small _ _ w => exact ENX.Recursive.small w
  | step hr _ w _ iy iz =>
    rw [← iy] at w iz ⊢
    rw [← iz]
    exact (corrected hr w).2.2.2.2.2.2

theorem total (r : Rat) : Eval r (strict r) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨t,_,⟨u,e,fail⟩,low⟩ := modelOrdered
    (fun t => ∃ u, strict u = t ∧ ¬ Eval u (strict u))
    ⟨_,(strict_ok r).1,r,rfl,bad⟩
  have recurs : ∀ v, strict v < strict u → Eval v (strict v) := by
    intro v lt
    apply Classical.byContradiction
    intro no
    have := low _ (strict_ok v).1 ⟨v,rfl,no⟩
    grind only
  apply fail
  by_cases neg : u < 0
  · have h := Eval.neg neg
    rwa [h.correct]
  by_cases hu : u < 1
  · obtain ⟨d,w⟩ := Width.exists (f:=1-u) (by grind only) (by grind only)
    rw [small w]
    exact .small (by grind only) hu w
  have ge : 1 ≤ u := by grind only
  obtain ⟨B,h⟩ := Cell.exists_cell ge
  have w := param h
  obtain ⟨l,m,_,_,_,_,eq⟩ := corrected ge w
  rw [eq]
  exact .step ge (recurs _ l) w (recurs _ m)

theorem recursive_iff (r z : Rat) :
    Eval r z ↔ F z ∧ r < z ∧ ∀ w, F w → r < w → z ≤ w := by
  constructor
  · intro h
    rw [← h.correct]
    have b := strict_ok r
    exact ⟨(model_tree _).mp b.1,b.2.1,fun w m => b.2.2 _ ((model_tree _).mpr m)⟩
  · rintro ⟨m,gt,le⟩
    have h : Best true r z :=
      ⟨(model_tree _).mpr m,gt,fun w mw => le _ ((model_tree _).mp mw)⟩
    rw [h.unique (strict_ok r)]
    exact total r
end ENX.Recursive
