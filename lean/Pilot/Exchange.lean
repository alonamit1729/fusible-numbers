import Pilot.Minimum

/-!
Conditional proof of the path comparison in the interval exchange lemma.
All one-step data come from the prescribed split and the half-open blocks.
The only fusion closure required is for outputs strictly smaller than r.
-/
namespace Pilot.Exchange

/-- Follow n successive right children. A fixes zero. -/
def path (A : Rat → Rat) : Nat → Rat → Rat
  | 0, t => t
  | n+1, t => path A n (A t)

/-- At q ≥ 1 let E be the open right endpoint of its block. On [q,E)
the right child varies with slope two and maps onto [A q,cap q).
Every wall strictly above q is at least E. These are local properties
of a single block, with no hypotheses about iterated lifts. -/
structure Blocks (M : Rat → Prop) (A cap : Rat → Rat)
    (Wall : Rat → Prop) : Prop where
  nonneg : ∀ {p}, M p → 0 ≤ p
  child : ∀ {p}, M p → M (A p)
  down : ∀ {p}, M p → A p ≤ p
  strict : ∀ {p}, M p → 0 < p → A p < p
  small : ∀ {p q}, M p → M q → p ≤ q → q < 1 → A p ≤ A q
  split : ∀ {p}, M p → 0 < p →
    ∃ c, M c ∧ c ≤ A p ∧ A p < c + 1 ∧ 2*p = c + A p + 1
  wall : ∀ {q}, M q → 1 ≤ q → Wall (cap q)
  capLow : ∀ {q}, M q → 1 ≤ q → 1 ≤ cap q
  capMono : ∀ {p q}, M p → M q → 1 ≤ p → p ≤ q → cap p ≤ cap q
  block : ∀ {q}, M q → 1 ≤ q → ∃ E : Rat,
    q < E ∧ 2*(E-q) = cap q - A q ∧
    (∀ w, Wall w → q < w → E ≤ w) ∧
    (∀ t, q ≤ t → t < E → A t = A q + 2*(t-q) ∧ (M t ↔ M (A t)))

structure Local (M : Rat → Prop) (A cap : Rat → Rat)
    (Wall : Rat → Prop) (r : Rat) : Prop extends Blocks M A cap Wall where
  earlier : Earlier M r

variable {M : Rat → Prop} {A cap : Rat → Rat} {Wall : Rat → Prop}
    {r p q u β : Rat}

private theorem below_one (S : Local M A cap Wall r) (hp : M p) (hq : M q)
    (hpq : p ≤ q) (h1 : q < 1) (n : Nat) : path A n p ≤ path A n q := by
  induction n generalizing p q with
  | zero => exact hpq
  | succ n ih =>
    have h := S.down hq
    exact ih (S.child hp) (S.child hq) (S.small hp hq hpq h1) (by grind only)

private theorem path_down (S : Local M A cap Wall r) (hp : M p)
    (n : Nat) : path A n p ≤ p ∧ 0 ≤ path A n p := by
  induction n generalizing p with
  | zero => exact ⟨Rat.le_refl, S.nonneg hp⟩
  | succ n ih =>
    have h := S.down hp
    obtain ⟨he, hf⟩ := ih (S.child hp)
    exact ⟨show path A n (A p) ≤ p by grind only, hf⟩

private theorem child_lt_cap (S : Local M A cap Wall r) (hp : M p) (hq : M q)
    (hpq : p ≤ q) (h1 : 1 ≤ q) : A p < cap q := by
  by_cases h : 1 ≤ p
  · obtain ⟨E, hE, he, _, _⟩ := S.block hp h
    have := S.capMono hp hq h hpq
    grind only
  · have := S.capLow hq h1
    have := S.down hp
    grind only

/-- Inductive invariant for a crossing. The upper interval avoids all
model parents of p. There are two ways to fit its top under the cap
on the next lift, depending on whether we just swapped p and q or
already passed through a block. -/
private def Move (M : Rat → Prop) (A : Rat → Rat) (Wall : Rat → Prop)
    (p q : Rat) : Prop :=
  ∃ h : Rat, 0 < h ∧ h < 1 ∧ M (p-h) ∧ M (q+h) ∧
    (q+h = p ∨ ∀ w, Wall w → q < w → q+h < w) ∧
    (∀ t, M t → q ≤ t → t ≤ q+h → A t ≠ p)

private theorem swap (S : Local M A cap Wall r) (hp : M p) (hq : M q)
    (h : q < p) (hgap : p < q+1) : Move M A Wall p q := by
  have ep : p-(p-q) = q := by grind only
  have eq : q+(p-q) = p := by grind only
  refine ⟨p-q, by grind only, by grind only, by rw [ep]; exact hq,
          by rw [eq]; exact hp, .inl eq, ?_⟩
  intro t ht hqt htp hAt
  have := S.down ht
  have := S.nonneg hq
  have := S.strict ht (by grind only)
  grind only

private theorem lift (S : Local M A cap Wall r) (hp : M p) (hq : M q)
    (hpr : p < r) (hpq : p ≤ q) (h1 : 1 ≤ q) (hpos : 0 < p)
    (mv : Move M A Wall (A p) (A q)) : Move M A Wall p q := by
  obtain ⟨d, hd, hd1, hl, hr, top, avoid⟩ := mv
  obtain ⟨E, hE, he, hw, affine⟩ := S.block hq h1
  have hcap : A q < cap q := by grind only
  have htop : A q + d < cap q := by
    cases top with
    | inl e => rw [e]; exact child_lt_cap S hp hq hpq h1
    | inr below => exact below _ (S.wall hq h1) hcap
  let h := d / 2
  have hh : 2*h = d := by unfold h; grind
  have hL : M (p-h) := by
    obtain ⟨c, hc, hca, hac, hsum⟩ := S.split hp hpos
    exact S.earlier hc hl (by grind only) (by grind only) (by grind only) (by grind only)
  have hend : q+h < E := by grind only
  have hR : M (q+h) := by
    obtain ⟨e, iff⟩ := affine _ (by grind only) hend
    apply iff.mpr
    rw [show A (q+h) = A q + d by grind only]
    exact hr
  refine ⟨h, by grind only, by grind only, hL, hR, .inr ?_, ?_⟩
  · intro w hwall hqw
    have := hw w hwall hqw
    grind only
  · intro t ht hqt htq eq
    have := (affine t hqt (by grind only)).1
    exact avoid (A t) (S.child ht) (by grind only) (by grind only) (by rw [eq])

private theorem crossing (S : Local M A cap Wall r) (hp : M p) (hq : M q)
    (hpr : p < r) (hgap : p < q+1) (n : Nat)
    (bad : path A n q < path A n p) : Move M A Wall p q := by
  induction n generalizing p q with
  | zero => exact swap S hp hq bad hgap
  | succ n ih =>
    by_cases hpq : p ≤ q
    · have h1 : 1 ≤ q := by
        by_cases hq1 : q < 1
        · have := below_one S hp hq hpq hq1 (n+1)
          grind only
        · grind only
      have hpos : 0 < p := by
        have := (path_down S hp (n+1)).1
        have := (path_down S hq (n+1)).2
        grind only
      obtain ⟨c, _, hc, _, he⟩ := S.split hq (by grind only)
      have := S.down hp
      exact lift S hp hq hpr hpq h1 hpos
        (ih (S.child hp) (S.child hq) (by grind only) (by grind only) bad)
    · exact swap S hp hq (by grind only) hgap

/-- The main path comparison. No minimum over crossing indices is needed. -/
theorem comparison (S : Local M A cap Wall r) (hu : M u) (hb : M β)
    (hbu : β < u) (hur : u < r) (hub : u < β + 1)
    (forbid : ∀ h : Rat, 0 < h → h < 1 → M (A u - h) → M (β + h) → β + h < u → False)
    (n : Nat) : path A n (A u) ≤ path A n β := by
  by_cases good : path A n (A u) ≤ path A n β
  · exact good
  have := S.down hu
  obtain ⟨h, hh, hh1, hl, hr, _, avoid⟩ :=
    crossing S (S.child hu) hb (by grind only) (by grind only) n (Rat.not_le.mp good)
  have hlt : β+h < u := by
    by_cases hle : u ≤ β+h
    · exact False.elim (avoid u hu (by grind only) hle rfl)
    · grind only
  exact False.elim (forbid h hh hh1 hl hr hlt)

end Pilot.Exchange
