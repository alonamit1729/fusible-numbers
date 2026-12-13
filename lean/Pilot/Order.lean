import Pilot.Digit
import Pilot.Minimum

/-!
# Well-ordering of the digit model

A desired minimum in one unit corresponds to a maximum deficit. The first
available exponent must be as small as possible. With this exponent fixed,
the tail lives at a strictly smaller state. Thus a least state at which a
maximum fails to exist is impossible. The argument uses only the digit
rules, with no assumption of closure under fusion.
-/
namespace Pilot.Digit
open Pilot.Exchange

private theorem leastNat (Q : Nat → Prop) (ex : ∃ i, Q i) :
    ∃ i, Q i ∧ ∀ j, Q j → i ≤ j := by
  obtain ⟨i,hi⟩ := ex
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∃ j, j < i ∧ Q j
    · obtain ⟨j,lt,hj⟩ := h
      exact ih j lt hj
    exact ⟨i,hi,fun j hj => Nat.le_of_not_lt fun lt => h ⟨j,lt,hj⟩⟩

/-- Every nonempty family of admissible words at a has a largest value.
We quantify over the shift and over the lower bound for the exponents. -/
def WordMax (P : Rat → Prop) (a : Rat) : Prop :=
  ∀ (p k : Nat) (Q : List Nat → Prop), (∃ w, Q w) →
    (∀ w, Q w → Valid k w ∧ Run P a p w) →
    ∃ w, Q w ∧ ∀ v, Q v → value v ≤ value w

variable {P : Rat → Prop} {a : Rat}

/-- If at least one nonempty continuation is possible with a given first
bit, every continuation, including the empty one, runs at the same lower state. -/
private theorem lowerState {d p : Nat} {ds : List Nat}
    (hne : ds ≠ []) (h : Run P a p (d :: ds)) :
    ∃ b q, P b ∧ b < a ∧ ∀ v, Run P a p (d :: v) → Run P b q v := by
  rw [Run] at h
  rcases h with h | ⟨_, (⟨hl, hb, _⟩ | ⟨b, hb, _⟩)⟩
  · contradiction
  · have := bit_pos (d-p)
    refine ⟨_, p, hb, by grind only, ?_⟩
    intro v hv
    rw [Run] at hv
    rcases hv with rfl | ⟨_, (⟨_, _, hv⟩ | ⟨_, pred, _⟩)⟩
    · exact True.intro
    · exact hv
    · exact False.elim (pred_not_limit pred hl)
  · refine ⟨b, p+1, hb.1, hb.2.1, ?_⟩
    intro v hv
    rw [Run] at hv
    rcases hv with rfl | ⟨_, (⟨hl, _, _⟩ | ⟨c, hc, hv⟩)⟩
    · exact True.intro
    · exact False.elim (pred_not_limit hb hl)
    · rw [pred_unique hb hc]
      exact hv

theorem wordMax (wo : OrderedSet P) (ha : P a) : WordMax P a := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨x,_,bad,low⟩ := wo (fun x => ¬ WordMax P x) ⟨a,ha,fail⟩
  have ih : ∀ b, P b → b < x → WordMax P b := by
    intro b hb lt
    apply Classical.byContradiction
    intro f
    have := low b hb f
    grind only
  apply bad
  intro p k Q ne ok
  by_cases has : ∃ d ds, Q (d :: ds)
  · obtain ⟨d,existsTail,least⟩ := leastNat (fun d => ∃ ds, Q (d :: ds)) has
    have tails : ∃ ds, Q (d :: ds) ∧ ∀ vs, Q (d :: vs) → value vs ≤ value ds := by
      by_cases cont : ∃ ds, Q (d :: ds) ∧ ds ≠ []
      · obtain ⟨ds,hds,hne⟩ := cont
        obtain ⟨b,q,hb,lt,run⟩ := lowerState hne (ok _ hds).2
        apply ih b hb lt q (d+1) (fun vs => Q (d :: vs)) existsTail
        intro vs hvs
        obtain ⟨hval,hacc⟩ := ok _ hvs
        rw [Valid] at hval
        exact ⟨hval.2,run vs hacc⟩
      · obtain ⟨ds,hds⟩ := existsTail
        refine ⟨ds,hds,?_⟩
        intro vs hvs
        have empty : vs = [] := Classical.byContradiction fun f => cont ⟨vs,hvs,f⟩
        rw [empty,value]
        exact value_nonneg ds
    obtain ⟨ds,hds,best⟩ := tails
    refine ⟨d::ds,hds,?_⟩
    intro v hv
    cases v with
    | nil => rw [value]; exact value_nonneg _
    | cons e es =>
      have le := least e ⟨es,hv⟩
      by_cases eq : d = e
      · subst e
        have := best es hv
        simp only [value]
        grind only
      · have hd := (ok _ hds).1
        have he := (ok _ hv).1
        rw [Valid] at hd he
        apply Classical.byContradiction
        intro f
        have := head_forced hd.2 he.2 (Rat.le_of_lt (Rat.not_le.mp f))
        omega
  · obtain ⟨w,hw⟩ := ne
    refine ⟨w,hw,?_⟩
    intro v hv
    cases v with
    | nil => rw [value]; exact value_nonneg _
    | cons e es => exact False.elim (has ⟨e,es,hv⟩)

theorem unitOrdered (wo : OrderedSet P) {n : Nat} (hn : P n) :
    OrderedSet (UnitAt P n) := by
  rintro Q ⟨x,⟨w,hw,ha,rfl⟩,hx⟩
  let R := fun v => Valid 1 v ∧ Run P n 0 v ∧ Q ((n:Rat) + 1 - value v)
  obtain ⟨z,⟨hz,haz,hq⟩,best⟩ :=
    wordMax wo hn 0 1 R ⟨w,hw,ha,hx⟩ (fun _ h => ⟨h.1,h.2.1⟩)
  refine ⟨_,⟨z,hz,haz,rfl⟩,hq,?_⟩
  rintro y ⟨v,hv,av,rfl⟩ hy
  have := best v ⟨hv,av,hy⟩
  grind only

theorem stageOrdered (n : Nat) : OrderedSet (Stage n) := by
  induction n with
  | zero =>
    rintro Q ⟨x,hx,hq⟩
    refine ⟨x,hx,hq,?_⟩
    intro y hy _
    rw [Stage] at hx hy
    grind only
  | succ n ih =>
    intro Q ex
    by_cases prior : ∃ x, Stage n x ∧ Q x
    · obtain ⟨x,hx,hq,best⟩ := ih Q prior
      refine ⟨x,stage_mono (by omega) hx,hq,?_⟩
      intro y hy hqy
      rw [Stage] at hy
      rcases hy with hy | hy
      · exact best y hy hqy
      · have := (stage_bounds hx).2
        have := (unit_bounds hy).1
        grind only
    · have now : ∀ y, Stage (n+1) y → Q y → UnitAt (Stage n) n y := by
        intro y hy hqy
        rw [Stage] at hy
        exact hy.resolve_left fun h => prior ⟨y,h,hqy⟩
      have hn : Stage n n := stage_iff.mpr ⟨integer_model n,Rat.le_refl⟩
      obtain ⟨y,hy,hqy⟩ := ex
      obtain ⟨x,hx,hq,best⟩ := unitOrdered ih hn Q ⟨y,now y hy hqy,hqy⟩
      exact ⟨x,by rw [Stage]; exact Or.inr hx,hq,fun t ht h => best t (now t ht h) h⟩

/-- Any nonempty subfamily meets some stage. Later stages only add
larger points, so a minimum there is already a global minimum. -/
theorem modelOrdered : OrderedSet Model := by
  rintro Q ⟨y,⟨n,hy⟩,hQ⟩
  obtain ⟨x,hx,hq,best⟩ := stageOrdered n Q ⟨y,hy,hQ⟩
  refine ⟨x,⟨n,hx⟩,hq,?_⟩
  intro z hz h
  by_cases le : z ≤ (n : Rat)
  · exact best z (stage_iff.mpr ⟨hz,le⟩) h
  · have := (stage_bounds hx).2
    grind only

/-- Thus, for the actual recursive model, a failure of strict closure
would yield a least missing output and a minimal smaller input. -/
theorem modelMinimal (bad : ∃ t x y, Split Model t x y ∧ ¬ Model t) :
    ∃ t x y, Minimal Model t x y :=
  chooseMinimal modelOrdered bad

end Pilot.Digit
