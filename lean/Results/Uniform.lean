import Results.Frames
namespace ENX.Search
open Pilot Pilot.Digit Scan Pay Rank ENX.Ord

/-- The parameter j counts calls already charged. Child and continuation
use successive intervals. Phase 3 pays for the call itself. -/
def Bill (h L q j : Nat) (a : ENX.Ord) (c : Nat) : Frame → Prop
  | .call r => Cap h L q j r a → Pays (code a none 3) (L+5+j) c
  | .loop r y m => ∀ u, Live h L q j r y m a u → Pays (code a u 2) (L+5+j) c
  | .first r y m x => ∀ u, Live h L q j r y m a u → Best true (query r y) x →
      OnMesh x j → Pays (code a u 1) (L+5+j) c
  | .second r x m b => ∀ y u, Live h L q j r y m a u → Best true (query r y) x →
      Best true (query r x) b → OnMesh b j → Pays (code a u 0) (L+5+j) c

variable {h L q j c : Nat} {r w : Rat} {a : ENX.Ord}

theorem Run.bill {f} (g : Run true f w c) (h L q : Nat) :
    ∀ j a, Bill h L q j a c f := by
  induction g with
  | base =>
    intro j a s
    exact lower (normal s.ok s.nz (t:=L+5+j) (u:=none) True.intro 3)
      (show OK Ord.z from True.intro) (positive ..)
      (by rw [norm]; omega) (by omega) (unit _)
  | start live _ ih =>
    intro j a s
    have v := s.initial live
    have l := ih (j+1) a none (v.later (Nat.le_succ _))
    change Pays _ (L+5+(j+1)) _ at l
    rw [← Nat.add_assoc] at l
    exact Pay.sequence (normal s.ok s.nz v.fit 3) (show OK Ord.z from True.intro)
      (normal s.ok s.nz v.fit 2) (positive ..) (phase (by decide))
      (by rw [norm]; omega) (small s.sm v.fit (by omega) (by omega)) (by omega) (unit _) l
  | @left r y x i m z n rx _ il ir =>
    intro j a u s
    obtain ⟨d,cap,lt⟩ := s.first
    exact s.compose cap lt (k:=1) (by decide) (il j d cap)
      (ir (j+i) a u (s.later (by omega)) rx.correct (rx.precision.finer (by omega)))
  | exactL e => simp [Hit] at e
  | @right r y x b i m z n _ rb _ il ir =>
    intro j a u s f mx
    obtain ⟨d,cap,lt⟩ := s.second f mx
    exact s.compose cap lt (k:=0) (by decide) (il j d cap)
      (ir (j+i) a y u (s.later (by omega)) f rb.correct (rb.precision.finer (by omega)))
  | exactR e => simp [Hit] at e
  | stop =>
    intro j a y u s _ _ _
    exact Pay.nil (normal s.ok s.nz s.fit 0) _
  | more _ ag _ ih =>
    intro j a y u s f g mb
    obtain ⟨v,t,lt⟩ := s.again f g mb ag
    exact lower (normal s.ok s.nz s.fit 0) (normal t.ok t.nz t.fit 2)
      lt (small t.sm t.fit (by omega) (by omega)) (by omega) (ih j a v t)

def roof (h : Nat) := node (tower (h-1)) 1 Ord.z

theorem roof_bounds (h : Nat) (p : 1 ≤ h) :
    tower h < roof h ∧ roof h < tower (h+1) := by
  cases h with
  | zero => omega
  | succ n =>
    exact ⟨lex.mpr (.inr ⟨rfl,.inl (by decide)⟩),lex.mpr (.inl (tower_lt n))⟩

theorem initial_cap (p : 1 ≤ h) (le : r ≤ h) (den : r.den ≤ 2^L) :
    Cap h L r.den 0 r (roof h) := by
  refine ⟨r.den_pos,den,root_mesh _,le,⟨tower_ok _,True.intro,True.intro⟩,
    zero_lt,by simp only [roof,norm,tower_norm]; omega,?_⟩
  intro t mt tr
  have th := Rat.le_trans tr le
  have main := (roof_bounds h p).1
  have eq := (profile h).ints h (Nat.le_refl _)
  by_cases e : t = (h:Rat)
  · rwa [e,eq]
  · have lt := (profile h).mono _ _ mt (integer_model h) (by grind only) Rat.le_refl
    rw [eq] at lt
    exact Ord.trans lt main

theorem uniform (g : Run true (.call r) w c)
    (p : 1 ≤ h) (le : r ≤ h) (den : r.den ≤ 2^L) :
    L+5+c ≤ H (tower (h+3)) (L+5) := by
  have cap := initial_cap p le den
  have bound := g.bill h L r.den 0 _ cap
  have lt : code (roof h) none 3 < tower (h+2) :=
    lex.mpr (.inl (roof_bounds h p).2)
  exact lower (tower_ok _) (normal cap.ok cap.nz (t:=L+5) (u:=none) True.intro 3)
    lt (small cap.sm True.intro (by omega) (by omega)) (by omega) bound



theorem cover_height (r : Rat) (n : Nat) : r ≤ (max n r.ceil.toNat : Nat) := by
  have h := Rat.intCast_le_intCast.mpr
    (show r.ceil ≤ ((max n r.ceil.toNat : Nat):Int) by omega)
  rw [Rat.intCast_natCast] at h
  exact Rat.le_trans Rat.le_ceil h

/-- The denominator alone suffices for the initial argument.
Existence is included, along with the exact weak/strict equivalence
off the dyadic grid. No hypothesis on an ordinal coding or a trace. -/
theorem strict_calls (r : Rat) :
    let h := max 1 r.ceil.toNat
    let t := r.den.log2+6
    ∃ z c, Run true (.call r) z c ∧ ENX.F z ∧ r < z ∧
      (∀ w, ENX.F w → r < w → z ≤ w) ∧
      t+c ≤ H (tower (h+3)) t ∧
      (∀ w d, Run true (.call r) w d → z = w ∧ c = d) ∧
      (¬ Dyadic r → Run false (.call r) z c) := by
  obtain ⟨z,c,g⟩ := strict_halts r
  have f := g.correct
  exact ⟨z,c,g,(model_tree _).mp f.1,f.2.1,
    fun w mw => f.2.2 _ ((model_tree _).mpr mw),
    uniform (L:=r.den.log2+1) g (Nat.le_max_left _ _) (cover_height r 1)
      (Nat.le_of_lt Nat.lt_log2_self),
    fun _ _ => g.unique,fun d => g.copy d⟩

/-- Paper parameters. L can be any bound on the bit length of the
denominator, in particular the length of the whole rational input. -/
theorem paper_bound (r : Rat) (L : Nat) (den : r.den ≤ 2^L) :
    let h := max 2 r.ceil.toNat
    ∀ s z c, (s = true ∨ ¬ Dyadic r) → Run s (.call r) z c →
      c ≤ H (tower (h+3)) (L+20) := by
  intro h s z c e g
  have run : Run true (.call r) z c := by
    cases s with
    | true => exact g
    | false => exact (nondyadic_runs (e.resolve_left (by decide)) _ _).mp g
  have u := uniform (h:=h) run (by unfold h; omega) (cover_height r 2) den
  have v := tower_mono (h+2) (L+5) (L+20) (by omega) (by omega)
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_left c (L+5)) u) v
end ENX.Search
