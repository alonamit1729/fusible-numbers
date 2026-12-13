import Results.GridPeak
/-! Compare an all-ones run directly with a Hardy evaluation. The
effective precision is the last position minus the current shift. A
limit transition increases it, while a predecessor preserves it. -/
namespace ENX.Stretch
open Pilot Pilot.Digit ENX.Ord

/-- At precision i, run through position L+1. The last digit is free. -/
def Pays (x : Rat) (i L : Nat) :=
  ∀ d, i+d ≤ L+1 → Accept Model x (ones i d)

variable {x y : Rat} {i j k r L : Nat}

theorem Pays.above (h : Pays y i L) (my : Model y) (mx : Model x)
    (ay : OnMesh y i) (ax : OnMesh x i) (l : y ≤ x) : Pays x i L := by
  intro d b
  have v := ones_valid i d
  have u := Rat.le_of_lt (value_lt v)
  exact nested my mx l ay ax v.zero v.zero u u (Dom.self _) (h d b)

/-- Spend one digit at a limit. Any smaller model point already on the
next grid lies below the new state and can certify the remaining suffix. -/
theorem Pays.step (h : Pays y (i+1) L) (my : Model y) (lim : Limit Model x)
    (ay : OnMesh y (i+1)) (ax : OnMesh x i) (l : y < x) : Pays x i L := by
  intro d b
  cases d with
  | zero => exact True.intro
  | succ d =>
    have a := ax.finer (Nat.le_succ i)
    have m := limit_sub_bit lim a
    have g := (a.sub ay).minimal (by grind only)
    have := bit_twice i
    have := bit_pos (i+1)
    have p : 0 < x := by have := nonneg my; grind only
    have s := h.above my m ay (a.sub (OnMesh.bit_self _)) (by grind only)
    rw [Accept,ones,run_limit lim p 0 (i+1) _ m]
    exact s d (by omega)

/-- A positive model point on grid k supplies limit points below
its translate, even when the point itself is isolated. -/
theorem shifted_limit (m : Model x) (a : OnMesh x k) (p : 0 < x) :
    Limit Model (x+1-bit k) := by
  by_cases lim : Limit Model x
  · rw [show x+1-bit k=x-bit k+1 by grind only]
    exact wall_limit (limit_sub_bit lim a)
  obtain ⟨y,s⟩ := has_pred ⟨m,lim⟩ p
  obtain ⟨d,g,e⟩ := s.gap
  have h := g.halve
  rw [←e] at h
  have l := ((isolated_mesh ⟨m,lim⟩ p).2.1 k).mp a
  have := h.unique (gap_exp m)
  let B : Cell := ⟨y,d,k,g,by omega⟩
  rw [show x+1-bit k = B.left by change x+1-bit k=y+bit (d+1)+1-bit k; rw [e]]
  exact B.left_limit

/-- Two limit transitions are enough to handle a successor or a skip.
Even the latter can cost one mesh position in a Rich proof. -/
theorem Pays.jump (h : Pays (x-bit j+1) (i+2) L) (m : Model x) (a : OnMesh x i)
    (y : Model (x-bit j)) (l : j < i) : Pays (x+1) i L := by
  have p := bit_pos j
  have pos : 0 < x := by have := nonneg y; grind only
  have A := a.add (OnMesh.one _)
  have u := A.sub (OnMesh.bit_self i)
  have b := (a.sub ((OnMesh.bit_self j).finer (Nat.le_of_lt l))).add (OnMesh.one _)
  have q := bit_lt l
  have s := h.step (model_add_one y) (shifted_limit m a pos)
    (b.finer (by omega)) (u.finer (Nat.le_succ _)) (by grind only)
  exact s.step (one_bit_below m a) (wall_limit m) (u.finer (Nat.le_succ _)) A (by have := bit_pos i; grind only)

/-- To descend from depth d+1 to depth d, put an intermediate limit
at deficit 3 times 2^(-d-2). -/
theorem Pays.band {d : Nat} (h : Pays (x-bit d+1) (i+2) L) (a : OnMesh x (d+1))
    (lo : Model (x-bit d)) (hi : Model (x-bit (d+1))) (di : d+1 ≤ i) :
    Pays (x-bit (d+1)+1) i L := by
  let w := x-bit (d+1)
  have p := bit_pos (d+1)
  have q := bit_pos (d+2)
  have := bit_twice d
  have := bit_twice (d+1)
  have pos : 0 < w := by have := nonneg lo; unfold w; grind only
  have aw : OnMesh w (d+2) := (a.sub (OnMesh.bit_self _)).finer (Nat.le_succ _)
  have au := (aw.add (OnMesh.one _)).sub (OnMesh.bit_self _)
  have al := (a.sub ((OnMesh.bit_self d).finer (Nat.le_succ _))).add (OnMesh.one _)
  have s := h.step (model_add_one lo) (shifted_limit hi aw pos)
    (al.finer (by omega)) (au.finer (by omega)) (by grind only)
  have e : OnMesh (w+1) i := ((a.sub (OnMesh.bit_self _)).add (OnMesh.one _)).finer (by omega)
  have u : OnMesh (w+1-bit (d+2)) (i+1) := au.finer (by omega)
  exact s.step (one_bit_below hi aw) (wall_limit hi) u e (by grind only)

theorem Pays.bands (l : Nat) (a : OnMesh x r)
    (m : ∀ d, r ≤ d → Model (x-bit d)) (le : r+l ≤ i)
    (h : Pays (x-bit r+1) (i+2*l) L) :
    Pays (x-bit (r+l)+1) i L := by
  induction l generalizing i with
  | zero => exact h
  | succ l ih =>
    have g := ih (i:=i+2) (by omega) (by rwa [show i+2+2*l=i+2*(l+1) by omega])
    exact g.band (a.finer (by omega)) (m _ (by omega)) (m _ (by omega)) le

theorem Pays.lower {J : Nat} (g : Pays x i L) (le : J ≤ L) : Pays x i J :=
  fun d l => g d (by omega)

/-- No extra translation for the height estimate. The Hardy argument t
and the mesh index k share the invariant i >= 2(k+t). -/
theorem Rich.pays {a : ENX.Ord} (h : Rich x k a) {t : Nat} (p : 0 < t)
    (b : norm a ≤ t) (hi : 2*(k+t) ≤ i) : Pays (x+1) i (H a t) := by
  induction h generalizing t i with
  | zero g =>
    rw [H_zero]
    intro d l
    have : d = 0 := by omega
    subst d; exact True.intro
  | @skip x k j q a g kj jk pj qj c ih =>
    exact (ih (i:=i+2) p b (by omega)).jump g.mem (g.mesh.finer (by omega))
      c.site.mem (by omega)
  | @step x k a q g o isInc qk c ih =>
    have nz : a ≠ z := by intro e; subst a; contradiction
    rw [H_step o nz t,inc_same isInc t 1,tick,isInc,ite_eq_left rfl]
    have m := norm_down b
    rw [inc_same isInc t 1] at m
    exact (ih (t:=t+1) (i:=i+2) (by omega) (by omega) (by omega)).jump
      g.mem (g.mesh.finer (by omega)) c.site.mem (by omega)
  | @lim x k a f g o nz lim bounds children ih =>
    obtain ⟨v,w⟩ := bounds t p
    have m (d : Nat) (l : k+t ≤ d) : Model (x-bit d) := by
      have z := (children (d-k) (by omega)).site.mem
      rwa [show k+(d-k)=d by omega] at z
    apply Pays.lower _ (H_mono o b v)
    rw [H_step o nz (f t),tick,lim,ite_eq_right (by decide)]
    have lo := ih t p (i:=i+2*(k+t)) (t:=f t) (by omega)
      (norm_down (Nat.le_trans b v)) (by omega)
    have s := Pays.bands (k+t) (g.mesh.finer (Nat.le_add_right k t)) m (i:=i) (by omega) lo
    have l : k+t+(k+t) ≤ i := by omega
    exact s.above (model_add_one (m _ (by omega))) (model_add_one g.mem)
      (((g.mesh.finer (by omega)).sub (OnMesh.bit_self _)).add (OnMesh.one _)|>.finer l)
      ((g.mesh.finer (by omega)).add (OnMesh.one _))
      (by have := bit_pos (k+t+(k+t)); grind only)

theorem Pays.height {n : Nat} (s : Pays (n:Rat) i L) :
    L ≤ exponent (tip n i) := by
  by_cases e : L ≤ exponent (tip n i)
  · exact e
  let d := exponent (tip n i)+2-i
  have := tip_depth n i
  have eq : i+d = exponent (tip n i)+2 := by unfold d; omega
  have v := finer_word (ones_valid i d).zero (d:=0)
    (by have := value_lt (ones_valid i d); have := bit_mono (Nat.zero_le i); grind only)
  have a := (integer_test n v).mpr (s d (by omega))
  rw [ones_value,eq,show (n:Rat)+1-(bit i-bit (exponent (tip n i)+2)) =
       tip n i+bit (exponent (tip n i)+2) by unfold tip; grind only] at a
  have := bit_pos (exponent (tip n i)+2)
  have := (gap_exp (tip_mem n i)).1.le a (by grind only)
  have := bit_lt (Nat.lt_succ_self (exponent (tip n i)+1))
  grind only

theorem direct_lower (n t i : Nat) (p : 0 < t) (l : 2*t ≤ i) :
    fast (tower n) t ≤ exponent (tip (n+2) i) := by
  have a := (towers n).pays p (by rw [tower_norm]; omega) (i:=i) (by omega)
  rw [show (n:Rat)+1+1=((n+2:Nat):Rat) by grind] at a
  rw [fast_eq (tower_ok n) p]
  exact a.height

theorem sharp_wall (n t : Nat) (p : 0 < t) (l : 2*t ≤ exponent ((n+2:Nat):Rat)+1) :
    fast (tower n) t < exponent ((n+3:Nat):Rat) := by
  have e : ((n+3:Nat):Rat) = ((n+2:Nat):Rat)+1 := by grind
  rw [e,wall_exact]
  exact Nat.lt_succ_of_le (direct_lower n t _ p l)

theorem diagonal_height (n : Nat) (p : 0 < n) :
    diagonal n < exponent ((n+3:Nat):Rat) := by
  have d := wall_double (integer_model (n+1))
  rw [show ((n+1:Nat):Rat)+1=((n+2:Nat):Rat) by grind] at d
  have := room_nat (n+1)
  exact sharp_wall n n p (by omega)

end ENX.Stretch
namespace ENX
open Pilot.Digit ENX.Ord

theorem two_shift_bounds (n : Nat) (hn : 4 ≤ n) :
    let g := spacing (integerPoint n)
    0 < g ∧
    (∀ x : Point, (n:Rat) ≤ x.val → spacing x ≤ g ∧ (spacing x = g ↔ x.val = n)) ∧
    diagonal (n-3) < exponent (n:Rat) ∧
    (diagonal (n-3) : Rat) < 1/g ∧
    1/g ≤ (fast (tower (n-1)) 3 : Rat) ∧
    fast (tower (n-1)) 3 ≤ diagonal (n-1) := by
  obtain ⟨p,q,u⟩ := largest_gap_upper n hn
  have a := Stretch.diagonal_height (n-3) (by omega)
  rw [show n-3+3=n by omega] at a
  refine ⟨p,q,a,?_,u⟩
  rw [Stretch.reciprocal,Rat.natCast_lt_natCast]
  exact Nat.lt_trans (by omega : diagonal (n-3) < exponent (n:Rat)+1) Nat.lt_two_pow_self

end ENX
