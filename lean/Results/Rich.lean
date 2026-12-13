import Results.Stretch
import Results.Hierarchy

namespace ENX.Stretch
open Pilot.Digit ENX.Ord

structure Site (x : Rat) (k : Nat) : Prop where
  mem : Model x
  mesh : OnMesh x k
  room : k ≤ exponent x

/-- A descent certificate at a dyadic point. The second argument
is a local mesh index. A skip uses at most one extra digit without changing
the label. At a limit we allow a larger fundamental-sequence index,
but it must fit within the new precision. -/
inductive Rich : Rat → Nat → ENX.Ord → Prop where
  | zero : Site x k → Rich x k z
  | skip : Site x k → k ≤ j → j ≤ k+1 → 0 < j → q ≤ j → Rich (x-bit j) q a → Rich x k a
  | step : Site x k → OK a → a.inc = true → q ≤ k →
      Rich (x-bit k) q (down 1 a) → Rich x k a
  | lim (f : Nat → Nat) : Site x k → OK a → a ≠ z → a.inc = false →
      (∀ n, 0 < n → n ≤ f n ∧ f n ≤ k+n) →
      (∀ n, 0 < n → Rich (x-bit (k+n)) (k+n) (down (f n) a)) → Rich x k a

variable {x X : Rat} {k s r i j t : Nat} {a b u : ENX.Ord}

theorem Rich.site (h : Rich x k a) : Site x k := by
  cases h <;> assumption

/-- The least exponent occurring in the outer sum. -/
inductive Last : ENX.Ord → ENX.Ord → Prop where
  | endTerm (a : ENX.Ord) (i : Nat) : Last (node a i z) a
  | tail {u b a : ENX.Ord} {i : Nat} : Last u b → Last (node a i u) b

theorem Last.valid (l : Last a b) (o : OK a) : OK b := by
  induction l with
  | endTerm => exact o.1
  | tail _ ih => exact ih o.2.1

theorem Last.ne (l : Last a b) : a ≠ z := by cases l <;> simp

theorem Last.inc_false (l : Last a b) (ne : b ≠ z) : a.inc = false := by
  induction l with
  | endTerm => simp [inc,ne]
  | @tail u b a i l ih =>
    cases u with
    | z => cases l
    | node => exact ih ne

theorem Last.lower (l : Last a b) (ne : b ≠ z) (t : Nat) :
    Last (down t a) (down t b) := by
  induction l with
  | endTerm a i =>
    rw [down,expand,ite_eq_right ne]
    cases i with
    | zero => exact .endTerm .. 
    | succ => exact .tail (.endTerm ..)
  | @tail u b a i l ih =>
    cases u with
    | z => cases l
    | node => rw [down]; exact .tail (ih ne)


/-- Only skips that preserve precision are used for the Hardy
estimate. At the base of a copy we allow a bare Rich proof instead,
since the estimate stops at a successor before using that proof. -/
structure Funded (x : Rat) (k : Nat) (a : ENX.Ord) : Prop where
  rich : Rich x k a
  hardy : ∀ {b t}, Last a b → 0 < t → norm b ≤ t → t ≤ k+2 → H b t ≤ fuel x

theorem Funded.skip (g : Site x k) (h : Funded (x-bit (k+1)) (k+1) a) :
    Funded x k a := by
  refine ⟨.skip g (Nat.le_succ _) (Nat.le_refl _) (Nat.succ_pos _) (Nat.le_refl _) h.rich,?_⟩
  intro b t l p lo hi
  have c := spend g.mem h.rich.site.mem (g.mesh.finer (Nat.le_succ k))
    (Nat.succ_pos _) (by have := g.room; omega)
  exact Nat.le_trans (h.hardy l p lo (by omega)) (Nat.le_of_lt c)

theorem Funded.step (g : Site x k) (o : OK a) (incA : a.inc = true) (le : i ≤ k)
    (q : Rich (x-bit k) i (down 1 a)) : Funded x k a := by
  refine ⟨.step g o incA le q,?_⟩
  intro b t l p lo hi
  by_cases e : b = z
  · rw [e,H_zero]; have := fuel_ge g.mem; have := g.room; omega
  · have := l.inc_false e; rw [this] at incA; contradiction

theorem Funded.lim (f : Nat → Nat) (g : Site x k) (o : OK a) (ne : a ≠ z)
    (lim : a.inc = false) (bound : ∀ n, 0 < n → n ≤ f n ∧ f n ≤ k+n)
    (children : ∀ n, 0 < n → Funded (x-bit (k+n)) (k+n) (down (f n) a)) :
    Funded x k a := by
  refine ⟨.lim f g o ne lim bound (fun n p => (children n p).rich),?_⟩
  intro b t l p lo hi
  by_cases e : b = z
  · rw [e,H_zero]; have := fuel_ge g.mem; have := g.room; omega
  have ob := l.valid o
  obtain ⟨m,n⟩ := bound t p
  have cost := spend g.mem (children t p).rich.site.mem (g.mesh.finer (Nat.le_add_right ..))
    (by omega) (by have := g.room; omega)
  have test := (children t p).hardy (l.lower e (f t)) (t:=tick b (f t))
    (by have := tick_ge b (f t); omega)
    (Nat.le_trans (norm_down (Nat.le_trans lo m)) (tick_ge ..))
    (by unfold tick; split <;> omega)
  have eq := H_step ob e (f t)
  exact Nat.le_trans (H_mono ob lo m) (by omega)
end ENX.Stretch

