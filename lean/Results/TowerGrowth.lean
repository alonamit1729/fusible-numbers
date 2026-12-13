import Results.DiagonalCut

namespace ENX.Ord
variable {a b : ENX.Ord} {i t u : Nat}

/-- At argument one every legal index gives two. -/
theorem fast_one_arg (o : OK a) : fast a 1 = 2 := by
  induction a using wf.induction with
  | h a ih =>
    by_cases e : a = z
    · rw [e,fast_zero]
    have d := down_sub 1 o e
    rw [fast_step o e]
    split <;> exact ih _ d d.1

theorem tower_arg (i : Nat) (p : 0 < t) (l : t ≤ u) :
    fast (tower i) t ≤ fast (tower i) u := by
  rw [fast_eq (tower_ok _) p,fast_eq (tower_ok _) (by omega)]
  exact tower_mono _ _ _ p l

theorem twice (o : OK a) (nz : a ≠ z) (p : 2 ≤ t) : 2*t ≤ F a t := by
  have l : nat 1 < a ∨ nat 1 = a := by
    cases a with
    | z => contradiction
    | node a i v =>
      cases a with
      | node => exact Or.inl (lex.mpr (.inl zero_lt))
      | z =>
        cases i with
        | succ => exact Or.inl (lex.mpr (.inr ⟨rfl,.inl (Nat.succ_pos _)⟩))
        | zero =>
          cases v with
          | z => exact Or.inr rfl
          | node => exact Or.inl (lex.mpr (.inr ⟨rfl,.inr ⟨rfl,zero_lt⟩⟩))
  rcases l with h|rfl
  · obtain ⟨j,b,e⟩ := visit_value (pow_ok o) (tower_ok 1)
      (lex.mpr (.inl h)) (t:=t) (by rw [tower_norm]; omega)
    change F a t = F (nat 1) j at e
    rw [e,F_one _ (by omega)]; omega
  · rw [F_one _ (by omega)]; omega

/-- At a limit, the next input can visit two copies of the current target. -/
theorem double_input (o : OK a) (nz : a ≠ z) (lim : a.inc = false)
    (small : norm a ≤ t) (p : 2 ≤ t) : 2*fast a t ≤ fast a (t+1) := by
  let b := down t a
  have d := down_sub t o nz
  have n : norm b ≤ t := norm_down small
  have l : z < b := ENX.Ord.skip o lim (show OK z from True.intro)
    (by cases a with | z => contradiction | node => exact zero_lt) (show norm z < t by rw [norm]; omega)
  have ob : OK (node b 1 z) := ⟨d.1,True.intro,True.intro⟩
  have sm : norm (node b 1 z) ≤ t := by rw [norm,norm]; omega
  obtain ⟨j,h,e⟩ := visit_value (pow_ok o) ob (lex.mpr (.inl d.2)) (t:=t+1) (by omega)
  rw [fast_eq o (by omega),fast_eq o (show 0 < t+1 by omega),e]
  have g := H_mono ob sm (show t ≤ j by omega)
  apply Nat.le_trans _ g
  change 2*F a t ≤ H (keep b 2 z) t
  rw [F_limit o nz lim,copies d.1]
  change 2*F b t ≤ F b (F b t)
  have v : t ≤ F b t := H_ge (pow_ok d.1) _
  exact twice d.1 (by intro eq; rw [eq] at l; exact irrefl _ l) (by omega)

theorem tower_double (i : Nat) (p : 2 ≤ t) :
    2*fast (tower (i+1)) t ≤ fast (tower (i+1)) (t+1) :=
  double_input (tower_ok _) (Stretch.tower_limit i).1 (Stretch.tower_limit i).2
    (by rw [tower_norm]; omega) p

theorem tower_floor (i : Nat) : 8 ≤ fast (tower (i+1)) 2 := by
  induction i with
  | zero =>
    rw [fast_limit (tower_ok _) (Stretch.tower_limit 0).1 (Stretch.tower_limit 0).2]
    change 8 ≤ fast (nat 2) 2
    rw [fast_eq (show OK (nat 2) from two_ok) (t:=2) (by decide)]
    change 8 ≤ F (nat 2) 2
    rw [F_two _ (by decide)]; decide
  | succ i ih =>
    rw [fast_eq (tower_ok _) (by decide)] at ih ⊢
    obtain ⟨j,h,e⟩ := visit_value (tower_ok (i+3)) (tower_ok (i+2))
      (Rank.tower_lt _) (t:=2) (by rw [tower_norm]; decide)
    exact Nat.le_trans ih (Nat.le_trans (H_mono (tower_ok (i+2)) (show norm (tower (i+2)) ≤ 2 by rw [tower_norm]; decide) h)
      (Nat.le_of_eq e.symm))
end ENX.Ord
