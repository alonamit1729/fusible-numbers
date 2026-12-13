import Results.GridReserve

namespace ENX.Ord

theorem tower_nonzero (n : Nat) : tower n ≠ z := by cases n <;> simp [tower,pow]

/-- From the next tower at input two we can afford two successor levels.
Use A+ω of norm one before A+2 of norm two. The bottom case needs
a different calculation since ω+ω already has norm two. -/
theorem two_steps (m : Nat) :
    fast (succ (succ (tower (m+1)))) 2 ≤ fast (tower (m+2)) 2 := by
  cases m with
  | zero =>
    have l (a : ENX.Ord) (o : OK a) (nz : a ≠ z) (lim : a.inc = false) :
        fast a 2 = fast (down 2 a) 2 := fast_limit o nz lim _
    rw [l (tower 2) (tower_ok _) (tower_nonzero _) rfl]
    change _ ≤ fast (pow two) 2
    rw [l (pow two) (pow_ok two_ok) (by simp [pow]) rfl]
    change _ ≤ fast (node (tower 0) 1 z) 2
    rw [l (node (tower 0) 1 z) ⟨tower_ok _,True.intro,True.intro⟩ (by simp) rfl]
    exact Nat.le_refl _
  | succ m =>
    let b := node (tower (m+1)) 0 (tower 1)
    have base : tower 0 < tower (m+1) := by
      cases m with
      | zero => exact Rank.tower_lt 0
      | succ m => exact lex.mpr (.inl zero_lt)
    have o : OK b := ⟨tower_ok _,tower_ok _,base⟩
    have l : b < tower (m+3) := lex.mpr (.inl (Rank.tower_lt _))
    have sm : norm (pow b) < 2 := by
      simp [pow,b,norm,tower_norm]
    obtain ⟨j,h,e⟩ := visit_value (tower_ok (m+4)) (pow_ok o) (lex.mpr (.inl l)) sm
    have bound : fast b 2 ≤ fast (tower (m+3)) 2 := by
      rw [fast_eq o (by decide),fast_eq (tower_ok _) (by decide)]
      exact Nat.le_trans (H_mono (pow_ok o) (Nat.le_of_lt sm) h) (Nat.le_of_eq e.symm)
    have q : down 2 b = succ (succ (tower (m+2))) := by
      change node (tower (m+1)) 0 (nat 2) = succ (succ (node (tower (m+1)) 0 z))
      rw [succ,ite_eq_right (tower_nonzero _),succ,succ,ite_eq_right (tower_nonzero _)]
      rfl
    rw [fast_limit o (by unfold b; simp) (by rfl),q] at bound
    exact bound

theorem iter_two_le {a : ENX.Ord} (o : OK a) (i t : Nat) (p : 2 ≤ i) (u : 0 < t) :
    fast a (fast a t) ≤ iter (fast a) i t := by
  match i with
  | 0 | 1 => omega
  | i+2 =>
    rw [iter,iter]
    have l := Stretch.fast_ge o u
    have h := Stretch.fast_ge o (t:=fast a t) (by omega)
    suffices ∀ v, 0 < v → v ≤ iter (fast a) i v from this _ (by omega)
    clear p
    induction i with
    | zero => exact fun _ _ => Nat.le_refl _
    | succ i ih =>
      intro v pv
      rw [iter]
      have w := Stretch.fast_ge o pv
      exact Nat.le_trans w (ih _ (by omega))

theorem tower_jump (m : Nat) :
    let G := fast (tower (m+1))
    G (G 8) ≤ fast (tower (m+2)) 2 := by
  apply Nat.le_trans _ (two_steps m)
  rw [fast_succ (succ_spec (tower_ok _) 2).1,iter,iter,iter,
    fast_succ (tower_ok _),fast_succ (tower_ok _),iter,iter,iter]
  have f := tower_floor m
  have g := Stretch.fast_ge (tower_ok (m+1)) (t:=fast (tower (m+1)) 2) (by omega)
  have s := tower_arg (m+1) (t:=8) (by decide) (Nat.le_trans f g)
  apply Nat.le_trans (tower_arg _ (by have := Stretch.fast_ge (tower_ok (m+1)) (t:=8) (by decide); omega) s)
  exact iter_two_le (tower_ok _) _ _ (by omega) (by omega)
end ENX.Ord
