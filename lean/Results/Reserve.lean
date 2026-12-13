import Results.Hardy
namespace ENX.Ord

/-! Left multiplication by omega squared raises the finite exponents by
two. Reserve one extra copy of omega squared to fund the next step. -/
def two := nat 2

def raise : Ord → Ord
  | z => two
  | node a n u => if a = z then node z (n+2) z else node a n u

def pad : Ord → Ord
  | z => z
  | node a n u => node (raise a) n (pad u)

def reserve : Ord → Ord
  | z => pow two
  | node a n u => if a = z then node two (n+1) z else node (raise a) n (reserve u)

variable {a b u v : Ord} {n t : Nat}

theorem two_ok : OK two := ⟨True.intro,True.intro,True.intro⟩

theorem raise_ok (h : OK a) : OK (raise a) := by
  cases a with
  | z => exact two_ok
  | node a n u =>
    rw [raise]
    split
    · exact ⟨True.intro,True.intro,True.intro⟩
    · exact h

theorem raise_gt (h : a ≠ z) : two < raise a := by
  cases a with
  | z => contradiction
  | node a n u =>
    rw [raise]
    split
    · exact lex.mpr (.inr ⟨rfl,.inl (show 1 < n+2 by omega)⟩)
    next e =>
      cases a with
      | z => contradiction
      | node => exact lex.mpr (.inl zero_lt)

theorem raise_lt (oa : OK a) (ob : OK b) (h : a < b) : raise a < raise b := by
  cases b with
  | z => exact False.elim (not_lt_zero _ h)
  | node b j v =>
    cases a with
    | z => exact raise_gt (by simp)
    | node a i u =>
      rw [raise,raise]
      by_cases x : a = z
      · subst a
        rw [ite_eq_left rfl]
        by_cases e : b = z
        · subst b
          rw [below_zero ob.2.2] at h
          rw [ite_eq_left rfl]
          simp [lex] at h
          exact lex.mpr (.inr ⟨rfl,.inl (by omega)⟩)
        · rw [ite_eq_right e]
          cases b with
          | z => contradiction
          | node => exact lex.mpr (.inl zero_lt)
      · rw [ite_eq_right x,ite_eq_right (show b ≠ z by
          intro e; subst b
          rcases lex.mp h with l|l
          · exact not_lt_zero _ l
          · exact x l.1)]
        exact h

theorem raise_norm (a : Ord) : norm (raise a) ≤ norm a+2 := by
  cases a with
  | z => decide
  | node a n u =>
    rw [raise]
    split
    · simp [norm]; omega
    · omega

theorem pad_ok (h : OK a) : OK (pad a) := by
  induction a with
  | z => exact True.intro
  | node a i u _ ih =>
    obtain ⟨oa,ou,l⟩ := h
    refine ⟨raise_ok oa,ih ou,?_⟩
    cases u with
    | z => exact True.intro
    | node => exact raise_lt ou.1 oa l

theorem reserve_ok (h : OK a) : OK (reserve a) := by
  induction a with
  | z => exact pow_ok two_ok
  | node a i u _ ih =>
    obtain ⟨oa,ou,l⟩ := h
    rw [reserve]
    split
    · exact ⟨two_ok,True.intro,True.intro⟩
    next e =>
      refine ⟨raise_ok oa,ih ou,?_⟩
      cases u with
      | z => exact raise_gt e
      | node =>
        rw [reserve]
        split
        · exact raise_gt e
        · exact raise_lt ou.1 oa l

theorem reserve_norm (a : Ord) : norm (reserve a) ≤ norm a + 2 := by
  induction a with
  | z => decide
  | node a i u _ ih =>
    have := raise_norm a
    have h : norm two = 2 := rfl
    rw [reserve]
    split <;> simp only [norm,h] <;> omega

theorem reserve_cmp (oa : OK a) (ob : OK b) (l : a < b) :
    reserve a < pad b ∨ reserve a = pad b := by
  induction a generalizing b with
  | z =>
    cases b with
    | z => exact False.elim (irrefl z l)
    | node b j v =>
      by_cases e : b = z
      · subst b
        have eq := below_zero ob.2.2
        subst v
        cases j with
        | zero => exact .inr rfl
        | succ => exact .inl (lex.mpr (.inr ⟨rfl,.inl (by omega)⟩))
      · exact .inl (lex.mpr (.inl (raise_gt e)))
  | node a i u _ ih =>
    cases b with
    | z => exact False.elim (not_lt_zero _ l)
    | node b j v =>
      rw [reserve,pad]
      rcases lex.mp l with lt|⟨rfl,lt|⟨rfl,lt⟩⟩
      · have q := raise_lt oa.1 ob.1 lt
        split
        next e => subst a; exact .inl (lex.mpr (.inl q))
        next => exact .inl (lex.mpr (.inl q))
      · split
        next e =>
          subst a
          have eq := below_zero ob.2.2
          subst v
          by_cases eq : i+1 = j
          · subst j; exact .inr rfl
          · exact .inl (lex.mpr (.inr ⟨rfl,.inl (by omega)⟩))
        next => exact .inl (lex.mpr (.inr ⟨rfl,.inl lt⟩))
      · split
        next e =>
          subst a
          rw [below_zero ob.2.2] at lt
          exact False.elim (not_lt_zero _ lt)
        next =>
          rcases ih oa.2.1 ob.2.1 lt with h|h
          · exact .inl (lex.mpr (.inr ⟨rfl,.inr ⟨rfl,h⟩⟩))
          · exact .inr (by rw [h])


theorem reserve_value (oa : OK a) (t : Nat) :
    H (reserve a) t = H (pad a) (F two t) := by
  induction a generalizing t with
  | z => rw [pad,H_zero]; rfl
  | node a n v _ ih =>
    obtain ⟨ha,hv,lo⟩ := oa
    rw [reserve,pad]
    split
    next e =>
      subst a
      have ev := below_zero lo
      subst v
      exact (copies two_ok (n+2) t).trans (copies two_ok (n+1) (F two t)).symm
    next ne =>
      have ep := pad_ok (show OK (node a n v) from ⟨ha,hv,lo⟩)
      have er := reserve_ok (show OK (node a n v) from ⟨ha,hv,lo⟩)
      rw [reserve,ite_eq_right ne] at er
      rw [suffix (raise_ok ha) (reserve_ok hv) er.2.2,ih hv t,
        suffix (raise_ok ha) (pad_ok hv) ep.2.2 n (F two t)]

theorem jump_bound {i t : Nat} (hi : 1 ≤ i) (ht : i+2 ≤ t) :
    i+5 < F two t ∧ 2^(i+1) ≤ F two t := by
  rw [two,F_two _ (by omega)]
  have a : 2^(i+1) ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
  have b := Nat.mul_le_mul_left t (show 3 ≤ 2^t from Nat.le_trans (by decide : 3 ≤ 2^2)
    (Nat.pow_le_pow_right (by decide) (by omega)))
  have c := Nat.mul_le_mul_right (2^t) (show 1 ≤ t by omega)
  omega

/-- A decreasing chain starting at position i, with the paper's
coefficient bound, forces a large output from its first reserve. -/
theorem charge (r : Nat → Ord) (i k t : Nat) (hi : 1 ≤ i) (ht : i+2 ≤ t)
    (ok : ∀ j, j ≤ k → OK (r j) ∧ norm (r j) ≤ i+j+1)
    (dec : ∀ j, j < k → r (j+1) < r j) :
    2^(i+k+1) ≤ H (reserve (r 0)) t := by
  induction k generalizing r i t with
  | zero =>
    rw [reserve_value (ok 0 (Nat.zero_le _)).1]
    exact Nat.le_trans (jump_bound hi ht).2 (H_ge (pad_ok (ok 0 (Nat.zero_le _)).1) _)
  | succ k ih =>
    have a := (ok 0 (Nat.zero_le _)).1
    obtain ⟨b,nb⟩ := ok 1 (by omega)
    rw [reserve_value a]
    have grow := (jump_bound hi ht).1
    have ex : ∃ j, F two t ≤ j ∧ H (pad (r 0)) (F two t) = H (reserve (r 1)) j := by
      rcases reserve_cmp b a (dec 0 (by omega)) with l|e
      · have := reserve_norm (r 1)
        exact visit_value (pad_ok a) (reserve_ok b) l (by omega)
      · exact ⟨_,Nat.le_refl _,by rw [e]⟩
    obtain ⟨j,le,eq⟩ := ex
    rw [eq,show i+(k+1)+1=i+1+k+1 by omega]
    apply ih (fun d => r (d+1)) (i+1) j (by omega) (by omega)
    · intro d hd
      rw [show i+1+d+1=i+(d+1)+1 by omega]
      exact ok _ (by omega)
    · intro d hd; exact dec _ (by omega)

end ENX.Ord

