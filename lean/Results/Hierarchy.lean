import Results.Inverse

/-! A second definition of the fast-growing hierarchy. It refers only
to the CNFs, their fundamental sequences and finite iteration. -/
namespace ENX.Ord
variable {a b : Ord} {t : Nat}

open Classical in
noncomputable def fast : Ord → Nat → Nat :=
  wf.fix (C := fun _ => Nat → Nat) (fun a f t =>
    if h : OK a ∧ a ≠ z then
      let lower := f (down t a) (down_sub t h.1 h.2)
      if a.inc then iter lower t t else lower t
    else t+1)

noncomputable def diagonal (j : Nat) : Nat := fast (tower j) j

theorem fast_zero (t : Nat) : fast z t = t+1 := by
  unfold fast
  rw [WellFounded.fix_eq]
  simp

theorem fast_step (h : OK a) (ne : a ≠ z) (t : Nat) :
    fast a t = if a.inc then iter (fast (down t a)) t t else fast (down t a) t := by
  unfold fast
  rw [WellFounded.fix_eq]
  simp only [dite_eq_left (show OK a ∧ a ≠ z from ⟨h,ne⟩)]

theorem succ_spec (h : OK a) (t : Nat) :
    OK (succ a) ∧ succ a ≠ z ∧ (succ a).inc = true ∧ down t (succ a) = a ∧
    (∀ b, Below b a → b ≠ z → Below b (succ a)) := by
  induction a with
  | z =>
    refine ⟨pow_ok True.intro,by simp [succ,nat],rfl,rfl,?_⟩
    intro b _ e
    cases b with
    | z => contradiction
    | node => exact zero_lt
  | node a n v _ ih =>
    obtain ⟨oa,ov,l⟩ := h
    rw [succ]
    split
    next e =>
      subst a
      have := below_zero l
      subst v
      exact ⟨⟨True.intro,True.intro,True.intro⟩,by simp,rfl,rfl,fun _ b _ => b⟩
    next ne =>
      obtain ⟨o,nz,i,d,m⟩ := ih ov
      refine ⟨⟨oa,o,m a l ne⟩,by simp,?_,?_,fun _ b _ => b⟩
      · cases q : succ v with
        | z => contradiction
        | node => rw [q] at i; exact i
      · cases q : succ v with
        | z => contradiction
        | node => rw [q] at d; rw [down,d]

theorem fast_succ (h : OK a) (t : Nat) :
    fast (succ a) t = iter (fast a) t t := by
  obtain ⟨o,nz,i,e,_⟩ := succ_spec h t
  rw [fast_step o nz,i,ite_eq_left rfl,e]

theorem fast_limit (h : OK a) (ne : a ≠ z) (s : a.inc = false) (t : Nat) :
    fast a t = fast (down t a) t := by
  rw [fast_step h ne,s]; rfl

theorem fast_eq (h : OK a) (p : 0 < t) : fast a t = H (pow a) t := by
  induction a using wf.induction generalizing t with
  | h a ih =>
    by_cases e : a = z
    · subst a; exact (fast_zero t).trans (F_zero t).symm
    have q := down_sub t h e
    rw [fast_step h e]
    change _ = F a t
    cases s : a.inc with
    | false => exact (ih _ q q.1 p).trans (F_limit h e s _).symm
    | true =>
      rw [ite_eq_left rfl,F_successor h s p]
      suffices ∀ n j, 0 < j → iter (fast (down t a)) n j = iter (F (down t a)) n j from
        this t t p
      intro n
      induction n with
      | zero => exact fun _ _ => rfl
      | succ n ind =>
        intro j pj
        have u : fast (down t a) j = F (down t a) j := ih _ q q.1 pj
        rw [iter,iter,u]
        exact ind _ (Nat.lt_of_lt_of_le pj (H_ge (pow_ok q.1) j))

end ENX.Ord

namespace ENX
open ENX.Ord

/-- The two upper inequalities of unified Theorem 1.2, with the maximum
and the fast-growing recurrence stated without reference to the digit model. -/
theorem largest_gap_upper (n : Nat) (hn : 4 ≤ n) :
    let g := spacing (integerPoint n)
    0 < g ∧
    (∀ x : Point, (n:Rat) ≤ x.val → spacing x ≤ g ∧ (spacing x = g ↔ x.val = n)) ∧
    1/g ≤ (fast (tower (n-1)) 3 : Rat) ∧
    fast (tower (n-1)) 3 ≤ diagonal (n-1) := by
  have q := largest_gap n
  refine ⟨q.1,q.2,?_⟩
  unfold diagonal
  rw [fast_eq (tower_ok _) (by decide : 0 < 3),
    fast_eq (tower_ok _) (show 0 < n-1 by omega)]
  exact inverse_gap_upper n hn
end ENX
