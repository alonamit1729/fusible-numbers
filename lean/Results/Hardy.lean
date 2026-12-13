import Results.CNF

namespace ENX.Ord

variable {a b c u v : Ord} {i j n t : Nat}

def tick (a : Ord) (t : Nat) := if a.inc then t+1 else t

open Classical in
noncomputable def H : Ord → Nat → Nat :=
  wf.fix (C := fun _ => Nat → Nat) (fun a recH t =>
    if h : OK a ∧ a ≠ z then recH (down t a) (down_sub t h.1 h.2) (tick a t) else t)

theorem H_step (ha : OK a) (ne : a ≠ z) (t : Nat) :
    H a t = H (down t a) (tick a t) := by
  unfold H
  rw [WellFounded.fix_eq]
  simp only [dite_eq_left (show OK a ∧ a ≠ z from ⟨ha,ne⟩)]

@[simp] theorem H_zero (t : Nat) : H z t = t := by
  unfold H
  rw [WellFounded.fix_eq]
  simp

theorem tick_ge (a : Ord) (t : Nat) : t ≤ tick a t := by unfold tick; split <;> omega

theorem H_ge (ha : OK a) (t : Nat) : t ≤ H a t := by
  induction a using wf.induction generalizing t with
  | h a ih =>
    by_cases e : a = z
    · simp [e]
    have p := down_sub t ha e
    rw [H_step ha e]
    exact Nat.le_trans (tick_ge a t) (ih _ p p.1 _)

inductive Trace : Ord → Nat → Ord → Nat → Prop
  | refl (a : Ord) (t : Nat) : Trace a t a t
  | step {a b : Ord} {t j : Nat} (o : OK a) (ne : a ≠ z)
      (rest : Trace (down t a) (tick a t) b j) : Trace a t b j

theorem Trace.sound (h : Trace a t b j) : t ≤ j ∧ H a t = H b j := by
  induction h with
  | refl => exact ⟨Nat.le_refl _,rfl⟩
  | step o ne _ ih => exact ⟨Nat.le_trans (tick_ge _ _) ih.1,(H_step o ne _).trans ih.2⟩

/-- Every smaller target of norm strictly below the initial argument is visited. -/
theorem visit (ha : OK a) (hb : OK b) (lt : b < a) (h : norm b < t) :
    ∃ j, Trace a t b j := by
  induction a using wf.induction generalizing t with
  | h a ih =>
    have ne : a ≠ z := by intro e; subst a; exact not_lt_zero _ lt
    have q := down_sub t ha ne
    rcases no_skip ha hb lt h with l|rfl
    · obtain ⟨j,p⟩ := ih _ q q.1 l (Nat.lt_of_lt_of_le h (tick_ge a t))
      exact ⟨j,.step ha ne p⟩
    · exact ⟨_,.step ha ne (.refl _ _)⟩

theorem visit_value (ha : OK a) (hb : OK b) (lt : b < a) (h : norm b < t) :
    ∃ j, t ≤ j ∧ H a t = H b j := by
  obtain ⟨j,p⟩ := visit ha hb lt h
  exact ⟨j,p.sound⟩

theorem suffix (ha : OK a) (hv : OK v) (lo : Below a v) (i t : Nat) :
    H (node a i v) t = H (node a i z) (H v t) := by
  induction v using wf.induction generalizing t with
  | h v ih =>
    cases v with
    | z => simp
    | node b j u =>
      have q := down_sub t hv (by simp)
      rw [H_step (show OK (node a i (node b j u)) from ⟨ha,hv,lo⟩) (by simp),
        H_step hv (by simp),down]
      exact ih _ q q.1 (lo.smaller q.2) _

/-- Iteration by n applications, including the identity at zero. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0,t => t
  | n+1,t => iter f n (f t)

noncomputable def F (a : Ord) := H (pow a)
noncomputable def Feps (j : Nat) := F (tower j) j

theorem copies (ha : OK a) (n t : Nat) :
    H (keep a n z) t = iter (F a) n t := by
  induction n generalizing t with
  | zero => exact H_zero t
  | succ n ih =>
    let w := expand a a.inc (down t a) t
    obtain ⟨ow,lw⟩ := expand_ok a a.inc t (fun e => down_sub t ha e)
    have p : F a t = H w (tick (pow a) t) := H_step (pow_ok ha) (by simp [pow]) t
    rw [keep,H_step (show OK (node a n z) from ⟨ha,True.intro,True.intro⟩)
        (by simp),down,iter,p,← ih]
    cases n with
    | zero => simp [keep,w,pow]
    | succ n => exact suffix ha ow lw n _

theorem F_zero (t : Nat) : F z t = t+1 := by
  unfold F
  rw [H_step (pow_ok (show OK z from True.intro)) (by simp [pow])]
  exact H_zero (t+1)

theorem F_successor (ha : OK a) (s : a.inc = true) (pos : 0 < t) :
    F a t = iter (F (down t a)) t t := by
  have ne : a ≠ z := by intro e; subst a; cases s
  have p := down_sub t ha ne
  rw [← copies p.1]
  unfold F
  rw [H_step (pow_ok ha) (by simp [pow]),pow,down,keep,expand,ite_eq_right ne,s,
    ite_eq_left rfl]
  cases t with
  | zero => omega
  | succ t => simp [keep,tick,inc,ne]

theorem F_limit (ha : OK a) (ne : a ≠ z) (s : a.inc = false) (t : Nat) :
    F a t = F (down t a) t := by
  unfold F
  rw [H_step (pow_ok ha) (by simp [pow])]
  simp [pow,down,keep,expand,tick,inc,ne,s]


theorem H_one (t : Nat) : H (nat 1) t = t+1 := F_zero t

theorem iter_one (n t : Nat) : iter (F z) n t = t+n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [iter,F_zero,ih]; omega

theorem F_one (t : Nat) (ht : 0 < t) : F (nat 1) t = t*2 := by
  rw [F_successor (show OK (nat 1) from pow_ok True.intro) rfl ht]
  change iter (F z) t t = _
  rw [iter_one]; omega

theorem iter_double (n t : Nat) (ht : 0 < t) :
    iter (F (nat 1)) n t = t * 2^n := by
  induction n generalizing t with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter,F_one t ht,ih _ (by omega),Nat.pow_succ,Nat.mul_right_comm,Nat.mul_assoc]

theorem F_two (t : Nat) (ht : 0 < t) : F (nat 2) t = t*2^t := by
  rw [F_successor (show OK (nat 2) from ⟨True.intro,True.intro,True.intro⟩) rfl ht]
  exact iter_double t t ht

theorem norm_down (h : norm a ≤ t) : norm (down t a) ≤ t := by
  induction a with
  | z => exact h
  | node a i v ha hv =>
    rw [norm] at h
    cases v with
    | node =>
      rw [down,norm]
      have := hv (by omega)
      omega
    | z =>
      have := ha (by omega)
      have he : norm (expand a a.inc (down t a) t) ≤ t := by
        unfold expand
        split
        · rw [norm]; omega
        · rw [norm,norm]; split <;> omega
      cases i with
      | zero => exact he
      | succ i => rw [down,keep,norm]; omega

theorem inc_same (s : a.inc = true) (t j : Nat) : down t a = down j a := by
  induction a with
  | z => rfl
  | node a i v _ ih =>
    cases v with
    | z => simp [inc] at s; simp [down,s,expand]
    | node => rw [down,down,ih s]

theorem limit_mono (ha : OK a) (ne : a ≠ z) (s : a.inc = false)
    (ht : 0 < t) (tj : t < j) : down t a < down j a := by
  induction a with
  | z => contradiction
  | node a i v ih iv =>
    obtain ⟨oa,ov,_⟩ := ha
    cases v with
    | node =>
      rw [down,down]
      exact lex.mpr (.inr ⟨rfl,.inr ⟨rfl,iv ov (by simp) s⟩⟩)
    | z =>
      have e : a ≠ z := by simpa [inc] using s
      have l : expand a a.inc (down t a) t < expand a a.inc (down j a) j := by
        rw [expand,expand,ite_eq_right e,ite_eq_right e]
        cases q : a.inc with
        | false => exact lex.mpr (.inl (ih oa e q))
        | true =>
          rw [inc_same q t j]
          exact lex.mpr (.inr ⟨rfl,.inl (by simp; omega)⟩)
      cases i with
      | zero => exact l
      | succ i => exact lex.mpr (.inr ⟨rfl,.inr ⟨rfl,l⟩⟩)

/-- Above the coefficient norm, comparison in the numerical argument
follows from visitation applied to the first step of the shorter run. -/
theorem H_mono (ha : OK a) (h : norm a ≤ t) (tj : t ≤ j) : H a t ≤ H a j := by
  induction a using wf.induction generalizing t j with
  | h a ih =>
    by_cases e : a = z
    · simp [e,tj]
    by_cases eq : t = j
    · subst j; exact Nat.le_refl _
    have q := down_sub t ha e
    have p := norm_down h
    rw [H_step ha e,H_step ha e j]
    cases s : a.inc with
    | true =>
      rw [inc_same s j t]
      simp only [tick,s,ite_true]
      exact ih _ q q.1 (by omega) (by omega)
    | false =>
      have pt : 0 < t := by
        cases a with
        | z => contradiction
        | node => rw [norm] at h; omega
      have l := limit_mono ha e s pt (show t < j by omega)
      obtain ⟨u,ju,eq⟩ := visit_value (t:=j) (down_sub j ha e).1 q.1 l (by omega)
      simp only [tick,s,Bool.false_eq_true,ite_false]
      rw [eq]
      exact ih _ q q.1 p (by omega)

theorem tower_norm (n : Nat) : norm (tower n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tower,pow,norm,ih]

theorem tower_mono (n t j : Nat) (p : 0 < t) (le : t ≤ j) :
    F (tower n) t ≤ F (tower n) j :=
  H_mono (tower_ok (n+1)) (by change norm (tower (n+1)) ≤ t; rw [tower_norm]; omega) le

end ENX.Ord

