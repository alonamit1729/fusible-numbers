import Results.Hierarchy
/-! The comparison ignores matching prefixes. Only the part below a
strictly smaller exponent or coefficient needs a coefficient bound. -/
namespace ENX.Ord

def Near (s : Nat) : ENX.Ord → ENX.Ord → Prop
  | z,z => False
  | z,node .. => True
  | node ..,z => False
  | node b j w,node a i v =>
    (Near s b a ∧ j+1 ≤ s ∧ norm w ≤ s) ∨
    b=a ∧ ((j<i ∧ norm w ≤ s) ∨ j=i ∧ Near s w v)

variable {a b v : ENX.Ord} {s t j : Nat}

theorem Near.lt (l : Near s b a) : b < a := by
  induction b generalizing a with
  | z => cases a <;> exact l
  | node b i w hb hw =>
    cases a with
    | z => exact False.elim l
    | node a k v =>
      rcases l with ⟨p,_,_⟩|⟨e,⟨p,_⟩|⟨q,p⟩⟩
      · exact lex.mpr (.inl (hb p))
      · exact lex.mpr (.inr ⟨e,.inl p⟩)
      · exact lex.mpr (.inr ⟨e,.inr ⟨q,hw p⟩⟩)

theorem near_small (l : b < a) (h : norm b ≤ s) : Near s b a := by
  induction b generalizing a with
  | z => cases a <;> exact l
  | node b i w hb hw =>
    cases a with
    | z => contradiction
    | node a k v =>
      rw [norm] at h
      rcases lex.mp l with p|⟨e,p|⟨q,p⟩⟩
      · exact .inl ⟨hb p (by omega),by omega,by omega⟩
      · exact .inr ⟨e,.inl ⟨p,by omega⟩⟩
      · exact .inr ⟨e,.inr ⟨q,hw p (by omega)⟩⟩

theorem near_step (oa : OK a) (ob : OK b) (l : Near s b a) (st : s < t) :
    Near s b (down t a) ∨ a.inc = true ∧ b = down t a := by
  induction a generalizing b with
  | z => cases b <;> contradiction
  | node a i v ha hv =>
    obtain ⟨o,p,_⟩ := oa
    cases v with
    | node =>
      rw [down]
      cases b with
      | z => exact .inl True.intro
      | node c j w =>
        rcases l with r|⟨rfl,r|⟨rfl,u⟩⟩
        · exact .inl (.inl r)
        · exact .inl (.inr ⟨rfl,.inl r⟩)
        · rcases hv p ob.2.1 u with q|⟨inc,q⟩
          · exact .inl (.inr ⟨rfl,.inr ⟨rfl,q⟩⟩)
          · rw [q]; exact .inr ⟨inc,rfl⟩
    | z =>
      have ex : ∀ w, OK w → Near s w (pow a) →
          Near s w (expand a a.inc (down t a) t) ∨ a = z ∧ w = expand a a.inc (down t a) t := by
        intro w ow u
        rw [expand]; split
        next e =>
          subst a
          cases w with
          | z => exact .inr ⟨rfl,rfl⟩
          | node c j r => cases c <;> cases r <;> simp [Near,pow] at u
        next ne =>
          cases w with
          | z => exact .inl True.intro
          | node c j r =>
            rcases u with ⟨ca,h,g⟩|⟨_,bad|⟨_,bad⟩⟩
            · rcases ha o ow.1 ca with q|⟨inc,eq⟩
              · exact .inl (.inl ⟨q,h,g⟩)
              · exact .inl (.inr ⟨eq,.inl ⟨by simp [inc]; omega,g⟩⟩)
            · have := bad.1; omega
            · cases r <;> contradiction
      rw [down]
      cases i with
      | zero =>
        rcases ex b ob l with q|⟨eq,q⟩
        · exact .inl q
        · subst a; exact .inr ⟨rfl,q⟩
      | succ i =>
        rw [keep]
        cases b with
        | z => exact .inl True.intro
        | node c j w =>
          rcases l with r|⟨rfl,⟨ji,h⟩|⟨_,u⟩⟩
          · exact .inl (.inl r)
          · by_cases e : j = i
            · subst j
              rcases ex w ob.2.1 (near_small (lt_pow_iff.mpr ob.2.2) h) with q|⟨eq,q⟩
              · exact .inl (.inr ⟨rfl,.inr ⟨rfl,q⟩⟩)
              · subst c; rw [q]; exact .inr ⟨rfl,rfl⟩
            · exact .inl (.inr ⟨rfl,.inl ⟨by omega,h⟩⟩)
          · cases w <;> contradiction

theorem near_visit (oa : OK a) (ob : OK b) (l : Near s b a) (st : s < t) :
    ∃ j, t ≤ j ∧ H a t = H b j := by
  induction a using wf.induction generalizing t with
  | h a ih =>
    have nz : a ≠ z := by intro e; subst a; exact not_lt_zero _ l.lt
    have d := down_sub t oa nz
    have ge := tick_ge a t
    rw [H_step oa nz]
    rcases near_step oa ob l st with q|⟨_,e⟩
    · obtain ⟨u,h,v⟩ := ih _ d d.1 q (Nat.lt_of_lt_of_le st ge)
      exact ⟨u,Nat.le_trans ge h,v⟩
    · exact ⟨_,ge,by rw [e]⟩

theorem near_down (o : OK a) (nz : a ≠ z) (lim : a.inc = false)
    (p : 0 < t) (h : t < j) : Near t (down t a) (down j a) := by
  induction a with
  | z => contradiction
  | node a i v ha hv =>
    obtain ⟨oa,ov,_⟩ := o
    cases v with
    | node =>
      rw [down,down]
      exact .inr ⟨rfl,.inr ⟨rfl,hv ov (by simp) lim⟩⟩
    | z =>
      have e : a ≠ z := by simpa [inc] using lim
      have u : Near t (expand a a.inc (down t a) t) (expand a a.inc (down j a) j) := by
        rw [expand,expand,ite_eq_right e,ite_eq_right e]
        cases q : a.inc with
        | false => exact .inl ⟨ha oa e q,by simp; omega,Nat.zero_le _⟩
        | true => exact .inr ⟨inc_same q _ _,.inl ⟨by simp; omega,Nat.zero_le _⟩⟩
      cases i with
      | zero => exact u
      | succ i => exact .inr ⟨rfl,.inr ⟨rfl,u⟩⟩

/-- Strict comparison without any norm restriction, even when
the input is smaller than a coefficient deep in the index. -/
theorem H_strict (o : OK a) (p : 0 < t) (h : t < j) : H a t < H a j := by
  induction a using wf.induction generalizing t j with
  | h a ih =>
    by_cases e : a = z
    · simpa [e]
    have q := down_sub t o e
    rw [H_step o e,H_step o e j]
    cases s : a.inc with
    | true =>
      rw [inc_same s j t]
      simp only [tick,s,ite_true]
      exact ih _ q q.1 (by omega) (by omega)
    | false =>
      obtain ⟨u,ju,eq⟩ := near_visit (down_sub j o e).1 q.1 (near_down o e s p h) h
      simp only [tick,s,Bool.false_eq_true,ite_false]
      rw [eq]
      exact ih _ q q.1 p (by omega)

theorem fast_mono (o : OK a) (p : 0 < t) (h : t ≤ j) : fast a t ≤ fast a j := by
  by_cases e : t=j
  · subst j; exact Nat.le_refl _
  rw [fast_eq o p,fast_eq o (by omega)]
  exact Nat.le_of_lt (H_strict (pow_ok o) p (by omega))
end ENX.Ord
