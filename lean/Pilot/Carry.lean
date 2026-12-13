import Pilot.Live

/-!
# Carrying at the last bit of a deficit

Doubling the last bit may cause a carry all the way to the unit boundary.
The first place where it stops becomes the final bit of the new test. Since
a final bit requires no outgoing transition, the earlier successful readings
suffice. This proves membership of the lower boundary at every nonempty
accepted word, before imposing any isolation hypothesis.
-/
namespace Pilot.Digit

variable {P : Rat → Prop} {a : Rat} {p k e d : Nat}

private theorem carryHead (le : k+1 ≤ e) :
    bit e + bit e = bit k ∨
    ∃ v, Valid (k+1) v ∧ Run P a p v ∧ value v = bit e + bit e := by
  cases e with
  | zero => omega
  | succ i =>
    rw [bit_twice]
    by_cases eq : i = k
    · exact Or.inl (by rw [eq])
    exact Or.inr ⟨[i],⟨by omega,True.intro⟩,Or.inl rfl,by rw [value,value,Rat.add_zero]⟩

/-- The tail either fills the whole remaining interval or leaves a valid
tail. In the first case continue carrying, in the second restore the head. -/
private theorem restoreHead {b : Rat} {q : Nat} {t : Rat}
    (le : k+1 ≤ e)
    (restore : ∀ v, Run P b q v → Run P a p (e :: v))
    (ih : t = bit e ∨ ∃ v, Valid (e+1) v ∧ Run P b q v ∧ value v = t) :
    bit e + t = bit k ∨
    ∃ v, Valid (k+1) v ∧ Run P a p v ∧ value v = bit e + t := by
  rcases ih with eq | ⟨v,hv,hr,hval⟩
  · rw [eq]
    exact carryHead le
  · exact Or.inr ⟨e :: v,⟨le,hv⟩,restore _ hr,by rw [value,hval]⟩

/-- One extra copy of the final bit stays inside the current interval.
Only the lower boundary (the full deficit) is represented separately. -/
theorem carryWord {w : List Nat}
    (hv : Valid (k+1) (w ++ [d])) (hr : Run P a p (w ++ [d])) :
    value (w ++ [d]) + bit d = bit k ∨
    ∃ v, Valid (k+1) v ∧ Run P a p v ∧ value v = value (w ++ [d]) + bit d := by
  induction w generalizing k a p with
  | nil =>
    rw [List.nil_append,Valid] at hv
    rw [List.nil_append,value,value,Rat.add_zero]
    exact carryHead hv.1
  | cons e es ih =>
    rw [List.cons_append,Valid] at hv
    rw [List.cons_append,Run] at hr
    rw [List.cons_append,value,Rat.add_assoc]
    rcases hr with h | ⟨ha,(⟨hl,hm,ht⟩ | ⟨b,hb,ht⟩)⟩
    · simp at h
    · exact restoreHead hv.1
        (fun _ h => Or.inr ⟨ha,Or.inl ⟨hl,hm,h⟩⟩) (ih hv.2 ht)
    · exact restoreHead hv.1
        (fun _ h => Or.inr ⟨ha,Or.inr ⟨b,hb,h⟩⟩) (ih hv.2 ht)

/-- The point one final-bit weight below any noninteger model point is
itself a model point. The carry that ends at the integer is included. -/
theorem predecessorCandidate {n : Nat} {w : List Nat}
    (hv : Valid 1 (w ++ [d])) (ha : Accept Model n (w ++ [d])) :
    Model ((n : Rat) + 1 - value (w ++ [d]) - bit d) := by
  rcases carryWord (k := 0) hv ha with eq | ⟨v,hv',hr,eq⟩
  · rw [bit] at eq
    rw [show (n : Rat) + 1 - value (w ++ [d]) - bit d = n by grind only]
    exact integer_model n
  · rw [show (n : Rat) + 1 - value (w ++ [d]) - bit d =
        (n : Rat) + 1 - value v by grind only]
    exact (integer_test n hv').mpr hr

/-- The entire interval of an accepted word lies in the current block. -/
theorem carryBound {w : List Nat}
    (hv : Valid (k+1) (w ++ [d])) (hr : Run P a p (w ++ [d])) :
    value (w ++ [d]) + bit d ≤ bit k := by
  rcases carryWord hv hr with eq | ⟨v,hv',_,eq⟩
  · rw [eq]; exact Rat.le_refl
  · rw [← eq]; exact Rat.le_of_lt (value_lt hv')

private theorem readHead {v : List Nat}
    (hv : Valid k v) (lo : bit e ≤ value v) (hi : value v < bit e + bit e) :
    ∃ vs, v = e :: vs ∧ Valid (e+1) vs := by
  cases v with
  | nil =>
    rw [value] at lo
    have := bit_pos e
    grind only
  | cons f fs =>
    rw [Valid] at hv
    have hf := first_interval hv.2
    by_cases eq : e = f
    · subst f; exact ⟨fs,rfl,hv.2⟩
    by_cases h : e < f
    · have := bit_mono (d := e+1) (e := f) (by omega)
      have := bit_twice e
      grind only
    · have := bit_mono (d := f+1) (e := e) (by omega)
      have := bit_twice f
      grind only

/-- A word strictly inside the interval of another word must continue it.
The strict upper bound on the deficit excludes the coarser sibling. -/
theorem interiorExtension {w v : List Nat}
    (hw : Valid (k+1) (w ++ [d])) (hr : Run P a p (w ++ [d]))
    (hv : Valid (k+1) v)
    (lo : value (w ++ [d]) < value v)
    (hi : value v < value (w ++ [d]) + bit d) :
    ∃ j js, v = (w ++ [d]) ++ j :: js := by
  induction w generalizing k a p v with
  | nil =>
    simp only [List.nil_append,value,Rat.add_zero] at lo hi
    obtain ⟨vs,rfl,_⟩ := readHead hv (Rat.le_of_lt lo) hi
    cases vs with
    | nil => rw [value,value] at lo; grind only
    | cons j js => exact ⟨j,js,rfl⟩
  | cons e es ih =>
    rw [List.cons_append,Valid] at hw
    rw [List.cons_append,Run] at hr
    rw [List.cons_append,value] at lo hi
    have bound : value (es ++ [d]) + bit d ≤ bit e := by
      rcases hr with h | ⟨_,(⟨_,_,ht⟩ | ⟨_,_,ht⟩)⟩
      · simp at h
      · exact carryBound hw.2 ht
      · exact carryBound hw.2 ht
    have := value_nonneg (es ++ [d])
    obtain ⟨vs,rfl,hvs⟩ := readHead (e := e) hv (by grind only) (by grind only)
    rw [value] at lo hi
    have sub : ∃ j js, vs = (es ++ [d]) ++ j :: js := by
      rcases hr with h | ⟨_,(⟨_,_,ht⟩ | ⟨_,_,ht⟩)⟩
      · simp at h
      · exact ih hw.2 ht hvs (by grind only) (by grind only)
      · exact ih hw.2 ht hvs (by grind only) (by grind only)
    obtain ⟨j,js,rfl⟩ := sub
    exact ⟨j,js,rfl⟩

/-- The lower boundary is the actual predecessor whenever the endpoint
is isolated. Any intervening point would extend the accepted word, making
that endpoint a limit by the live-prefix theorem. -/
theorem isolatedPredecessor {n : Nat} {w : List Nat}
    (hv : Valid 1 (w ++ [d])) (ha : Accept Model n (w ++ [d]))
    (isol : ¬ Limit Model ((n : Rat) + 1 - value (w ++ [d]))) :
    Pred Model ((n : Rat) + 1 - value (w ++ [d]))
      ((n : Rat) + 1 - value (w ++ [d]) - bit d) := by
  have := bit_pos d
  refine ⟨predecessorCandidate hv ha, by grind only, ?_⟩
  intro z mz lt
  apply Classical.byContradiction
  intro h
  have bound := carryBound (k := 0) hv ha
  rw [bit] at bound
  have := value_nonneg (w ++ [d])
  obtain ⟨v,hv',hr,eq⟩ := (unit_iff (n := n)).mpr ⟨mz,by grind only⟩
  obtain ⟨j,js,rfl⟩ := interiorExtension (k := 0) hv ha hv'
    (by grind only) (by grind only)
  exact isol (prefix_limit hv' hr).2

/-- A limit endpoint admits all finer subtractions, including the
immediate next bit. The same-width subtraction is handled by the carry. -/
theorem limitSubtraction {n : Nat} {w : List Nat}
    (hv : Valid 1 (w ++ [d])) (ha : Accept Model n (w ++ [d]))
    (lim : Limit Model ((n : Rat) + 1 - value (w ++ [d])))
    {j : Nat} (le : d ≤ j) :
    Model ((n : Rat) + 1 - value (w ++ [d]) - bit j) := by
  by_cases eq : d = j
  · subst j; exact predecessorCandidate hv ha
  obtain ⟨z,mz,gt,lt⟩ := lim _ (show (n : Rat) + 1 - value (w ++ [d]) - bit d <
      (n : Rat) + 1 - value (w ++ [d]) from by have := bit_pos d; grind only)
  have bound := carryBound (k := 0) hv ha
  rw [bit] at bound
  have := value_nonneg (w ++ [d])
  obtain ⟨v,hv',hr,he⟩ := (unit_iff (n := n)).mpr ⟨mz,by grind only⟩
  obtain ⟨i,is,rfl⟩ := interiorExtension (k := 0) hv ha hv'
    (by grind only) (by grind only)
  have fine : Valid 1 ((w ++ [d]) ++ [j]) := by
    have extend : ∀ (k : Nat) (s : List Nat), Valid k (s ++ [d]) →
        Valid k ((s ++ [d]) ++ [j]) := by
      intro k s
      induction s generalizing k with
      | nil =>
        intro h
        exact ⟨h.1,by omega,True.intro⟩
      | cons e es ih =>
        intro h
        exact ⟨h.1,ih _ h.2⟩
    exact extend _ w hv
  have hm := (integer_test n fine).mpr (replace_tail hr j)
  rw [value_append,value,value,Rat.add_zero] at hm
  rw [show (n : Rat) + 1 - value (w ++ [d]) - bit j =
      (n : Rat) + 1 - (value (w ++ [d]) + bit j) by grind only]
  exact hm

private theorem splitLast (xs : List Nat) : xs = [] ∨ ∃ w d, xs = w ++ [d] := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rcases ih with rfl | ⟨w,d,rfl⟩
    · exact Or.inr ⟨[],x,rfl⟩
    · exact Or.inr ⟨x::w,d,rfl⟩

/-- Statement without word parameters. Every positive isolated point has
a predecessor at a strictly fractional power-of-two distance. -/
theorem isolatedStep {x : Rat} (hx : Model x) (pos : 0 < x)
    (isol : ¬ Limit Model x) :
    ∃ d : Nat, 0 < d ∧ Pred Model x (x - bit d) := by
  obtain ⟨m,hm⟩ := hx
  induction m with
  | zero =>
    rw [Stage] at hm
    grind only
  | succ n ih =>
    rw [Stage] at hm
    rcases hm with h | ⟨xs,hv,ha,eq⟩
    · exact ih h
    have ha' := stage_test.mp ha
    rcases splitLast xs with rfl | ⟨w,j,rfl⟩
    · rw [value] at eq
      have eq : x = (n:Rat) + 1 := by grind only
      exact False.elim (isol (eq.symm ▸ integer_limit n))
    · have last : ∀ (w : List Nat) k, Valid k (w ++ [j]) → k ≤ j := by
        intro w
        induction w with
        | nil => exact fun _ h => h.1
        | cons i is hi =>
          intro k h
          have h1 : k ≤ i := h.1
          have h2 := hi (i+1) h.2
          omega
      refine ⟨j,last w 1 hv,?_⟩
      rw [eq]
      exact isolatedPredecessor hv ha' (eq ▸ isol)

end Pilot.Digit

