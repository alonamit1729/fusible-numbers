import Pilot.Digit

/-! Live prefixes and limits, using the actual guarded digit test. -/
namespace Pilot.Digit

/-- A successful continuation can always be replaced by a single bit.
This statement concerns the test. Validity of the extended word is separate. -/
theorem replace_tail {P : Rat → Prop} {a : Rat} {p d : Nat} {w v : List Nat}
    (h : Run P a p (w ++ d :: v)) (j : Nat) : Run P a p (w ++ [j]) := by
  induction w generalizing a p with
  | nil => exact Or.inl rfl
  | cons e es ih =>
    rw [List.cons_append,Run] at h ⊢
    rcases h with h | ⟨ha, (⟨hl,hm,hr⟩ | ⟨b,hb,hr⟩)⟩
    · simp at h
    · exact Or.inr ⟨ha,Or.inl ⟨hl,hm,ih hr⟩⟩
    · exact Or.inr ⟨ha,Or.inr ⟨b,hb,ih hr⟩⟩

theorem valid_finer {w v : List Nat} {k d j : Nat}
    (h : Valid k (w ++ d :: v)) (le : d ≤ j) :
    Valid k w ∧ Valid k (w ++ [j]) := by
  induction w generalizing k with
  | nil =>
    change Valid k (d :: v) at h
    rw [Valid] at h
    exact ⟨True.intro,Nat.le_trans h.1 le,True.intro⟩
  | cons e es ih =>
    rw [List.cons_append,Valid] at h
    obtain ⟨h₁,h₂⟩ := ih h.2
    exact ⟨⟨h.1,h₁⟩,h.1,h₂⟩

theorem value_append (w v : List Nat) :
    value (w ++ v) = value w + value v := by
  induction w with
  | nil => simp [value,Rat.zero_add]
  | cons e es ih => rw [List.cons_append,value,ih,value,Rat.add_assoc]

/-- Each proper prefix of a valid accepted word represents a model
point approached strictly from below by other model points. -/
theorem prefix_limit {n d : Nat} {w v : List Nat}
    (hw : Valid 1 (w ++ d :: v)) (ha : Accept Model n (w ++ d :: v)) :
    Model ((n : Rat) + 1 - value w) ∧ Limit Model ((n : Rat) + 1 - value w) := by
  refine ⟨(integer_test n (valid_finer hw (Nat.le_refl d)).1).mpr (run_prefix ha),?_⟩
  intro t ht
  obtain ⟨j,le,small⟩ := fine_bit (ε := (n : Rat) + 1 - value w - t) (by grind) d
  have h := (integer_test n (valid_finer hw le).2).mpr (replace_tail ha j)
  rw [value_append,value,value] at h
  have := bit_pos j
  exact ⟨_,h,by grind only,by grind only⟩

end Pilot.Digit
