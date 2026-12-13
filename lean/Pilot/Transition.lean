import Pilot.Translate
import Pilot.Carry
namespace Pilot.Digit

/-- An aligned positive state permits either the aligned subtraction at
a limit, or an immediate predecessor on the next coarser mesh. -/
theorem destinations {a : Rat} {e : Nat} (ma : Model a) (ha : 0 < a)
    (mesh : OnMesh a (e+1)) :
    (Limit Model a ∧ Model (a-bit (e+1))) ∨
    ∃ b, Pred Model a b ∧ OnMesh b e := by
  obtain ⟨n,ms⟩ := ma
  induction n with
  | zero => rw [Stage] at ms; grind only
  | succ n ih =>
    rw [Stage] at ms
    rcases ms with h | ⟨w,hw,hr,eq⟩
    · exact ih h
    have test := stage_test.mp hr
    rcases last_cases w with rfl | ⟨u,d,rfl⟩
    · rw [value] at eq
      rw [show a = (n:Rat)+1 by grind only]
      exact .inl ⟨integer_limit n,one_bit_model n (e+1)⟩
    rw [eq] at mesh ⊢
    have bound := last_index hw mesh
    by_cases h : Limit Model ((n:Rat)+1-value (u++[d]))
    · exact .inl ⟨h,limitSubtraction hw test h bound⟩
    · right
      refine ⟨_, isolatedPredecessor hw test h, ?_⟩
      cases d with
      | zero => have := (valid_last hw).1; omega
      | succ d =>
        have hi : OnMesh ((n:Rat)+1) d := by
          simpa [Rat.intCast_natCast] using OnMesh.integer ((n:Int)+1) d
        have m := ((hi.sub (stem_mesh hw)).sub (OnMesh.bit_self d)).finer
          (show d ≤ e by omega)
        rw [show (n:Rat)+1-value (u++[d+1])-bit (d+1) =
            (n:Rat)+1-value u-bit d by
          have := bit_twice d
          rw [value_append,value,value]
          grind only]
        exact m

/-- k is the last original exponent, p the number of doublings, d the
next original exponent. Every nonzero state has a legitimate transition,
with the next alignment invariant and the full equivalence on all tails.
In particular d-p really is positive. -/
theorem safeStep {a : Rat} {k p d : Nat} (ma : Model a) (ha : 0 < a)
    (pk : p ≤ k) (kd : k < d) (mesh : OnMesh a (k-p)) :
    ∃ b q, Model b ∧ b < a ∧ q ≤ d ∧ OnMesh b (d-q) ∧
      ((Limit Model a ∧ b = a-bit (d-p) ∧ q = p) ∨
        (Pred Model a b ∧ q = p+1)) ∧
      ∀ ds, Run Model a p (d::ds) ↔ Run Model b q ds := by
  have eq : d-p = (d-(p+1))+1 := by omega
  have align := mesh.finer (show k-p ≤ (d-(p+1))+1 by omega)
  rcases destinations ma ha align with ⟨lim,sub⟩ | ⟨b,pred,bm⟩
  · rw [← eq] at sub align
    have := bit_pos (d-p)
    exact ⟨_,p,sub,by grind only,by omega,align.sub (OnMesh.bit_self _),
      .inl ⟨lim,rfl,rfl⟩,fun ds => run_limit lim ha p d ds sub⟩
  · exact ⟨b,p+1,pred.1,pred.2.1,by omega,bm,.inr ⟨pred,rfl⟩,run_pred pred ha p d⟩

end Pilot.Digit
