import Results.Gaps

namespace ENX
open Pilot Pilot.Digit

/-- k further strict transitions, followed by one last digit at zero. -/
structure Chain (i k : Nat) (x : Rat) (a : Nat → Rat) : Prop where
  start : a 0 = x
  stop : a k = 0
  point : ∀ j, j ≤ k → Model (a j) ∧ OnMesh (a j) (i+j)
  drops : ∀ j, j < k → a (j+1) < a j

theorem read_chain {x : Rat} {p i k : Nat} (mx : Model x) (pi : p ≤ i)
    (align : OnMesh x (i-p)) (ok : Run Model x p (ones i (k+1)))
    (fail : ¬ Run Model x p (ones i (k+2))) :
    ∃ a, Chain i k x a ∧ (0 < k → Limit Model x → a 1 = x - bit (i+1-p)) := by
  induction k generalizing x p i with
  | zero =>
    have x0 : x = 0 := by
      by_cases pos : 0 < x
      · obtain ⟨b,q,_,_,_,_,_,step⟩ := safeStep mx pos pi (Nat.lt_succ_self i) align
        exact False.elim (fail ((step [i+2]).mpr (Or.inl rfl)))
      · have := nonneg mx
        grind only
    refine ⟨fun _ => x,⟨rfl,x0,fun j _ => ⟨mx,align.finer (by omega)⟩,
      fun j h => by omega⟩,fun h => by omega⟩
  | succ k ih =>
    have pos : 0 < x := by
      rw [ones,Run] at ok
      exact ok.resolve_left (by rw [ones]; simp) |>.1
    obtain ⟨b,q,mb,lt,qi,hb,how,step⟩ := safeStep mx pos pi (Nat.lt_succ_self i) align
    rw [ones,step] at ok fail
    obtain ⟨a,c,_⟩ := ih mb qi hb ok fail
    let f : Nat → Rat := fun j => match j with | 0 => x | l+1 => a l
    refine ⟨f,⟨rfl,c.stop,?_,?_⟩,?_⟩
    · intro j h
      cases j with
      | zero => exact ⟨mx,align.finer (by omega)⟩
      | succ j =>
        rw [show i+(j+1)=i+1+j by omega]
        exact c.point j (by omega)
    · intro j h
      cases j with
      | zero => exact show a 0 < x by rwa [c.start]
      | succ j => exact c.drops j (by omega)
    · intro _ lim
      change a 0 = _
      rw [c.start]
      rcases how with h | h
      · exact h.2.1
      · exact False.elim (pred_not_limit h.1 lim)

/-- The distance at integer n is 2^(-k-1) and there are exactly
k strict drops of aligned fusible states in this computation. -/
theorem integer_chain (n : Nat) :
    ∃ (k : Nat) (a : Nat → Rat), spacing (integerPoint n) = 1/(2:Rat)^(k+1) ∧
      n ≤ k ∧ Chain 0 k (n:Rat) a ∧
      (0 < n → a 1 = (n:Rat) - 1/2) := by
  obtain ⟨k,g⟩ := gap_exists (integer_model n)
  obtain ⟨j,f⟩ := gap_exists (integer_model 0)
  have := f.later g (Nat.zero_le _)
  have nk : n ≤ k := by omega
  obtain ⟨u,v⟩ := gap_ones g
  obtain ⟨a,c,h⟩ := read_chain (integer_model n) (Nat.le_refl 0) (nat_mesh n 0) u v
  refine ⟨k,a,?_,nk,c,?_⟩
  · rw [spacing_eq (integerPoint n) g,bit_formula]
  · intro pos
    have lim : Limit Model (n:Rat) := by
      cases n with
      | zero => omega
      | succ m => simpa using integer_limit m
    exact h (by omega) lim
end ENX
