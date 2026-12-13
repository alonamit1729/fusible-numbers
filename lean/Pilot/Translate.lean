import Pilot.Live

/-!
# Translating the test to an arbitrary model state

A point in the unit (n,n+1] is encoded by the word of its deficit from
n+1. Read that same word starting at n+1. Each proper prefix represents
a limit, so this second reading reaches the point with no shift, even if
the first reading did involve shifts.
-/

namespace Pilot.Digit

/-- Continue the second reading from an arbitrary prefix u of u ++ w.
No validity assumption on the continuation v is needed for this identity
of tests. -/
theorem read_from_prefix {n : Nat} {u w : List Nat}
    (hw : Valid 1 (u ++ w)) (ha : Accept Model n (u ++ w)) (v : List Nat) :
    Accept Model ((n : Rat) + 1 - value u) (w ++ v) ↔
    Accept Model ((n : Rat) + 1 - value (u ++ w)) v := by
  induction w generalizing u with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨_,hl⟩ := prefix_limit hw ha
    have hu := (valid_finer hw (Nat.le_refl d)).1
    have bound := value_lt (k := 0) hu
    rw [bit] at bound
    have hn : 0 ≤ (n : Rat) := Rat.natCast_nonneg
    have pos : 0 < (n : Rat) + 1 - value u := by grind only
    have hw' : Valid 1 ((u ++ [d]) ++ ds) := by simpa using hw
    have ha' : Accept Model n ((u ++ [d]) ++ ds) := by simpa using ha
    have hd := (integer_test n (valid_finer hw (Nat.le_refl d)).2).mpr
      (replace_tail ha d)
    have eq : (n : Rat) + 1 - value (u ++ [d]) =
        (n : Rat) + 1 - value u - bit (d-0) := by
      rw [value_append, value, value]
      grind only
    rw [eq] at hd
    have step := ih hw' ha'
    rw [eq, List.append_assoc, List.singleton_append] at step
    rw [List.cons_append]
    exact (run_limit hl pos 0 d (ds ++ v) hd).trans step

theorem read_from_next_integer {n : Nat} {w : List Nat}
    (hw : Valid 1 w) (ha : Accept Model n w) (v : List Nat) :
    Accept Model ((n+1 : Nat) : Rat) (w ++ v) ↔
    Accept Model ((n : Rat) + 1 - value w) v := by
  have h := read_from_prefix (n := n) (u := []) (w := w) hw ha v
  rw [List.nil_append, value, show (n : Rat) + 1 - 0 = ((n+1 : Nat) : Rat)
      by grind] at h
  exact h

/-- Strict concatenation case of the noninteger test in Section 2.
The empty prefix and empty continuation are both allowed. -/
theorem translate_test {n : Nat} {w v : List Nat} {a : Rat}
    (hw : Valid 1 w) (ha : Accept Model n w)
    (eq : a = (n : Rat) + 1 - value w) (hv : Valid 1 (w ++ v)) :
    Model (a + 1 - value v) ↔ Accept Model a v := by
  have h := (integer_test (n+1) hv).trans (read_from_next_integer hw ha v)
  rw [← eq, value_append, show ((n+1 : Nat) : Rat) + 1 - (value w + value v) =
      a + 1 - value v by grind] at h
  exact h

/-- Translation by one holds on the entire model, including zero. -/
theorem model_add_one {a : Rat} (ha : Model a) : Model (a + 1) := by
  obtain ⟨n,h⟩ := ha
  induction n with
  | zero =>
    rw [Stage] at h
    rw [h, Rat.zero_add]
    exact integer_model 1
  | succ n ih =>
    rw [Stage] at h
    rcases h with h | ⟨w,hw,ha,eq⟩
    · exact ih h
    have test := translate_test (v := []) hw (stage_test.mp ha) eq (by simpa using hw)
    rw [value, show a + 1 - 0 = a + 1 by grind only] at test
    exact test.mpr True.intro


theorem last_cases (w : List Nat) :
    w = [] ∨ ∃ u d, w = u ++ [d] := by
  cases h : w.reverse with
  | nil => left; simpa using congrArg List.reverse h
  | cons d ds =>
    right
    exact ⟨ds.reverse,d,by simpa using congrArg List.reverse h⟩

theorem valid_last {k d : Nat} {u v : List Nat}
    (h : Valid k (u ++ d :: v)) : k ≤ d ∧ Valid (d+1) v := by
  induction u generalizing k with
  | nil => exact h
  | cons c cs ih =>
    rw [List.cons_append, Valid] at h
    obtain ⟨hle,hv⟩ := ih h.2
    exact ⟨by have := h.1; omega,hv⟩

theorem valid_extend {k d : Nat} {u v : List Nat}
    (h : Valid k (u ++ [d])) (hv : Valid (d+1) v) :
    Valid k (u ++ d :: v) := by
  induction u generalizing k with
  | nil => exact ⟨(valid_last h).1,hv⟩
  | cons c cs ih =>
    rw [List.cons_append, Valid] at h
    exact ⟨h.1, ih h.2⟩

/-- Subtracting the last bit is a carry on the deficit. If the next
coarser sibling would repeat an exponent, strip off the last bit and
repeat the same argument one level up. -/
theorem lower_boundary {n d : Nat} {u : List Nat}
    (hw : Valid 1 (u ++ [d])) (ha : Accept Model n (u ++ [d])) :
    Model ((n : Rat) + 1 - value (u ++ [d]) - bit d) := by
  induction d generalizing u with
  | zero => have := (valid_last hw).1; omega
  | succ d ih =>
    have eq : (n : Rat) + 1 - value (u ++ [d+1]) - bit (d+1) =
        (n : Rat) + 1 - value u - bit d := by
      rw [value_append, value, value]
      have := bit_twice d
      grind only
    rw [eq]
    rcases last_cases u with rfl | ⟨t,j,rfl⟩
    · rw [value, show (n : Rat) + 1 - 0 = (n : Rat) + 1 by grind only]
      exact one_bit_model n d
    have hw' := (valid_finer hw (Nat.le_refl _)).1
    have ha' : Accept Model n (t ++ [j]) := run_prefix ha
    rw [List.append_assoc, List.singleton_append] at hw
    have hj := (valid_last hw).2
    rw [Valid] at hj
    by_cases he : j = d
    · subst j
      exact ih hw' ha'
    have hv : Valid 1 ((t ++ [j]) ++ [d]) := by
      rw [List.append_assoc, List.singleton_append]
      exact valid_extend hw' ⟨by omega,True.intro⟩
    have h := (integer_test n hv).mpr (replace_tail ha d)
    have hs : (n : Rat) + 1 - value ((t ++ [j]) ++ [d]) =
        (n : Rat) + 1 - value (t ++ [j]) - bit d := by
      rw [value_append, value, value]; grind only
    rwa [hs] at h

theorem tail_alternatives {v : List Nat} {d : Nat}
    (h : value v ≤ bit d) : Valid 0 v → v = [d] ∨ Valid (d+1) v := by
  intro hv
  cases v with
  | nil => exact Or.inr True.intro
  | cons c cs =>
    rw [Valid] at hv
    by_cases hc : d+1 ≤ c
    · exact Or.inr ⟨hc,hv.2⟩
    have := bit_mono (show c ≤ d by omega)
    have hn := value_nonneg cs
    rw [value] at h
    have h0 : value cs = 0 := by grind only
    have eq := unique_word (w := c::cs) (k := 0) ⟨hv.1,hv.2⟩
      (v := [d]) ⟨Nat.zero_le d, True.intro⟩ (by rw [value,value,value]; grind only)
    exact Or.inl eq

/-- Full word form of the test at a point with a nonempty deficit.
The allowed tail now includes equality with the final bit. -/
theorem last_bit_test {n d : Nat} {u v : List Nat} {a : Rat}
    (hw : Valid 1 (u ++ [d])) (ha : Accept Model n (u ++ [d]))
    (eq : a = (n : Rat) + 1 - value (u ++ [d]))
    (hv : Valid 0 v) (le : value v ≤ bit d) :
    Model (a + 1 - value v) ↔ Accept Model a v := by
  rcases tail_alternatives le hv with rfl | finer
  · have h := model_add_one (lower_boundary hw ha)
    rw [← eq, show a - bit d + 1 = a + 1 - value [d] by
      rw [value,value]; grind only] at h
    exact ⟨fun _ => Or.inl rfl, fun _ => h⟩
  · apply translate_test hw ha eq
    rw [List.append_assoc, List.singleton_append]
    exact valid_extend hw finer

/-- Being an integer multiple of the dyadic mesh 2^(-d). -/
def OnMesh (x : Rat) (d : Nat) : Prop := ∃ k : Int, x = (k : Rat) * bit d

theorem OnMesh.integer (z : Int) (d : Nat) : OnMesh z d := by
  induction d with
  | zero => exact ⟨z,by rw [bit]; grind only⟩
  | succ d ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+k,?_⟩
    rw [Rat.intCast_add,Rat.add_mul,← Rat.mul_add,bit_twice]
    exact h

theorem OnMesh.finer {x : Rat} {c d : Nat} (hx : OnMesh x c)
    (h : c ≤ d) : OnMesh x d := by
  induction d with
  | zero => have : c = 0 := by omega
            exact this ▸ hx
  | succ d ih =>
    by_cases he : c = d+1
    · exact he ▸ hx
    obtain ⟨k,hk⟩ := ih (by omega)
    refine ⟨k+k,?_⟩
    rw [Rat.intCast_add,Rat.add_mul,← Rat.mul_add,bit_twice]
    exact hk

theorem OnMesh.add {x y : Rat} {d : Nat} (hx : OnMesh x d) (hy : OnMesh y d) :
    OnMesh (x+y) d := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨i+j,by rw [Rat.intCast_add,Rat.add_mul,hi,hj]⟩

theorem OnMesh.sub {x y : Rat} {d : Nat} (hx : OnMesh x d) (hy : OnMesh y d) :
    OnMesh (x-y) d := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨i-j,by rw [Rat.intCast_sub,hi,hj]; grind⟩

theorem OnMesh.bit_self (d : Nat) : OnMesh (bit d) d :=
  ⟨1,by rw [Rat.intCast_one,Rat.one_mul]⟩

theorem OnMesh.minimal {x : Rat} {d : Nat} (hx : OnMesh x d) (pos : 0 < x) :
    bit d ≤ x := by
  obtain ⟨k,rfl⟩ := hx
  have hk : (0:Int) < k := by
    rw [← Rat.intCast_lt_intCast, ← Rat.mul_lt_mul_right (bit_pos d)]
    simpa [Rat.zero_mul] using pos
  apply Classical.byContradiction
  intro h
  have lt : (k : Rat) < 1 := by
    rw [← Rat.mul_lt_mul_right (bit_pos d), Rat.one_mul]
    exact Rat.not_le.mp h
  have : k < (1 : Int) := Rat.intCast_lt_intCast.mp (by simpa using lt)
  omega

theorem stem_mesh {k d : Nat} {u : List Nat}
    (h : Valid k (u ++ [d+1])) : OnMesh (value u) d := by
  induction u generalizing k with
  | nil => rw [value]; exact OnMesh.integer 0 d
  | cons e es ih =>
    rw [List.cons_append,Valid] at h
    have := (valid_last h.2).1
    exact ((OnMesh.bit_self e).finer (by omega : e ≤ d)).add (ih h.2)

theorem last_index {n d e : Nat} {u : List Nat}
    (h : Valid 1 (u ++ [d]))
    (hm : OnMesh ((n : Rat) + 1 - value (u ++ [d])) e) : d ≤ e := by
  cases d with
  | zero => omega
  | succ d =>
    by_cases he : d+1 ≤ e
    · exact he
    have hi : OnMesh ((n : Rat) + 1) d := by
      simpa [Rat.intCast_natCast] using OnMesh.integer ((n:Int)+1) d
    have hd := (hi.sub (stem_mesh h)).sub (hm.finer (show e ≤ d by omega))
    rw [show (n : Rat) + 1 - value u - ((n : Rat) + 1 - value (u ++ [d+1])) =
        bit (d+1) by rw [value_append,value,value]; grind only] at hd
    have := hd.minimal (bit_pos _)
    have := bit_twice d
    have := bit_pos (d+1)
    grind only

/-- At an arbitrary model point, the test is exact up to every mesh
on which the point is aligned, including the mesh itself. At integers
the largest allowed mesh is 1. -/
theorem model_test {a : Rat} {e : Nat} {v : List Nat}
    (ha : Model a) (hm : OnMesh a e) (hv : Valid 0 v) (le : value v ≤ bit e) :
    Model (a + 1 - value v) ↔ Accept Model a v := by
  have ints (n : Nat) : Model ((n : Rat) + 1 - value v) ↔ Accept Model n v := by
    rcases tail_alternatives (Rat.le_trans le (bit_mono (Nat.zero_le e))) hv with rfl | hf
    · rw [show (n : Rat) + 1 - value [0] = (n : Rat) by rw [value,value,bit]; grind only]
      exact ⟨fun _ => Or.inl rfl,fun _ => integer_model n⟩
    · exact integer_test n hf
  obtain ⟨n,hs⟩ := ha
  induction n with
  | zero =>
    rw [Stage] at hs
    rw [hs]
    exact ints 0
  | succ n ih =>
    rw [Stage] at hs
    rcases hs with h | ⟨w,hw,hr,eq⟩
    · exact ih h
    rcases last_cases w with rfl | ⟨u,d,rfl⟩
    · rw [value,show (n : Rat) + 1 - 0 = ((n+1 : Nat) : Rat) by grind] at eq
      rw [eq]
      exact ints (n+1)
    · rw [eq] at hm
      exact last_bit_test hw (stage_test.mp hr) eq hv
        (Rat.le_trans le (bit_mono (last_index hw hm)))

/-- For a nonempty accepted deficit, its last exponent is also the
least mesh exponent of the point. -/
theorem mesh_iff {n d e : Nat} {u : List Nat} (h : Valid 1 (u ++ [d])) :
    OnMesh ((n : Rat) + 1 - value (u ++ [d])) e ↔ d ≤ e := by
  refine ⟨last_index h, ?_⟩
  intro le
  cases d with
  | zero => have := (valid_last h).1; omega
  | succ d =>
    have hi : OnMesh ((n : Rat) + 1) d := by
      simpa [Rat.intCast_natCast] using OnMesh.integer ((n:Int)+1) d
    rw [value_append,value,value,Rat.add_zero]
    exact (hi.finer (by omega)).sub
      (((stem_mesh h).finer (by omega)).add ((OnMesh.bit_self _).finer le))

/-- Greedy binary expansion. The exponent increases on every step.
Beyond the chosen grid any nonnegative remainder must vanish. -/
private theorem expansion_aux {D : Rat} {d k : Nat} (h : OnMesh D d)
    (lo : 0 ≤ D) (hi : D < bit k + bit k) :
    ∃ v, Valid k v ∧ value v = D := by
  by_cases stop : d < k
  · have := bit_mono (show d+1 ≤ k by omega)
    have := bit_twice d
    have hn : ¬ 0 < D := by
      intro pos
      have := h.minimal pos
      grind only
    exact ⟨[],True.intro,by rw [value]; grind only⟩
  by_cases small : D < bit k
  · obtain ⟨v,hv,eq⟩ := expansion_aux (k := k+1) h lo (by rw [bit_twice]; exact small)
    refine ⟨v,?_,eq⟩
    cases v with
    | nil => exact True.intro
    | cons c cs => exact ⟨Nat.le_trans (Nat.le_succ _) hv.1,hv.2⟩
  · have hr := h.sub ((OnMesh.bit_self k).finer (by omega))
    obtain ⟨v,hv,eq⟩ := expansion_aux (k := k+1) hr (by grind only)
      (by rw [bit_twice]; grind only)
    exact ⟨k::v,⟨Nat.le_refl _,hv⟩,by rw [value,eq]; grind only⟩
termination_by d + 1 - k
decreasing_by all_goals omega

def Dyadic (x : Rat) : Prop := ∃ d, OnMesh x d

theorem expansion {D : Rat} (hd : Dyadic D) (lo : 0 ≤ D) (hi : D ≤ 1) :
    ∃ v, Valid 0 v ∧ value v = D := by
  obtain ⟨d,h⟩ := hd
  exact expansion_aux h lo (by rw [bit]; grind only)

/-- Numerical version of the word test. The unique word representing
D is used, as ensured by expansion and unique_word. -/
def AcceptValue (a D : Rat) : Prop :=
  ∃ v, Valid 0 v ∧ value v = D ∧ Accept Model a v

/-- Section 2 test for any admissible point and deficit, including D=0
and equality at the last bit. For an integer a one may use e=0. For a
nonintegral point, mesh_iff identifies the least possible e. -/
theorem arbitrary_test {a D : Rat} (ha : Model a) (hd : Dyadic D)
    (lo : 0 ≤ D) (bound : ∃ e, OnMesh a e ∧ D ≤ bit e) :
    Model (a + 1 - D) ↔ AcceptValue a D := by
  obtain ⟨e,hm,le⟩ := bound
  constructor
  · intro h
    obtain ⟨v,hv,eq⟩ := expansion hd lo (Rat.le_trans le (bit_mono (Nat.zero_le e)))
    subst D
    exact ⟨v,hv,rfl,(model_test ha hm hv le).mp h⟩
  · rintro ⟨v,hv,rfl,hr⟩
    exact (model_test ha hm hv le).mpr hr

end Pilot.Digit
