import Pilot.Cutoff
/-! Removing a coarse prefix and compensating for a one-bit addition.
Dom uses the source as the first word. All powers are nonnegative
exponents, so bit d stands for 2^(-d). -/
namespace Pilot.Digit
variable {E F : List Nat} {i j d : Nat} {K x f : Rat}

theorem Valid.zero {k : Nat} (h : Valid k E) : Valid 0 E := by
  cases E with
  | nil => exact True.intro
  | cons a l => exact ⟨Nat.zero_le _,h.2⟩

theorem Dom.self (E : List Nat) : Dom 0 0 E E := by
  induction E with
  | nil => exact True.intro
  | cons a l ih => exact ⟨Nat.le_refl _,ih⟩

theorem Dom.prepend (ve : Valid (i+1) E) (h : Dom 0 0 E F) :
    Dom 0 0 (i::E) F := by
  induction F generalizing E i with
  | nil => exact True.intro
  | cons j js ih =>
    cases E with
    | nil => exact False.elim h
    | cons a l =>
      exact ⟨by have := h.1; have := ve.1; omega, ih ve.2 h.2⟩

theorem coarse_head (ve : Valid (i+1) E) (le : bit d ≤ value (i::E)) :
    i ≤ d := by
  by_cases h : i ≤ d
  · exact h
  have := bit_mono (show d+1 ≤ i by omega)
  have := bit_twice d
  have := first_interval ve
  grind only

/-- Remove the first bit of a sum with a positive prefix on grid d.
The residual prefix may vanish but cannot be negative. -/
theorem strip_head (ve : Valid (i+1) E) (mk : OnMesh K d) (pos : 0 < K)
    (small : value F < bit d) (eq : value (i::E) = K+value F) :
    i ≤ d ∧ OnMesh (K-bit i) d ∧ 0 ≤ K-bit i ∧ value E = K-bit i+value F := by
  have := mk.minimal pos
  have := value_nonneg F
  have id := coarse_head ve (d := d) (by grind only)
  have mi := (OnMesh.bit_self i).finer id
  rw [value] at eq
  have := value_nonneg E
  refine ⟨id,mk.sub mi,?_,by grind only⟩
  by_cases h : 0 < bit i-K
  · have := (mi.sub mk).minimal h
    grind only
  · grind only

theorem drop_coarse (ve : Valid 0 E) (vf : Valid 0 F) (mk : OnMesh K d)
    (pos : 0 ≤ K) (small : value F < bit d) (eq : value E = K+value F) :
    Dom 0 0 E F := by
  induction E generalizing K with
  | nil =>
    rw [value] at eq
    have := value_nonneg F
    have e := unique_word ve vf (by rw [value]; grind only)
    rw [e]; exact Dom.self _
  | cons i E ih =>
    by_cases h : 0 < K
    · obtain ⟨_,m,p,e⟩ := strip_head ve.2 mk h small eq
      exact Dom.prepend ve.2 (ih ve.2.zero m p e)
    · have e := unique_word ve vf (by grind only)
      rw [e]; exact Dom.self _

theorem keep_one_coarse (ve : Valid 0 E) (vf : Valid 0 F) (mk : OnMesh K d)
    (pos : 0 < K) (small : value F < bit d) (eq : value E = K+value F) :
    Dom 0 0 E (d::F) := by
  cases E with
  | nil => rw [value] at eq; have := value_nonneg F; grind only
  | cons i E =>
    obtain ⟨id,m,p,e⟩ := strip_head ve.2 mk pos small eq
    exact ⟨by omega,drop_coarse ve.2.zero vf m p small e⟩

/-- If F is obtained by adding one power to E, a single leading
weight larger than F compensates for every possible carry. Strip
common leading bits until the head of F exceeds the whole remainder
of E. At that point the rest of F is a suffix of E. -/
theorem carry_dom (ve : Valid 0 E) (vf : Valid 0 F)
    (eq : value F = value E + bit j) (small : value F < bit d) :
    Dom 0 0 (d::E) F := by
  induction F generalizing E d with
  | nil => exact True.intro
  | cons i F ih =>
    have := (first_interval vf.2).1
    have di : d < i := by
      by_cases h : i ≤ d
      · have := bit_mono h; grind only
      · omega
    refine ⟨by omega,?_⟩
    have rest := value_lt vf.2
    have := value_nonneg E
    have := bit_pos j
    have ij := coarse_head vf.2 (d := j) (by grind only)
    rw [value] at eq
    by_cases h : value E < bit i
    · have := bit_mono ij
      exact drop_coarse ve vf.2.zero
        (((OnMesh.bit_self i).finer ij).sub (OnMesh.bit_self j))
        (by grind only) (by grind only) (by grind only)
    cases E with
    | nil => rw [value] at h; have := bit_pos i; grind only
    | cons a E =>
      have ai := coarse_head ve.2 (d := i) (by grind only)
      have ia := head_forced ve.2 vf.2 (by rw [show value (i::F) = bit i+value F by rfl]; grind only)
      have : a = i := by omega
      subst a
      rw [value] at eq
      exact ih ve.2.zero vf.2.zero (by grind only) rest

end Pilot.Digit
