import Std

/-!
# The digit model of Section 2

A word stores the exponents of the *original* bits. The test increases its
shift after each isolated reading instead of rewriting the rest of the word.
Each unit is open at the left, so a deficit of one is handled by the older
unit. All the definitions are predicates on rationals. No oracle for ordinary
fusible numbers is used.
-/

namespace Pilot.Digit

def bit : Nat → Rat
  | 0 => 1
  | n + 1 => bit n / 2

def value : List Nat → Rat
  | [] => 0
  | d :: ds => bit d + value ds

/-- Strictly increasing exponents starting at or above k. -/
def Valid : Nat → List Nat → Prop
  | _, [] => True
  | k, d :: ds => k ≤ d ∧ Valid (d+1) ds

theorem bit_twice (d : Nat) : bit (d+1) + bit (d+1) = bit d := by
  rw [bit]
  grind

theorem bit_pos (d : Nat) : 0 < bit d := by
  induction d with
  | zero => rw [bit]; decide
  | succ d ih => have := bit_twice d; grind

theorem bit_mono {d e : Nat} (h : d ≤ e) : bit e ≤ bit d := by
  induction e with
  | zero => have : d = 0 := by omega
            subst d
            grind
  | succ e ih =>
    by_cases he : d = e+1
    · subst d; grind
    have := ih (by omega)
    have := bit_twice e
    have := bit_pos e
    grind

theorem value_nonneg (w : List Nat) : 0 ≤ value w := by
  induction w with
  | nil => rw [value]; decide
  | cons d ds ih => rw [value]; have := bit_pos d; grind

theorem value_lt {k : Nat} {w : List Nat} (hw : Valid (k+1) w) :
    value w < bit k := by
  induction w generalizing k with
  | nil => rw [value]; exact bit_pos k
  | cons d ds ih =>
    rw [Valid] at hw
    have := ih hw.2
    have := bit_mono hw.1
    have := bit_twice k
    rw [value]
    grind

/-- All continuations of a prefix starting with bit d lie in the same
half-open deficit interval. -/
theorem first_interval {d : Nat} {ds : List Nat} (h : Valid (d+1) ds) :
    bit d ≤ value (d::ds) ∧ value (d::ds) < bit d + bit d := by
  rw [value]
  have := value_nonneg ds
  have := value_lt h
  grind

theorem head_forced {d e : Nat} {ds es : List Nat}
    (hd : Valid (d+1) ds) (he : Valid (e+1) es)
    (h : value (d::ds) ≤ value (e::es)) : e ≤ d := by
  by_cases h' : e ≤ d
  · exact h'
  have := bit_mono (d := d+1) (e := e) (by omega)
  have := bit_twice d
  have := first_interval hd
  have := first_interval he
  grind

theorem unique_word {k : Nat} {w v : List Nat} (hw : Valid k w)
    (hv : Valid k v) (h : value w = value v) : w = v := by
  induction w generalizing k v with
  | nil =>
    cases v with
    | nil => rfl
    | cons e es =>
      rw [value, value] at h
      have := bit_pos e
      have := value_nonneg es
      grind
  | cons d ds ih =>
    cases v with
    | nil =>
      rw [value, value] at h
      have := bit_pos d
      have := value_nonneg ds
      grind
    | cons e es =>
      rw [Valid] at hw hv
      have h₁ := head_forced hw.2 hv.2 (by rw [h]; grind)
      have h₂ := head_forced hv.2 hw.2 (by rw [h]; grind)
      have : e = d := by omega
      subst e
      simp only [value] at h
      exact congrArg (List.cons d) (ih hw.2 hv.2 (by grind))

/-- Cofinality below a. Used at a state already known to belong to P. -/
def Limit (P : Rat → Prop) (a : Rat) : Prop :=
  ∀ t, t < a → ∃ b, P b ∧ t < b ∧ b < a

def Pred (P : Rat → Prop) (a b : Rat) : Prop :=
  P b ∧ b < a ∧ ∀ c, P c → c < a → c ≤ b

theorem pred_unique {P : Rat → Prop} {a b c : Rat}
    (h : Pred P a b) (g : Pred P a c) : b = c :=
  Rat.le_antisymm (g.2.2 b h.1 h.2.1) (h.2.2 c g.1 g.2.1)

theorem pred_not_limit {P : Rat → Prop} {a b : Rat} (h : Pred P a b) :
    ¬ Limit P a := by
  intro hl
  obtain ⟨c, hc, hbc, hca⟩ := hl b h.2.1
  have := h.2.2 c hc hca
  grind

/-- A final bit needs no destination. To continue past a bit, the
current state must be positive and its new state must belong to P. -/
def Run (P : Rat → Prop) : Rat → Nat → List Nat → Prop
  | _, _, [] => True
  | a, p, d :: ds =>
    ds = [] ∨ 0 < a ∧
      ((Limit P a ∧ P (a - bit (d-p)) ∧ Run P (a - bit (d-p)) p ds) ∨
       ∃ b, Pred P a b ∧ Run P b (p+1) ds)

def Accept (P : Rat → Prop) (a : Rat) (w : List Nat) : Prop :=
  Run P a 0 w

theorem zero_test {P : Rat → Prop} {w : List Nat} :
    Accept P 0 w ↔ w.length ≤ 1 := by
  cases w with
  | nil => simp [Accept, Run]
  | cons d ds =>
    have h : ¬ (0 : Rat) < 0 := by decide
    simp [Accept, Run, h]

theorem run_prefix {P : Rat → Prop} {a : Rat} {p : Nat} {u v : List Nat}
    (h : Run P a p (u ++ v)) : Run P a p u := by
  induction u generalizing a p with
  | nil => exact True.intro
  | cons d ds ih =>
    rw [List.cons_append, Run] at h
    rw [Run]
    rcases h with h | ⟨ha, h⟩
    · exact Or.inl (List.append_eq_nil_iff.mp h).1
    right
    refine ⟨ha, ?_⟩
    rcases h with ⟨hl, hm, hr⟩ | ⟨b, hb, hr⟩
    · exact Or.inl ⟨hl, hm, ih hr⟩
    · exact Or.inr ⟨b, hb, ih hr⟩

/-- The test is insensitive to the part of the context above its start. -/
theorem run_transport {P Q : Rat → Prop} {a : Rat} {p : Nat} {w : List Nat}
    (same : ∀ t, t < a → (P t ↔ Q t)) (h : Run P a p w) : Run Q a p w := by
  induction w generalizing a p with
  | nil => exact True.intro
  | cons d ds ih =>
    rw [Run] at h ⊢
    rcases h with h | ⟨ha, h⟩
    · exact Or.inl h
    refine Or.inr ⟨ha, ?_⟩
    rcases h with ⟨hl, hm, hr⟩ | ⟨b, hb, hr⟩
    · have ht := bit_pos (d-p)
      left
      refine ⟨?_, (same _ (by grind)).mp hm, ih (fun t h => same t (by grind)) hr⟩
      intro t h
      obtain ⟨b, hP, htb, hba⟩ := hl t h
      exact ⟨b, (same b hba).mp hP, htb, hba⟩
    · have hba := hb.2.1
      right
      exact ⟨b, ⟨(same b hba).mp hb.1, hba,
        fun c hc hca => hb.2.2 c ((same c hca).mpr hc) hca⟩,
        ih (fun t h => same t (by grind)) hr⟩

/-- The new part of one unit, listed by words rather than points. -/
def UnitAt (P : Rat → Prop) (n : Nat) (x : Rat) : Prop :=
  ∃ w, Valid 1 w ∧ Accept P n w ∧ x = (n : Rat) + 1 - value w

theorem unit_bounds {P : Rat → Prop} {n : Nat} {x : Rat} (h : UnitAt P n x) :
    (n : Rat) < x ∧ x ≤ (n : Rat) + 1 := by
  obtain ⟨w, hw, _, hx⟩ := h
  have h₁ := value_lt (k := 0) hw
  rw [bit] at h₁
  have := value_nonneg w
  grind

def Stage : Nat → Rat → Prop
  | 0, x => x = 0
  | n+1, x => Stage n x ∨ UnitAt (Stage n) n x

def Model (x : Rat) : Prop := ∃ n, Stage n x

theorem stage_bounds {n : Nat} {x : Rat} (h : Stage n x) :
    0 ≤ x ∧ x ≤ (n : Rat) := by
  induction n with
  | zero => rw [Stage] at h; grind
  | succ n ih =>
    rw [Stage] at h
    rcases h with h | h
    · have := ih h; grind
    · have := unit_bounds h
      have := Rat.natCast_le_natCast.mpr (Nat.zero_le n)
      grind

theorem stage_mono {n m : Nat} {x : Rat} (h : n ≤ m) (hx : Stage n x) :
    Stage m x := by
  induction m with
  | zero => have : n = 0 := by omega
            subst n
            exact hx
  | succ m ih =>
    by_cases he : n = m+1
    · rw [← he]; exact hx
    rw [Stage]
    exact Or.inl (ih (by omega))

theorem stage_closed {m n : Nat} {x : Rat} (hx : Stage m x)
    (le : x ≤ (n : Rat)) : Stage n x := by
  induction m with
  | zero => exact stage_mono (Nat.zero_le n) hx
  | succ m ih =>
    by_cases h : m+1 ≤ n
    · exact stage_mono h hx
    rw [Stage] at hx
    rcases hx with h' | h'
    · exact ih h'
    have := unit_bounds h'
    have := Rat.natCast_le_natCast.mpr (show n ≤ m by omega)
    grind

/-- No later stage adds any points through the completed endpoint. -/
theorem stage_iff {n : Nat} {x : Rat} :
    Stage n x ↔ Model x ∧ x ≤ (n : Rat) := by
  constructor
  · intro h; exact ⟨⟨n,h⟩, (stage_bounds h).2⟩
  · rintro ⟨⟨m,h⟩, hle⟩; exact stage_closed h hle

theorem stage_test {n : Nat} {w : List Nat} :
    Accept (Stage n) n w ↔ Accept Model n w := by
  have same : ∀ t : Rat, t < n → (Stage n t ↔ Model t) := by
    intro t ht
    rw [stage_iff]
    exact ⟨And.left, fun h => ⟨h, Rat.le_of_lt ht⟩⟩
  exact ⟨run_transport same, run_transport (fun t ht => (same t ht).symm)⟩

theorem unit_iff {n : Nat} {x : Rat} :
    UnitAt Model n x ↔ Model x ∧ (n : Rat) < x ∧ x ≤ (n : Rat) + 1 := by
  constructor
  · intro h
    refine ⟨⟨n+1, ?_⟩, unit_bounds h⟩
    rw [Stage]
    obtain ⟨w,hw,ha,hx⟩ := h
    exact Or.inr ⟨w,hw,stage_test.mpr ha,hx⟩
  · rintro ⟨hm, hlt, hle⟩
    have h : Stage (n+1) x := stage_iff.mpr ⟨hm, by grind⟩
    rw [Stage] at h
    rcases h with h | ⟨w,hw,ha,hx⟩
    · have := stage_bounds h; grind
    exact ⟨w,hw,stage_test.mp ha,hx⟩

/-- Exact pointwise test in each unit using the ultimate model as context.
Uniqueness of the word rules out spurious membership via another deficit. -/
theorem integer_test (n : Nat) {w : List Nat} (hw : Valid 1 w) :
    Model ((n : Rat) + 1 - value w) ↔ Accept Model n w := by
  constructor
  · intro hm
    have h₁ := value_lt (k := 0) hw
    rw [bit] at h₁
    have := value_nonneg w
    obtain ⟨v, hv, ha, he⟩ := (unit_iff (n := n)).mpr ⟨hm, by grind⟩
    have : w = v := unique_word hw hv (by grind)
    subst v
    exact ha
  · intro ha
    exact (unit_iff.mp (show UnitAt Model n _ from ⟨w,hw,ha,rfl⟩)).1

theorem bit_formula (n : Nat) : bit n = 1 / (2:Rat)^n := by
  have h : bit n * (2:Rat)^n = 1 := by
    induction n with
    | zero => rw [bit]; grind
    | succ n ih =>
      rw [Rat.pow_succ, bit]
      grind
  rw [Rat.div_def, Rat.one_mul]
  exact (Rat.inv_eq_of_mul_eq_one ((Rat.mul_comm _ _).trans h)).symm

/-- The geometric grid supplies arbitrarily small positive steps. -/
theorem fine_bit {ε : Rat} (h : 0 < ε) (k : Nat) :
    ∃ d, k ≤ d ∧ bit d < ε := by
  let d := (1/ε).floor.toNat + k
  refine ⟨d, by unfold d; omega, ?_⟩
  rw [bit_formula, Rat.div_lt_iff (Rat.pow_pos (by decide)), Rat.mul_comm,
    ← Rat.div_lt_iff h]
  have hn : (1/ε).floor < ((2^d : Nat) : Int) := by
    have : d < 2^d := Nat.lt_two_pow_self
    have : (1/ε).floor ≤ (d : Int) := by unfold d; omega
    omega
  simpa using Rat.floor_lt_iff.mp hn

theorem zero_model : Model 0 := ⟨0,rfl⟩

theorem integer_model (n : Nat) : Model n := by
  cases n with
  | zero => exact zero_model
  | succ n =>
    have hm := (integer_test n (w := []) True.intro).mpr True.intro
    rw [value, show (n:Rat)+1-0 = ((n+1 : Nat) : Rat) by grind] at hm
    exact hm

theorem one_bit_model (n d : Nat) :
    Model ((n : Rat) + 1 - bit d) := by
  cases d with
  | zero =>
    rw [bit]
    have h : (n : Rat) + 1 - 1 = n := by grind
    rw [h]
    exact integer_model n
  | succ d =>
    have hv : Valid 1 [d+1] := ⟨by omega, True.intro⟩
    have hm := (integer_test n hv).mpr (Or.inl rfl)
    simpa [value, Rat.add_zero] using hm

theorem integer_limit (n : Nat) : Limit Model ((n : Rat)+1) := by
  intro t ht
  obtain ⟨d, _, h⟩ := fine_bit (ε := (n : Rat) + 1 - t) (by grind) 1
  have := bit_pos d
  exact ⟨_, one_bit_model n d, by grind, by grind⟩

theorem first_unit {x : Rat} (hx : x < 1) :
    Model x ↔ ∃ d, x = 1 - bit d := by
  constructor
  · intro hm
    by_cases hz : x = 0
    · exact ⟨0, by rw [hz,bit]; grind⟩
    have hnn := (stage_bounds hm.choose_spec).1
    obtain ⟨w, _, hw, he⟩ := (unit_iff (n := 0)).mpr ⟨hm, by grind⟩
    have len := zero_test.mp hw
    cases w with
    | nil => rw [value] at he; grind
    | cons d ds =>
      have : ds = [] := by simpa using len
      subst ds
      exact ⟨d, by simp only [value] at he; grind⟩
  · rintro ⟨d,rfl⟩
    simpa [Rat.zero_add] using one_bit_model 0 d

/-- The predecessor of each nonzero point in the first unit. -/
theorem first_pred (j : Nat) : Pred Model (1 - bit (j+1)) (1 - bit j) := by
  have h := bit_twice j
  have hp := bit_pos (j+1)
  refine ⟨by simpa [Rat.zero_add] using one_bit_model 0 j, by grind, ?_⟩
  intro c hc hlt
  obtain ⟨d,hd⟩ := (first_unit (x := c) (by grind)).mp hc
  by_cases h' : d ≤ j
  · have := bit_mono h'; grind
  · have := bit_mono (show j+1 ≤ d by omega); grind

theorem run_pred {a b : Rat} (hp : Pred Model a b) (ha : 0 < a)
    (p d : Nat) (ds : List Nat) :
    Run Model a p (d::ds) ↔ Run Model b (p+1) ds := by
  rw [Run]
  constructor
  · rintro (rfl | ⟨_, (⟨hl, _⟩ | ⟨c, hc, hr⟩)⟩)
    · exact True.intro
    · exact False.elim (pred_not_limit hp hl)
    · rw [pred_unique hp hc]; exact hr
  · exact fun h => Or.inr ⟨ha, Or.inr ⟨b,hp,h⟩⟩

theorem run_limit {a : Rat} (hl : Limit Model a) (ha : 0 < a)
    (p d : Nat) (ds : List Nat) (hb : Model (a - bit (d-p))) :
    Run Model a p (d::ds) ↔ Run Model (a - bit (d-p)) p ds := by
  rw [Run]
  constructor
  · rintro (rfl | ⟨_, (⟨_,_,hr⟩ | ⟨b, hpred, _⟩)⟩)
    · exact True.intro
    · exact hr
    · exact False.elim (pred_not_limit hpred hl)
  · exact fun h => Or.inr ⟨ha, Or.inl ⟨hl,hb,h⟩⟩

/-- At the d-th point of the first unit, d predecessor steps lead to
zero, where precisely one more bit is allowed. -/
theorem first_run (d p : Nat) (w : List Nat) :
    Run Model (1 - bit d) p w ↔ w.length ≤ d+1 := by
  induction d generalizing p w with
  | zero =>
    rw [bit, show (1:Rat)-1 = 0 by grind]
    cases w with
    | nil => simp [Run]
    | cons e es =>
      have h : ¬ (0:Rat) < 0 := by decide
      simp [Run,h]
  | succ d ih =>
    cases w with
    | nil => simp [Run]
    | cons e es =>
      have hp := first_pred d
      have hb := hp.2.1
      have hn := (stage_bounds hp.1.choose_spec).1
      rw [run_pred hp (by grind), ih, List.length_cons]
      omega

/-- Closed membership criterion on the entire second unit for nonempty
deficits. The leading exponent fixes the maximum allowed length of the tail. -/
theorem second_unit {d : Nat} {ds : List Nat} (hv : Valid 1 (d::ds)) :
    Model (2 - value (d::ds)) ↔ ds.length ≤ d+1 := by
  have h := integer_test 1 hv
  have h₂ : ((1:Nat) : Rat) + 1 = 2 := by grind
  rw [h₂] at h
  rw [h, Accept]
  have hl : Limit Model 1 := by simpa [Rat.zero_add] using integer_limit 0
  have hb : Model (1 - bit (d-0)) := by simpa [Rat.zero_add] using one_bit_model 0 d
  change Run Model 1 0 (d::ds) ↔ _
  rw [run_limit hl (by decide) 0 d ds hb]
  exact first_run d 0 ds

theorem nine_eighths : Model (9 / 8) := by
  have h := second_unit (d := 1) (ds := [2,3]) (by simp [Valid])
  have he : (9:Rat) / 8 = 2 - value [1,2,3] := by simp only [value, bit]; grind
  rw [he]
  exact h.mpr (by decide)

theorem seventeen_sixteenths : ¬ Model (17 / 16) := by
  have h := second_unit (d := 1) (ds := [2,3,4]) (by simp [Valid])
  have he : (17:Rat) / 16 = 2 - value [1,2,3,4] := by simp only [value, bit]; grind
  rw [he,h]
  decide

end Pilot.Digit
