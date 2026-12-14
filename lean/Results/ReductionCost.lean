import Results.Packed

/-! Worst-case input reduction. Consecutive Fibonacci numbers force
linearly many divisions, each executed at the common input width. -/
namespace ENX.Scan.Flat.Packed
open Pilot.Digit ENX.Binary

def fib : Nat → Nat
  | 0 => 1
  | 1 => 2
  | n+2 => fib (n+1) + fib n

theorem fib_step (n : Nat) : fib (n+2) = fib (n+1)+fib n := by rw [fib]

theorem fib_bounds (n : Nat) :
    0 < fib n ∧ fib n < fib (n+1) ∧ fib n < 2^(n+1) ∧ fib (n+1) ≤ 2*fib n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [fib_step n,Nat.pow_succ 2 (n+1)]
    omega

theorem fib_scale (n : Nat) : 2^n ≤ fib (2*n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_succ 2 n,fib_step (2*n)]
    have := fib_bounds (2*n)
    omega

theorem remainder (n : Nat) : fib (n+2) % fib (n+1) = fib n := by
  have := fib_bounds n
  rw [fib_step n,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

theorem reduced (n : Nat) : (fib n).gcd (fib (n+1)) = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.gcd_rec,remainder]; exact ih

theorem long_divisions {w n f : Nat} (h : fib (n+1) < 2^w) (l : n ≤ f) :
    n*(w*(w+1)) ≤ (euclid w f (fib n) (fib (n+1))).2 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨p,u,_⟩ := fib_bounds (n+1)
      have b := Nat.lt_trans u h
      obtain ⟨_,r,c⟩ := ENX.Binary.divide_ok h b p
      rw [euclid,ite_eq_right (Nat.ne_of_gt p),Nat.succ_mul]
      dsimp only
      rw [r,c,remainder]
      exact Nat.add_le_add_right (ih b (by omega)) _

theorem input_size (n : Nat) :
    let w := lengthIn (fib (2*n+1)) (fib (2*n))
    n+1 ≤ w ∧ w ≤ 4*n+3 := by
  simp only [lengthIn,Int.natAbs_natCast]
  have a := fib_bounds (2*n)
  have b := fib_bounds (2*n+1)
  have e := (Nat.log2_lt (Nat.ne_of_gt a.1)).mpr a.2.2.1
  have d := (Nat.log2_lt (Nat.ne_of_gt b.1)).mpr b.2.2.1
  have z : ¬ (fib (2*n)).log2 < n := fun h =>
    Nat.not_lt.mpr (fib_scale n) ((Nat.log2_lt (Nat.ne_of_gt a.1)).mp h)
  omega

theorem reduction_floor (n : Nat) :
    let x := fib (2*n+1)
    let y := fib (2*n)
    let w := lengthIn x y
    2*n^3 ≤ (reduce w x y).cells := by
  intro x y w
  have b : n ≤ w := Nat.le_trans (Nat.le_succ n) (input_size n).1
  have f : x < 2^w := by simpa using (lengths x y).1
  have v := long_divisions (w:=w) (n:=2*n) (f:=2*w) f (by omega)
  have t : 2*n^3 ≤ 2*n*(w*(w+1)) := by
    rw [show 2*n^3 = 2*n*(n*n) by grind]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul b (by omega))
  exact Nat.le_trans (Nat.le_trans t v)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem witness (m : Mode) (n : Nat) :
    let x := fib (2*n+1)
    let y := fib (2*n)
    let p : 0 < y := (fib_bounds (2*n)).1
    y.gcd x = 1 ∧ lengthIn x y ≤ 4*n+3 ∧
      32*n^3 ≤ (runPacked m x y p).price := by
  intro x y p
  refine ⟨reduced _,(input_size n).2,?_⟩
  have v : 2*n^3 ≤ (parse x y p).2 := by
    simp only [parse,Int.natAbs_natCast]
    exact reduction_floor n
  let w := lengthIn x y
  have c : 2*n^3 ≤ (Jump.cached m x y p).ticket.cells :=
    Nat.le_trans v (Nat.le_add_right _ _)
  have u := Nat.mul_le_mul_left 16 c
  rw [show 16*(2*n^3)=32*n^3 by grind] at u
  unfold runPacked amount bill
  exact Nat.le_trans u (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem ratio (j : Nat) :
    let t := mkRat (fib (j+2)) (fib (j+3))
    1/2 < t ∧ t < 3/4 := by
  intro t
  have g := fib_bounds j
  have h := fib_bounds (j+1)
  have p := Rat.natCast_pos.mpr (fib_bounds (j+3)).1
  simp only [t,Rat.mkRat_eq_div,Rat.intCast_natCast]
  rw [Rat.lt_div_iff p,Rat.div_lt_iff p]
  have a := Rat.natCast_lt_natCast.mpr g.2.1
  have b := Rat.natCast_pos.mpr g.1
  rw [fib_step (j+1),fib_step j,Rat.natCast_add,Rat.natCast_add]
  grind

theorem answers {t : Rat} (l : 1/2 < t) (u : t < 3/4) :
    ¬ ENX.F t ∧ ceiling t = 3/4 ∧ next t = 3/4 := by
  have m : ENX.F (3/4) := (model_tree _).mp ((first_unit (by decide +kernel)).mpr ⟨2,by decide +kernel⟩)
  have b : ∀ x : Rat, ENX.F x → t ≤ x → 3/4 ≤ x := by
    intro x h z
    by_cases v : x < 1
    · obtain ⟨d,e⟩ := (first_unit v).mp ((model_tree _).mpr h)
      have p : 2 ≤ d := by
        by_cases a : d ≤ 1
        · have f := bit_mono a
          have q : bit 1 = 1/2 := by decide +kernel
          rw [q] at f
          grind
        omega
      have f := bit_mono p
      have q : bit 2 = 1/4 := by decide +kernel
      rw [q] at f
      grind
    grind
  obtain ⟨_,⟨p,q,r⟩,a,c,d⟩ := flat_algorithms t
  exact ⟨fun h => Rat.not_le.mpr u (b _ h Rat.le_refl),
    Rat.le_antisymm (r _ m (Rat.le_of_lt u)) (b _ p q),
    Rat.le_antisymm (d _ m u) (b _ a (Rat.le_of_lt c))⟩

theorem small_output (n : Nat) :
    let x := fib (2*n+2)
    let y := fib (2*n+3)
    let p := (fib_bounds (2*n+3)).1
    let t := mkRat x y
    x.gcd y = 1 ∧ 1/2 < t ∧ t < 3/4 ∧ ¬ ENX.F t ∧
      ceiling t = 3/4 ∧ next t = 3/4 ∧ lengthIn x y ≤ 4*n+7 ∧
      ∀ m, 32*n^3 ≤ (runPacked m x y p).price := by
  intro x y p t
  obtain ⟨a,b⟩ := ratio (2*n)
  obtain ⟨u,v,z⟩ := answers a b
  let w := lengthIn x y
  have e : n+2 ≤ w ∧ w ≤ 4*n+7 := by
    have h := input_size (n+1)
    rw [Nat.mul_succ 2 n] at h
    change n+1+1 ≤ lengthIn (fib (2*n+3)) (fib (2*n+2)) ∧ lengthIn (fib (2*n+3)) (fib (2*n+2)) ≤ 4*(n+1)+3 at h
    simp only [w,x,y,lengthIn,Int.natAbs_natCast] at *
    omega
  refine ⟨reduced _,a,b,u,v,z,e.2,?_⟩
  intro m
  obtain ⟨l,r⟩ := lengths x y
  simp only [Int.natAbs_natCast] at l
  have lt : x < y := (fib_bounds (2*n+2)).2.1
  have ct : 2*n*(w*(w+1)) ≤ (euclid w (2*w) y x).2 := by
    have g : 2*w = (2*w-1)+1 := by omega
    rw [g,euclid,ite_eq_right (Nat.ne_of_gt p)]
    dsimp only
    rw [(ENX.Binary.divide_ok l r p).2.1,Nat.mod_eq_of_lt lt]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right (2*n) 2))
      (Nat.le_trans (long_divisions (n:=2*n+2) (w:=w) (f:=2*w-1) r (by omega))
        (Nat.le_add_right _ _))
  have h : 2*n^3 ≤ 2*n*(w*(w+1)) := by
    rw [show 2*n^3 = 2*n*(n*n) by grind]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have g : 2*n^3 ≤ (parse x y p).2 := by
    simp only [parse,Int.natAbs_natCast,reduce]
    exact Nat.le_trans (Nat.le_trans h ct)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have c : 2*n^3 ≤ (Jump.cached m x y p).ticket.cells :=
    Nat.le_trans g (Nat.le_add_right _ _)
  have f := Nat.mul_le_mul_left 16 c
  rw [show 16*(2*n^3)=32*n^3 by grind] at f
  unfold runPacked amount bill
  exact Nat.le_trans f (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

/-- Count input alone in membership mode, and charge for the full
reduced output pair for either successor. -/
def budget (m : Mode) (x : Int) (y : Nat) :=
  let t := mkRat x y
  let w := lengthIn x y
  match m with
  | .membership => w
  | .strict => w+lengthIn (next t).num (next t).den
  | .weak => w+lengthIn (ceiling t).num (ceiling t).den

theorem sharp (m : Mode) (N : Nat) (p : 12 ≤ N) :
    (∀ x y (hy : 0 < y), budget m x y ≤ N →
       (runPacked m x y hy).price ≤ 32768*(N+1)^3) ∧
    (∃ (x y : Nat) (hy : 0 < y), x.gcd y = 1 ∧ budget m x y ≤ N ∧
      ¬ ENX.F (mkRat x y) ∧ ceiling (mkRat x y) = 3/4 ∧ next (mkRat x y) = 3/4 ∧
      32*((N-12)/4)^3 ≤ (runPacked m x y hy).price) := by
  constructor
  · intro x y hy b
    refine Nat.le_trans (price m x hy).2.2 (bound_mono ?_)
    cases m <;> simp only [budget,size,lengthIn] at * <;> try split <;> omega
    all_goals omega
  · let n := (N-12)/4
    obtain ⟨g,_,_,bad,c,d,l,r⟩ := small_output n
    refine ⟨_,_,_,g,?_,bad,c,d,r m⟩
    have u : 4*n+12 ≤ N := by unfold n; omega
    have q : lengthIn ((3/4:Rat).num) ((3/4:Rat).den) = 5 := by decide +kernel
    cases m <;> simp only [budget,c,d,q] <;> omega

/-- Link the width proof to every actual ticket path, including
the strict path whose length becomes known only after the scan. -/
theorem live_width (m : Mode) (x : Int) {y i k : Nat} (hy : 0 < y) {s : Bool}
    (e : (runPacked m x y hy).ticket.path = some (s,k)) (l : i ≤ k) :
    let t := mkRat x y
    let w := lengthIn x y
    let f := Jump.walk s w t.num.toNat t.den i
    let v := 2^idxWidth k
    let W := width w k
    f.ptr+1 < v ∧ f.db.rows.length+1 < v ∧ f.db.memo.length+1 < v ∧
      2*f.rem < 2^W ∧ 2*f.num < 2^W ∧
      ∀ j, j ≤ f.db.rows.length →
        let d := read f.db.rows j
        d.top+1 < v ∧ d.last+1 < v ∧ d.shift+1 < v ∧ d.parent+1 < v ∧
        (∀ b, d.state = some b → b+1 < v) ∧ jobOK k (Jump.lookup f.db.memo j) := by
  rw [← (parse_ok x hy).1]
  simp only [runPacked,Jump.cached,Jump.choice_eq,Jump.report] at e
  exact storage (parse_ok x hy).2.1 (Fast.spec m (parse_ok x hy).2.1).2.1 e l
end ENX.Scan.Flat.Packed
