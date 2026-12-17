import Results.GapRule

/-!
Direct consequences of IsGapRule, without using the digit model identification.
Only generic rational mesh/bit arithmetic is reused from the upstream development.
-/
namespace ENX.GapRule.Direct

open Pilot.Digit
variable {A : Nat → Rat → Prop}

/-- The union in Definition 3.1. -/
def U (A : Nat → Rat → Prop) (t : Rat) : Prop := ∃ k, A k t

theorem lift (H : IsGapRule A) {k j : Nat} {t : Rat}
    (h : A k t) (le : k ≤ j) : A j t := by
  induction j with
  | zero => have : k = 0 := by omega
            subst k
            exact h
  | succ j ih =>
    by_cases e : k = j+1
    · subst k; exact h
    have hj := ih (by omega)
    exact (H.old j t (H.grid j t hj)).mpr hj

theorem nat_mem (H : IsGapRule A) (k n : Nat) : A k (n:Rat) :=
  lift H ((H.zero _).mpr (grid_nat n 0)) (Nat.zero_le k)

theorem restrict (H : IsGapRule A) {k j : Nat} {t : Rat}
    (g : Grid k t) (h : A j t) : A k t := by
  induction j with
  | zero => exact lift H h (Nat.zero_le _)
  | succ j ih =>
    by_cases le : j+1 ≤ k
    · exact lift H h le
    have gj := g.mono (show k ≤ j by omega)
    exact ih ((H.old j t gj).mp h)

theorem union_grid (H : IsGapRule A) {k : Nat} {t : Rat}
    (g : Grid k t) : U A t ↔ A k t :=
  ⟨fun ⟨_,h⟩ => restrict H g h, fun h => ⟨k,h⟩⟩

theorem union_nonneg (H : IsGapRule A) {t : Rat} (h : U A t) : 0 ≤ t := by
  obtain ⟨k,h⟩ := h
  exact (grid_iff.mp (H.grid k t h)).1

theorem add_one (H : IsGapRule A) {k : Nat} {t : Rat}
    (h : A k t) : A k (t+1) := by
  induction k with
  | zero =>
    obtain ⟨n,e⟩ := (H.zero _).mp h
    have et : t = (n:Rat) := by rw [Rat.pow_zero] at e; grind
    have hh := nat_mem H 0 (n+1)
    rw [Rat.natCast_add] at hh
    simpa [et] using hh
  | succ k ih =>
    by_cases old : Grid k t
    · have ht := ih ((H.old k t old).mp h)
      exact lift H ht (Nat.le_succ k)
    have pos : 0 < t := by
      have hn := (grid_iff.mp (H.grid _ _ h)).1
      by_cases z : t = 0
      · exact False.elim (old (z ▸ by simpa using grid_nat 0 k))
      · grind only
    refine H.m1 k (t+1) (grid_add_one (H.grid _ _ h)) ?_ (by grind only) ?_
    · intro g
      have gg := grid_sub_one g (by grind only)
      rw [show t+1-1 = t by grind only] at gg
      exact old gg
    · rwa [show t+1-1 = t by grind only]

theorem union_add_one (H : IsGapRule A) {t : Rat} (h : U A t) : U A (t+1) :=
  ⟨_, add_one H h.choose_spec⟩

/-- A finite, nonempty bounded subset of the naturals has a maximum. -/
theorem max_nat (Q : Nat → Prop) (n : Nat) (ex : ∃ i, i ≤ n ∧ Q i) :
    ∃ i, i ≤ n ∧ Q i ∧ ∀ j, j ≤ n → Q j → j ≤ i := by
  induction n with
  | zero =>
    obtain ⟨i,hi,hq⟩ := ex
    have : i = 0 := by omega
    subst i
    exact ⟨0,by omega,hq,fun j hj _ => hj⟩
  | succ n ih =>
    by_cases h : Q (n+1)
    · exact ⟨n+1,by omega,h,fun j hj _ => hj⟩
    · obtain ⟨i,hi,hq⟩ := ex
      have hil : i ≤ n := by
        by_cases e : i = n+1
        · exact False.elim (h (e ▸ hq))
        · omega
      obtain ⟨m,hm,hqm,best⟩ := ih ⟨i,hil,hq⟩
      refine ⟨m,by omega,hqm,?_⟩
      intro j hj hqj
      apply best j ?_ hqj
      by_cases e : j = n+1
      · exact False.elim (h (e ▸ hqj))
      · omega

def pt (k n : Nat) : Rat := (n:Rat)*bit k

theorem grid_pt (k n : Nat) : Grid k (pt k n) := by
  refine ⟨n,?_⟩
  rw [cast_bit, Rat.intCast_natCast]
  rfl

theorem grid_points {k : Nat} {x : Rat} (h : Grid k x) :
    ∃ n, x = pt k n := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨n,by rw [cast_bit, Rat.intCast_natCast]; rfl⟩

theorem pt_le (k i j : Nat) : pt k i ≤ pt k j ↔ i ≤ j := by
  unfold pt
  have eq : pt k i < pt k j ↔ i < j := by
    unfold pt
    rw [Rat.mul_lt_mul_right (bit_pos k), Rat.natCast_lt_natCast]
  have rev : (↑j : Rat)*bit k < (↑i : Rat)*bit k ↔ j < i := by
    rw [Rat.mul_lt_mul_right (bit_pos k), Rat.natCast_lt_natCast]
  grind only

theorem pt_zero (k : Nat) : pt k 0 = 0 := by simp [pt, Rat.zero_mul]

/-- Finite-grid neighbour existence, without any global well-ordering. -/
theorem near_exists (H : IsGapRule A) (k : Nat) {x : Rat} (pos : 0 < x) :
    ∃ p a, Nearest (A k) p x a := by
  obtain ⟨n,_,hi⟩ := floor_nat (Rat.le_of_lt pos)
  obtain ⟨j,ej⟩ := grid_points (grid_nat (n+1) k)
  have up : ∃ j, A k (pt k j) ∧ x < pt k j := by
    refine ⟨j,?_,?_⟩
    · rw [← ej]; exact nat_mem H k (n+1)
    · rw [← ej, Rat.natCast_add]; simpa using hi
  obtain ⟨a,⟨ha,xa⟩,abest⟩ := leastNat _ up
  have low : ∃ i, i ≤ a ∧ (A k (pt k i) ∧ pt k i < x) :=
    ⟨0,Nat.zero_le _,by rw [pt_zero]; simpa using nat_mem H k 0,
      by rw [pt_zero]; exact pos⟩
  obtain ⟨p,_,⟨hp,px⟩,pbest⟩ := max_nat _ a low
  refine ⟨pt k p,pt k a,hp,ha,px,xa,?_,?_⟩
  · intro c hc cx
    obtain ⟨i,rfl⟩ := grid_points (H.grid _ _ hc)
    apply (pt_le _ _ _).mpr
    exact pbest i ((pt_le k i a).mp (by grind only)) ⟨hc,cx⟩
  · intro c hc xc
    obtain ⟨i,rfl⟩ := grid_points (H.grid _ _ hc)
    exact (pt_le _ _ _).mpr (abest i ⟨hc,xc⟩)

/-- Subtracting the next mesh width from a nonnegative coarser-mesh point
produces a new mesh point, provided the result is nonnegative. -/
theorem subbit_new {k : Nat} {x : Rat} (hx : OnMesh x k)
    (pos : 0 ≤ x-bit (k+1)) :
    Grid (k+1) (x-bit (k+1)) ∧ ¬ Grid k (x-bit (k+1)) := by
  refine ⟨grid_iff.mpr ⟨pos,(hx.finer (Nat.le_succ k)).sub (OnMesh.bit_self _)⟩,?_⟩
  intro g
  have m := hx.sub (grid_iff.mp g).2
  rw [show x-(x-bit (k+1)) = bit (k+1) by grind only] at m
  exact bit_not_coarser k m

/-- Nothing on Γ_k lies strictly between b-bit(k+1) and b. -/
theorem upper_adjacent {k : Nat} {b c : Rat} (hb : OnMesh b k)
    (hc : OnMesh c k) (lo : b-bit (k+1) < c) : b ≤ c := by
  by_cases h : b ≤ c
  · exact h
  have m := (hb.sub hc).minimal (by grind only)
  have := bit_twice k
  have := bit_pos (k+1)
  grind only

/-- The wall lemma at the exact new grid. -/
theorem wall_level (H : IsGapRule A) {k : Nat} {b : Rat} (hb : A k b) :
    A (k+1) (b+1-bit (k+1)) := by
  have bm := (grid_iff.mp (H.grid _ _ hb)).2
  have bn := (grid_iff.mp (H.grid _ _ hb)).1
  have bitpos := bit_pos (k+1)
  have bitle := bit_mono (show 0 ≤ k by omega)
  have bit2 := bit_twice k
  rw [bit] at bitle
  obtain ⟨g,ng⟩ := subbit_new (bm.add (OnMesh.one k)) (by grind only)
  by_cases bz : b = 0
  · subst b
    refine (H.m0 k _ g ng (by grind only)).mpr ?_
    rw [bit_formula]; grind only
  have bpos : 0 < b := by grind only
  have bge := bm.minimal bpos
  have gt : 1 < b+1-bit (k+1) := by grind only
  by_cases prev : A (k+1) (b+1-bit (k+1)-1)
  · exact H.m1 k _ g ng gt prev
  obtain ⟨p,a,near⟩ := near_exists H k (x := b+1-bit (k+1)-1) (by grind only)
  have ab : a ≤ b := near.2.2.2.2.2 b hb (by grind only)
  have ba : b ≤ a := upper_adjacent bm (grid_iff.mp (H.grid _ _ near.2.1)).2
    (by have := near.2.2.2.1; grind only)
  have e : a = b := Rat.le_antisymm ab ba
  subst a
  have lead : Leading (b+1-(b+1-bit (k+1))) (bit (k+1)) 0 :=
    ⟨⟨k+1,bit_formula _⟩,by grind only,by grind only,by grind only⟩
  apply (H.m2 k _ p b _ 0 g ng gt prev near lead).mpr
  have hp := add_one H near.1
  rwa [show p+1-2*0 = p+1 by grind only]

/-- Lemma 3.3: q=2^-j < λ(b)=2^-i is equivalent to i<j. -/
theorem wall (H : IsGapRule A) {b : Rat} {i j : Nat} (hb : U A b)
    (nu : Nu b i) (fine : i < j) : U A (b+1-bit j) := by
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := by
    cases j with
    | zero => omega
    | succ k => exact ⟨k,rfl⟩
  have hbk := (union_grid H (nu.1.mono (show i ≤ k by omega))).mp hb
  exact ⟨k+1,wall_level H hbk⟩

/-- M2's output is on the old grid, from arithmetic alone. -/
theorem partner_grid (H : IsGapRule A) {k : Nat} {p a t d S : Rat}
    (g : Grid (k+1) t) (near : Nearest (A k) p (t-1) a)
    (lead : Leading (a+1-t) d S) (depth : a+1-t ≤ 1) :
    Grid k (p+1-2*S) := by
  obtain ⟨j,rfl,ld,hd,eq⟩ := leading_bit lead
  have mD := (((grid_iff.mp (H.grid _ _ near.2.1)).2.finer (Nat.le_succ k)).add
    (OnMesh.one _)).sub (grid_iff.mp g).2
  have dp := bit_pos j
  have dmin := mD.minimal (by grind only)
  have jk : j ≤ k+1 := by
    by_cases h : j ≤ k+1
    · exact h
    have := bit_mono (show k+2 ≤ j by omega)
    have := bit_twice (k+1)
    grind only
  have mS := mD.sub ((OnMesh.bit_self j).finer jk)
  rw [show a+1-t-bit j = S by grind only] at mS
  have p0 := (grid_iff.mp (H.grid _ _ near.1)).1
  exact grid_iff.mpr ⟨by grind only,((grid_iff.mp (H.grid _ _ near.1)).2.add
    (OnMesh.one k)).sub mS.twice⟩

/-- The argument used by the gap rule is strictly below t and above p. -/
theorem partner_bounds {p a t d S : Rat} {P : Rat → Prop}
    (near : Nearest P p (t-1) a) (lead : Leading (a+1-t) d S)
    (depth : a+1-t ≤ 1) : p < p+1-2*S ∧ p+1-2*S < t := by
  have pxt := near.2.2.1
  have hd := lead.2.1
  have hd' := lead.2.2.1
  have eq := lead.2.2.2
  grind only

/-- A gap on a finite grid has width at most one. -/
theorem near_width (H : IsGapRule A) {k : Nat} {p x a : Rat}
    (near : Nearest (A k) p x a) (pos : 0 ≤ x) (ng : ¬ Grid k x) :
    a-p ≤ 1 := by
  obtain ⟨n,lo,hi⟩ := floor_nat pos
  have lo' : (n:Rat) < x := by
    by_cases e : (n:Rat) = x
    · exact False.elim (ng (e ▸ grid_nat n k))
    · grind only
  have pn := near.2.2.2.2.1 (n:Rat) (nat_mem H k n) lo'
  have hi' : x < ((n+1:Nat):Rat) := by rw [Rat.natCast_add]; simpa using hi
  have an := near.2.2.2.2.2 _ (nat_mem H k (n+1)) hi'
  rw [Rat.natCast_add] at an
  simp at an
  grind only

/-- Direct uniqueness, independent of IsGapRule.unique in the imported file. -/
theorem unique_direct {B : Nat → Rat → Prop} (H : IsGapRule A) (G : IsGapRule B)
    (k : Nat) (t : Rat) : A k t ↔ B k t := by
  induction k generalizing t with
  | zero => rw [H.zero,G.zero]
  | succ k ih =>
    by_cases g : Grid (k+1) t
    case neg => exact ⟨fun h => False.elim (g (H.grid _ _ h)),
      fun h => False.elim (g (G.grid _ _ h))⟩
    by_cases old : Grid k t
    · exact (H.old k t old).trans ((ih t).trans (G.old k t old).symm)
    have units : ∀ n : Nat, ∀ t, Grid (k+1) t → ¬ Grid k t → t < (n:Rat)+1 →
        (A (k+1) t ↔ B (k+1) t) := by
      intro n
      induction n with
      | zero =>
        intro t g ng lt
        have lt : t < 1 := by simpa [Rat.zero_add] using lt
        rw [H.m0 k t g ng lt, G.m0 k t g ng lt]
      | succ n ihn =>
        intro t g ng lt
        by_cases small : t < 1
        · rw [H.m0 k t g ng small,G.m0 k t g ng small]
        have gt : 1 < t := by
          by_cases e : t = 1
          · exact False.elim (ng (e ▸ by simpa using grid_nat 1 k))
          · grind only
        have ng' : ¬ Grid k (t-1) := fun h => ng ((grid_shift (Rat.le_of_lt gt)).mp h)
        have prev := ihn (t-1) (grid_sub_one g (Rat.le_of_lt gt)) ng'
          (by rw [Rat.natCast_add] at lt; grind)
        by_cases m : A (k+1) (t-1)
        · exact iff_of_true (H.m1 k t g ng gt m) (G.m1 k t g ng gt (prev.mp m))
        have out : ¬ B (k+1) (t-1) := fun h => m (prev.mpr h)
        obtain ⟨p,a,near⟩ := near_exists H k (x := t-1) (by grind only)
        have w := near_width H near (by grind only) ng'
        obtain ⟨d,S,lead⟩ := leading_exists (D := a+1-t)
          (by have := near.2.2.2.1; grind only)
          (by have := near.2.2.1; grind only)
        exact (H.m2 k t p a d S g ng gt m near lead).trans
          ((ih _).trans (G.m2 k t p a d S g ng gt out
            (near.congr fun x => ih x) lead).symm)
    obtain ⟨n,_,hi⟩ := floor_nat (grid_iff.mp g).1
    exact units n t g old hi

/-- Open gaps in the union. No well-order or global neighbour existence assumed. -/
def Gap (A : Nat → Rat → Prop) (p a : Rat) : Prop :=
  U A p ∧ U A a ∧ p < a ∧ ∀ x, p < x → x < a → ¬ U A x

/-- Proposition 3.4(d), given the gap in (a),(b). -/
theorem gap_transfer (H : IsGapRule A) {p a t d S : Rat} {i : Nat}
    (gap : Gap A p a) (ga : Grid i a) (gp : Grid i p)
    (width : a-p = bit i) (lo : p+1 < t) (hi : t < a+1)
    (dyadic : ∃ j, Grid j t) (lead : Leading (a+1-t) d S) :
    U A t ↔ U A (p+1-2*S) := by
  obtain ⟨j,g⟩ := dyadic
  obtain ⟨l,nu,_⟩ := nu_exists g
  have px : p < t-1 := by grind only
  have xa : t-1 < a := by grind only
  have p0 := union_nonneg H gap.1
  have gt : 1 < t := by grind only
  have not_coarse : ¬ Grid i t := by
    intro h
    have m := ((grid_iff.mp (grid_sub_one h (by grind only))).2.sub
      (grid_iff.mp gp).2).minimal (by grind only)
    grind only
  have il : i < l := by
    by_cases h : i < l
    · exact h
    exact False.elim (not_coarse (nu.1.mono (by omega)))
  obtain ⟨k,rfl⟩ : ∃ k, l = k+1 := by
    cases l with
    | zero => omega
    | succ k => exact ⟨k,rfl⟩
  have ng : ¬ Grid k t := fun h => by have := nu.2 k h; omega
  have pk := (union_grid H (gp.mono (show i ≤ k by omega))).mp gap.1
  have ak := (union_grid H (ga.mono (show i ≤ k by omega))).mp gap.2.1
  have near : Nearest (A k) p (t-1) a := by
    refine ⟨pk,ak,px,xa,?_,?_⟩
    · intro c hc cx
      by_cases h : c ≤ p
      · exact h
      exact False.elim (gap.2.2.2 c (by grind only) (by grind only) ⟨k,hc⟩)
    · intro c hc xc
      by_cases h : a ≤ c
      · exact h
      exact False.elim (gap.2.2.2 c (by grind only) (by grind only) ⟨k,hc⟩)
  have out : ¬ A (k+1) (t-1) := fun h => gap.2.2.2 (t-1) px xa ⟨_,h⟩
  have b := bit_mono (show 0 ≤ i by omega)
  rw [bit] at b
  have pg := partner_grid H nu.1 near lead (by grind only)
  exact (union_grid H nu.1).trans ((H.m2 k t p a d S nu.1 ng gt out near lead).trans
    (union_grid H pg).symm)

/-- Section 3.2: first unit, including zero. -/
theorem first_unit_direct (H : IsGapRule A) {t : Rat} (lt : t < 1) :
    U A t ↔ ∃ j : Nat, t = 1-bit j := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h
    obtain ⟨j,nu,_⟩ := nu_exists (H.grid _ _ hk)
    have hj := (union_grid H nu.1).mp ⟨k,hk⟩
    cases j with
    | zero =>
      obtain ⟨n,e⟩ := nu.1
      rw [Rat.pow_zero] at e
      have et : t = (n:Rat) := by grind
      have nn : n = 0 := by
        by_cases h : n = 0
        · exact h
        have z := Rat.natCast_le_natCast.mpr (show 1 ≤ n by omega)
        simp at z
        grind only
      exact ⟨0,by rw [et,nn,bit]; grind⟩
    | succ j =>
      have ng : ¬ Grid j t := fun g => by have := nu.2 j g; omega
      exact ⟨j+1,by rw [bit_formula]; exact (H.m0 j t nu.1 ng lt).mp hj⟩
  · rintro ⟨j,rfl⟩
    cases j with
    | zero =>
      rw [bit,show (1:Rat)-1 = 0 by grind]
      exact ⟨0,by simpa using nat_mem H 0 0⟩
    | succ j =>
      have h := wall_level H (b := 0) (by simpa using nat_mem H j 0)
      exact ⟨j+1,by simpa [Rat.zero_add] using h⟩

theorem first_unit_nu {j : Nat} : Nu (1-bit j) j := by
  cases j with
  | zero =>
    rw [bit,show (1:Rat)-1 = 0 by grind]
    exact ⟨by simpa using grid_nat 0 0,fun n _ => Nat.zero_le n⟩
  | succ j =>
    have b := bit_mono (show 0 ≤ j+1 by omega)
    rw [bit] at b
    obtain ⟨g,ng⟩ := subbit_new (OnMesh.one j) (by grind only)
    exact ⟨g,fun n h => by
      by_cases le : j+1 ≤ n
      · exact le
      · exact False.elim (ng (h.mono (by omega)))⟩

theorem nu_unique {t : Rat} {i j : Nat} (ni : Nu t i) (nj : Nu t j) :
    i = j := Nat.le_antisymm (ni.2 _ nj.1) (nj.2 _ ni.1)

/-- All sufficiently fine steps below a wall are members, so every wall is a left limit. -/
theorem wall_limit (H : IsGapRule A) {b : Rat} (h : U A b) :
    Limit (U A) (b+1) := by
  intro t ht
  obtain ⟨k,hk⟩ := h
  obtain ⟨j,jk,small⟩ := fine_bit (ε := b+1-t) (by grind only) (k+1)
  have hj : U A (b+1-bit j) := by
    obtain ⟨i,nu,ik⟩ := nu_exists (H.grid _ _ hk)
    exact wall H ⟨k,hk⟩ nu (by omega)
  have pos := bit_pos j
  exact ⟨_,hj,by grind only,by grind only⟩

/-- Left alternative of the dichotomy. -/
def AllBelow (A : Nat → Rat → Prop) (u : Rat) (k : Nat) : Prop :=
  ∀ j, k ≤ j → U A (u-bit j)

/-- The right alternative, including the successor statement. -/
def IsolatedAt (A : Nat → Rat → Prop) (u : Rat) (k : Nat) : Prop :=
  Gap A (u-bit k) u ∧ Gap A u (u+bit (k+1))

/-- Proposition 3.4(a)-(c). -/
def Dichotomy (A : Nat → Rat → Prop) (u : Rat) (k : Nat) : Prop :=
  U A (u-bit k) ∧ (AllBelow A u k ∨ IsolatedAt A u k)

theorem first_unit_dichotomy (H : IsGapRule A) {u : Rat} {k : Nat}
    (hu : U A u) (nu : Nu u k) (pos : 0 < u) (lt : u < 1) :
    IsolatedAt A u k := by
  obtain ⟨j,ej⟩ := (first_unit_direct H lt).mp hu
  have jpos : 0 < j := by
    cases j with
    | zero => rw [bit] at ej; grind only
    | succ j => omega
  have kj : k = j := nu_unique nu (ej ▸ first_unit_nu)
  subst j
  obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := by
    cases k with
    | zero => omega
    | succ l => exact ⟨l,rfl⟩
  have b := bit_twice l
  have b' := bit_twice (l+1)
  have posb := bit_pos (l+1)
  have posb' := bit_pos (l+2)
  have eqp : u-bit (l+1) = 1-bit l := by grind only
  have eqa : u+bit (l+2) = 1-bit (l+2) := by grind only
  have hp : U A (u-bit (l+1)) := by
    rw [eqp]
    exact (first_unit_direct H (by have := bit_pos l; grind only)).mpr ⟨l,rfl⟩
  have ha : U A (u+bit (l+2)) := by
    rw [eqa]
    exact (first_unit_direct H (by grind only)).mpr ⟨l+2,rfl⟩
  refine ⟨⟨hp,hu,by grind only,?_⟩,⟨hu,ha,by grind only,?_⟩⟩
  · intro x lo hi hx
    obtain ⟨r,er⟩ := (first_unit_direct H (by grind only)).mp hx
    by_cases h : r ≤ l
    · have := bit_mono h
      grind only
    · have := bit_mono (show l+1 ≤ r by omega)
      grind only
  · intro x lo hi hx
    obtain ⟨r,er⟩ := (first_unit_direct H (by grind only)).mp hx
    by_cases h : r ≤ l+1
    · have := bit_mono h
      grind only
    · have := bit_mono (show l+2 ≤ r by omega)
      grind only

/-- Part of Proposition 3.4 for positive integer states. -/
theorem integer_dichotomy (H : IsGapRule A) {u : Rat} (g : Grid 0 u)
    (pos : 0 < u) : AllBelow A u 0 := by
  obtain ⟨n,eq⟩ := g
  rw [Rat.pow_zero] at eq
  have e : u = (n:Rat) := by grind
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := by
    cases n with
    | zero =>
      have uz : u = 0 := by simpa using e
      grind only
    | succ m => exact ⟨m,rfl⟩
  rw [Rat.natCast_add] at e
  have e' : u = (m:Rat)+1 := by simpa using e
  intro j _
  cases j with
  | zero =>
    rw [bit,show u-1 = (m:Rat) by grind only]
    exact ⟨0,nat_mem H 0 m⟩
  | succ j =>
    rw [e']
    exact ⟨j+1,wall_level H (nat_mem H j m)⟩

/-- The wall case of the induction in Proposition 3.4:
the endpoint at the coarsest spacing is obtained from the earlier state. -/
theorem dichotomy_wall_step (H : IsGapRule A) {u : Rat} {k : Nat}
    (nu : Nu (u-1) k) (prev : U A (u-1)) (endpt : U A (u-1-bit k)) :
    AllBelow A u k := by
  intro j le
  by_cases e : j = k
  · subst j
    have h := union_add_one H endpt
    rwa [show u-1-bit k+1 = u-bit k by grind only] at h
  · have h := wall H prev nu (show k < j by omega)
    rwa [show u-1+1-bit j = u-bit j by grind only] at h

theorem gap_from_isolated (H : IsGapRule A) {u t d S : Rat} {k : Nat}
    (nu : Nu u k) (iso : IsolatedAt A u k) (lo : u-bit k+1 < t) (hi : t < u+1)
    (g : ∃ j, Grid j t) (lead : Leading (u+1-t) d S) :
    U A t ↔ U A (u-bit k+1-2*S) := by
  have gp : Grid k (u-bit k) := grid_iff.mpr ⟨union_nonneg H iso.1.1,
    (grid_iff.mp nu.1).2.sub (OnMesh.bit_self _)⟩
  exact gap_transfer H iso.1 nu.1 gp (by grind only) lo hi g lead

theorem nu_shift_sub {u : Rat} {k : Nat} (nu : Nu u k) (gt : 1 ≤ u) :
    Nu (u-1) k :=
  ⟨grid_sub_one nu.1 gt,fun j g => nu.2 j (grid_add_one g |> fun h =>
    (show u-1+1 = u by grind only) ▸ h)⟩

/-- The predecessor of a newly resolved mesh point is on the coarser mesh.
Pure integer parity, not a statement about membership. -/
theorem mesh_sub_coarse {x : Rat} {k : Nat} (mx : OnMesh x (k+1))
    (ng : ¬ OnMesh x k) : OnMesh (x-bit (k+1)) k := by
  obtain ⟨z,rfl⟩ := mx
  have odd : z % 2 = 1 := by
    by_cases h : z % 2 = 1
    · exact h
    exfalso
    apply ng
    have eq : z = z/2 + z/2 := by omega
    refine ⟨z/2,?_⟩
    calc
      (z:Rat)*bit (k+1) = (((z/2+z/2):Int):Rat)*bit (k+1) := congrArg (fun v : Int => (v:Rat)*bit (k+1)) eq
      _ = _ := by rw [Rat.intCast_add,Rat.add_mul,← Rat.mul_add,bit_twice]
  have eq : z = (z/2+z/2)+1 := by omega
  refine ⟨z/2,?_⟩
  calc
    (z:Rat)*bit (k+1)-bit (k+1) = ((((z/2+z/2)+1):Int):Rat)*bit (k+1)-bit (k+1) := congrArg (fun v : Int => (v:Rat)*bit (k+1)-bit (k+1)) eq
    _ = _ := by
      rw [Rat.intCast_add,Rat.intCast_add,Rat.intCast_one,Rat.add_mul,Rat.add_mul,Rat.one_mul,← Rat.mul_add,bit_twice]
      grind only

theorem nu_not_mesh {x : Rat} {k : Nat} (nu : Nu x (k+1)) : ¬ OnMesh x k := by
  intro m
  have := nu.2 k (grid_iff.mpr ⟨(grid_iff.mp nu.1).1,m⟩)
  omega

/-- A positive mesh point strictly below twice the mesh width equals the width. -/
theorem mesh_small {x : Rat} {k : Nat} (m : OnMesh x k)
    (pos : 0 < x) (hi : x < bit k + bit k) : x = bit k := by
  have le := m.minimal pos
  by_cases e : x = bit k
  · exact e
  have le' := (m.sub (OnMesh.bit_self k)).minimal (by grind only)
  grind only

/-- If no point at x is on the old grid, an old-grid member beneath the
upper neighbour must lie at or below the lower neighbour. -/
theorem near_lower {k : Nat} {p x a y : Rat} (H : IsGapRule A)
    (near : Nearest (A k) p x a) (ng : ¬ Grid k x) (hy : A k y) (ya : y < a) :
    y ≤ p := by
  by_cases h : y < x
  · exact near.2.2.2.2.1 y hy h
  by_cases e : y = x
  · exact False.elim (ng (e ▸ H.grid _ _ hy))
  have := near.2.2.2.2.2 y hy (by grind only)
  grind only

/-- The upper neighbour must be isolated if the new point's predecessor
by unit translation is missing and dichotomy is known at the upper neighbour. -/
theorem nonwall_upper (H : IsGapRule A) {u p a : Rat} {k i : Nat}
    (nu : Nu u (k+1)) (gt : 1 < u) (out : ¬ U A (u-1))
    (near : Nearest (A k) p (u-1) a) (_na : Nu a i) (ik : i ≤ k)
    (da : Dichotomy A a i) :
    IsolatedAt A a i ∧ p = a-bit i := by
  have ng : ¬ Grid k (u-1) := fun h => by
    have := nu.2 k (grid_add_one h |> fun h => (show u-1+1 = u by grind only) ▸ h)
    omega
  have am := (grid_iff.mp (H.grid _ _ near.2.1)).2
  have um := (grid_iff.mp nu.1).2
  have px := near.2.2.1
  have xa := near.2.2.2.1
  have ap : 0 < a := by grind only
  have bitp := bit_pos i
  have iso : IsolatedAt A a i := by
    rcases da.2 with all | iso
    · have y := all k ik
      have gy : Grid k (a-bit k) := grid_iff.mpr ⟨union_nonneg H y,
        am.sub (OnMesh.bit_self k)⟩
      have yp := near_lower H near ng ((union_grid H gy).mp y)
        (by have := bit_pos k; grind only)
      have diff := (am.finer (Nat.le_succ k)).sub (um.sub (OnMesh.one _))
      have bit2 := bit_twice k
      have eq := mesh_small diff (by grind only) (by grind only)
      exact False.elim (out (show U A (u-1) from
        (show a-bit (k+1) = u-1 by grind only) ▸ all (k+1) (by omega)))
    · exact iso
  have y := iso.1.1
  have gy : Grid k (a-bit i) := grid_iff.mpr ⟨union_nonneg H y,
    am.sub ((OnMesh.bit_self i).finer ik)⟩
  have yp := near_lower H near ng ((union_grid H gy).mp y) (by grind only)
  have pp : p ≤ a-bit i := by
    by_cases h : p ≤ a-bit i
    · exact h
    exact False.elim (iso.1.2.2.2 p (by grind only) (by grind only) ⟨k,near.1⟩)
  exact ⟨iso,Rat.le_antisymm pp yp⟩

theorem dyadic_mem (H : IsGapRule A) {x : Rat} (h : U A x) : ∃ j, Grid j x :=
  ⟨_, H.grid _ _ h.choose_spec⟩

theorem dyadic_subbit {x : Rat} {k j : Nat} (gx : Grid k x) (pos : 0 ≤ x-bit j) :
    ∃ l, Grid l (x-bit j) :=
  ⟨max k j,grid_iff.mpr ⟨pos,((grid_iff.mp gx).2.finer (by omega)).sub
    ((OnMesh.bit_self j).finer (by omega))⟩⟩

theorem dyadic_addbit {x : Rat} {k j : Nat} (gx : Grid k x) :
    ∃ l, Grid l (x+bit j) :=
  ⟨max k j,grid_iff.mpr ⟨by have := (grid_iff.mp gx).1; have := bit_pos j; grind only,
    ((grid_iff.mp gx).2.finer (by omega)).add ((OnMesh.bit_self j).finer (by omega))⟩⟩

/-- The leading power of a positive mesh depth is on that mesh. -/
theorem leading_mesh {D S : Rat} {j k : Nat} (m : OnMesh D k)
    (lead : Leading D (bit j) S) : j ≤ k ∧ OnMesh S k := by
  have b := bit_pos j
  have ld := lead.2.1
  have hd := lead.2.2.1
  have eq := lead.2.2.2
  have dm := m.minimal (by grind only)
  have jk : j ≤ k := by
    by_cases h : j ≤ k
    · exact h
    have := bit_mono (show k+1 ≤ j by omega)
    have := bit_twice k
    grind only
  have ms := m.sub ((OnMesh.bit_self j).finer jk)
  rw [show D-bit j = S by grind only] at ms
  exact ⟨jk,ms⟩

/-- A single-bit depth, including the left endpoint of a block. -/
theorem single_depth_member (H : IsGapRule A) {a : Rat} {i j : Nat}
    (nu : Nu a i) (iso : IsolatedAt A a i) (le : i ≤ j) :
    U A (a+1-bit j) := by
  have p0 := union_nonneg H iso.1.1
  have qpos := bit_pos j
  by_cases e : i = j
  · subst j
    have h := union_add_one H iso.1.1
    rwa [show a-bit i+1 = a+1-bit i by grind only] at h
  have bl := bit_lt (show i < j by omega)
  have g := dyadic_subbit (j := j) (grid_add_one nu.1) (by grind only)
  have lead : Leading (a+1-(a+1-bit j)) (bit j) 0 :=
    ⟨⟨j,bit_formula _⟩,by grind only,by grind only,by grind only⟩
  apply (gap_from_isolated H nu iso (by grind only) (by grind only) g lead).mpr
  have h := union_add_one H iso.1.1
  rwa [show a-bit i+1-2*0 = a-bit i+1 by grind only]

/-- Case S=0 of the nonwall induction: the point is in the left-limit branch. -/
theorem nonwall_single (H : IsGapRule A) {a u : Rat} {i k : Nat}
    (na : Nu a i) (iso : IsolatedAt A a i) (ik : i ≤ k)
    (ipos : 0 < i) (eq : u = a+1-bit (k+1)) :
    AllBelow A u (k+1) := by
  intro j le
  by_cases e : j = k+1
  · subst j
    have hh := single_depth_member H na iso ik
    rwa [show a+1-bit k = u-bit (k+1) by have := bit_twice k; grind only] at hh
  have bl := bit_lt (show k+1 < j by omega)
  have bci := bit_mono (show i ≤ k by omega)
  have b2 := bit_twice k
  have bp := bit_pos j
  have p0 := union_nonneg H iso.1.1
  have lo : a-bit i+1 < u-bit j := by grind only
  have hi : u-bit j < a+1 := by grind only
  have gu : Grid (k+1) u := by
    rw [eq]
    exact grid_iff.mpr ⟨by grind only,(((grid_iff.mp na.1).2.finer (by omega)).add
      (OnMesh.one _)).sub (OnMesh.bit_self _)⟩
  have g := dyadic_subbit gu (j := j) (by grind only)
  have lead : Leading (a+1-(u-bit j)) (bit (k+1)) (bit j) :=
    ⟨⟨k+1,bit_formula _⟩,by grind only,by grind only,by grind only⟩
  have ip := union_nonneg H iso.1.1
  have coarse : Grid (i-1) (a-bit i) := by
    obtain ⟨l,rfl⟩ : ∃ l, i = l+1 := by cases i with
      | zero => omega
      | succ l => exact ⟨l,rfl⟩
    exact grid_iff.mpr ⟨ip,mesh_sub_coarse (grid_iff.mp na.1).2 (nu_not_mesh na)⟩
  obtain ⟨r,np,ri⟩ := nu_exists coarse
  obtain ⟨j',rfl⟩ : ∃ j', j = j'+1 := by cases j with
    | zero => omega
    | succ j' => exact ⟨j',rfl⟩
  have hw := wall H iso.1.1 np (show r < j' by omega)
  have b := bit_twice j'
  apply (gap_from_isolated H na iso lo hi g lead).mpr
  rwa [show a-bit i+1-2*bit (j'+1) = a-bit i+1-bit j' by grind only]

theorem leading_double_le {m D S : Rat} {i j : Nat}
    (eq : m = bit i) (lt : D < m) (lead : Leading D (bit j) S) :
    i < j ∧ bit j+bit j ≤ m := by
  have ld := lead.2.1
  have ij : i < j := by
    by_cases h : i < j
    · exact h
    have := bit_mono (show j ≤ i by omega)
    grind only
  have := bit_mono (show i+1 ≤ j by omega)
  have := bit_twice (j-1)
  have bb := bit_twice i
  grind only

/-- In the multi-bit case, the reduced argument has exact level k. -/
theorem reduced_nu (H : IsGapRule A) {a u S : Rat} {i j k : Nat}
    (na : Nu a i) (nu : Nu u (k+1)) (iso : IsolatedAt A a i)
    (ik : i ≤ k) (ipos : 0 < i)
    (lead : Leading (a+1-u) (bit j) S) (spos : 0 < S)
    (red : U A (a-bit i+1-2*S)) :
    Nu (a-bit i+1-2*S) k := by
  have am := (grid_iff.mp na.1).2
  have af := am.finer (show i ≤ k+1 by omega)
  have um := (grid_iff.mp nu.1).2
  have dm := (af.add (OnMesh.one _)).sub um
  obtain ⟨jk,ms⟩ := leading_mesh dm lead
  have sm := ms.minimal spos
  have sl := lead.2.2.1
  have eq := lead.2.2.2
  have jk' : j ≤ k := by
    by_cases h : j ≤ k
    · exact h
    have e : j = k+1 := by omega
    subst j
    grind only
  have sn : ¬ OnMesh S k := by
    intro h
    have m := ((am.finer ik).add (OnMesh.one k)).sub
      (((OnMesh.bit_self j).finer jk').add h)
    rw [show a+1-(bit j+S) = u by grind only] at m
    exact nu_not_mesh nu m
  have pmesh : OnMesh (a-bit i) (i-1) := by
    obtain ⟨l,rfl⟩ : ∃ l, i = l+1 := by cases i with
      | zero => omega
      | succ l => exact ⟨l,rfl⟩
    exact mesh_sub_coarse am (nu_not_mesh na)
  have pm := pmesh.finer (show i-1 ≤ k by omega)
  refine ⟨grid_iff.mpr ⟨union_nonneg H red,(pm.add (OnMesh.one k)).sub ms.twice⟩,?_⟩
  intro n gn
  by_cases h : k ≤ n
  · exact h
  obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := by cases k with
    | zero => omega
    | succ l => exact ⟨l,rfl⟩
  have vm := (pmesh.finer (show i-1 ≤ l by omega)).add (OnMesh.one l)
  have sm2 := vm.sub ((grid_iff.mp gn).2.finer (show n ≤ l by omega))
  rw [show a-bit i+1-(a-bit i+1-2*S) = 2*S by grind only] at sm2
  have sm1 := sm2.half
  rw [show 2*S/2 = S by grind] at sm1
  exact False.elim (sn sm1)

/-- Local affine transfer around an accepted nonwall point with S>0. -/
theorem local_multi_transfer (H : IsGapRule A) {a u S x : Rat} {i j k : Nat}
    (na : Nu a i) (iso : IsolatedAt A a i) (nu : Nu u (k+1)) (ik : i ≤ k)
    (lo : a-bit i+1 < u) (hi : u < a+1)
    (lead : Leading (a+1-u) (bit j) S) (spos : 0 < S)
    (xl : u-bit (k+1) < x) (xh : x < u+bit (k+1)) (gx : ∃ l, Grid l x) :
    U A x ↔ U A (a-bit i+1-2*S+2*(x-u)) := by
  have am := (grid_iff.mp na.1).2.finer (show i ≤ k+1 by omega)
  have dm := (am.add (OnMesh.one _)).sub (grid_iff.mp nu.1).2
  obtain ⟨jk,ms⟩ := leading_mesh dm lead
  have sm := ms.minimal spos
  have eq := lead.2.2.2
  have sl := lead.2.2.1
  have sd := (((OnMesh.bit_self j).finer jk).sub ms).minimal (by grind only)
  have vm := ((am.sub ((OnMesh.bit_self i).finer (by omega))).add (OnMesh.one _))
  have vl := ((grid_iff.mp nu.1).2.sub vm).minimal (by grind only)
  have vh := dm.minimal (by grind only)
  have lead' : Leading (a+1-x) (bit j) (S-(x-u)) :=
    ⟨⟨j,bit_formula _⟩,by grind only,by grind only,by grind only⟩
  have tr := gap_from_isolated H na iso (t := x) (by grind only) (by grind only) gx lead'
  rwa [show a-bit i+1-2*(S-(x-u)) = a-bit i+1-2*S+2*(x-u) by grind only] at tr

/-- The multi-bit induction step, given dichotomy at the lower-denominator argument. -/
theorem nonwall_multi (H : IsGapRule A) {a u S : Rat} {i j k : Nat}
    (na : Nu a i) (iso : IsolatedAt A a i) (nu : Nu u (k+1)) (ik : i ≤ k)
    (lo : a-bit i+1 < u) (hi : u < a+1)
    (lead : Leading (a+1-u) (bit j) S) (spos : 0 < S)
    (hu : U A u) (dr : Dichotomy A (a-bit i+1-2*S) k) :
    Dichotomy A u (k+1) := by
  have am := (grid_iff.mp na.1).2.finer (show i ≤ k+1 by omega)
  have dm := (am.add (OnMesh.one _)).sub (grid_iff.mp nu.1).2
  obtain ⟨jk,ms⟩ := leading_mesh dm lead
  have sm := ms.minimal spos
  have eq := lead.2.2.2
  have sl := lead.2.2.1
  have sd := (((OnMesh.bit_self j).finer jk).sub ms).minimal (by grind only)
  have cpos := bit_pos (k+1)
  have b2 := bit_twice k
  have p0 := union_nonneg H iso.1.1
  have vm := ((am.sub ((OnMesh.bit_self i).finer (by omega))).add (OnMesh.one _))
  have vl := ((grid_iff.mp nu.1).2.sub vm).minimal (by grind only)
  have vh := dm.minimal (by grind only)
  obtain ⟨ij,dle⟩ := leading_double_le (rfl : bit i = bit i) (by grind only) lead
  have endpt : U A (u-bit (k+1)) := by
    by_cases e : S+bit (k+1) = bit j
    · obtain ⟨l,rfl⟩ : ∃ l, j = l+1 := by cases j with
        | zero => omega
        | succ l => exact ⟨l,rfl⟩
      have h := single_depth_member H na iso (j := l) (by omega)
      rwa [show a+1-bit l = u-bit (k+1) by have := bit_twice l; grind only] at h
    have sl' : S+bit (k+1) < bit j := by grind only
    have lead' : Leading (a+1-(u-bit (k+1))) (bit j) (S+bit (k+1)) :=
      ⟨⟨j,bit_formula _⟩,by grind only,by grind only,by grind only⟩
    have gx := dyadic_subbit nu.1 (j := k+1) (by grind only)
    have tr := gap_from_isolated H na iso (t := u-bit (k+1))
      (by grind only) (by grind only) gx lead'
    apply tr.mpr
    have h := dr.1
    rwa [show a-bit i+1-2*(S+bit (k+1)) = a-bit i+1-2*S-bit k by grind only]
  refine ⟨endpt,?_⟩
  rcases dr.2 with all | isol
  · left
    intro n kn
    by_cases e : n = k+1
    · subst n; exact endpt
    have bn := bit_lt (show k+1 < n by omega)
    have bp := bit_pos n
    have gx := dyadic_subbit nu.1 (j := n) (by grind only)
    have tr := local_multi_transfer H na iso nu ik lo hi lead spos
      (x := u-bit n) (by grind only) (by grind only) gx
    obtain ⟨l,rfl⟩ : ∃ l, n = l+1 := by cases n with
      | zero => omega
      | succ l => exact ⟨l,rfl⟩
    apply tr.mpr
    have h := all l (by omega)
    rwa [show a-bit i+1-2*S+2*(u-bit (l+1)-u) = a-bit i+1-2*S-bit l by
      have := bit_twice l; grind only]
  · right
    have b3 := bit_twice (k+1)
    have bp3 := bit_pos (k+2)
    have succm : U A (u+bit (k+2)) := by
      have gx := dyadic_addbit (j := k+2) nu.1
      have tr := local_multi_transfer H na iso nu ik lo hi lead spos
        (x := u+bit (k+2)) (by grind only) (by grind only) gx
      apply tr.mpr
      have hh := isol.2.2.1
      rwa [show a-bit i+1-2*S+2*(u+bit (k+2)-u) =
        a-bit i+1-2*S+bit (k+1) by grind only]
    refine ⟨⟨endpt,hu,by grind only,?_⟩,⟨hu,succm,by grind only,?_⟩⟩
    · intro x xl xh hx
      have tr := local_multi_transfer H na iso nu ik lo hi lead spos xl
        (by grind only) (dyadic_mem H hx)
      exact isol.1.2.2.2 _ (by grind only) (by grind only) (tr.mp hx)
    · intro x xl xh hx
      have tr := local_multi_transfer H na iso nu ik lo hi lead spos (by grind only)
        (by grind only) (x := x) (dyadic_mem H hx)
      exact isol.2.2.2.2 _ (by grind only) (by grind only) (tr.mp hx)

theorem all_not_isolated {u : Rat} {k : Nat} (all : AllBelow A u k)
    (iso : IsolatedAt A u k) : False := by
  have h := all (k+1) (Nat.le_succ _)
  have := bit_lt (Nat.lt_succ_self k)
  have := bit_pos (k+1)
  exact iso.1.2.2.2 _ (by grind only) (by grind only) h

/-- Proposition 3.4(a)-(c), directly from the six fields of IsGapRule.
Outer strong induction on ν; inner induction on a unit bound. -/
theorem dichotomy (H : IsGapRule A) (k : Nat) :
    ∀ u, U A u → Nu u k → 0 < u → Dichotomy A u k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      intro u hu nu pos
      have all := integer_dichotomy H nu.1 pos
      exact ⟨all 0 (by omega),Or.inl all⟩
    | succ k =>
      have units : ∀ n : Nat, ∀ u, U A u → Nu u (k+1) → 0 < u →
          u < (n:Rat)+1 → Dichotomy A u (k+1) := by
        intro n
        induction n with
        | zero =>
          intro u hu nu pos lt
          have lt : u < 1 := by simpa [Rat.zero_add] using lt
          have iso := first_unit_dichotomy H hu nu pos lt
          exact ⟨iso.1.1,Or.inr iso⟩
        | succ n prev =>
          intro u hu nu pos lt
          by_cases small : u < 1
          · have iso := first_unit_dichotomy H hu nu pos small
            exact ⟨iso.1.1,Or.inr iso⟩
          have gt : 1 < u := by
            by_cases e : u = 1
            · have g : Grid k u := e ▸ (by simpa using grid_nat 1 k)
              have := nu.2 k g
              omega
            · grind only
          by_cases wall' : U A (u-1)
          · have nprev := nu_shift_sub nu (Rat.le_of_lt gt)
            have dprev := prev (u-1) wall' nprev (by grind only)
              (by rw [Rat.natCast_add] at lt; grind)
            have all := dichotomy_wall_step H nprev wall' dprev.1
            exact ⟨all (k+1) (by omega),Or.inl all⟩
          obtain ⟨p,a,near⟩ := near_exists H k (x := u-1) (by grind only)
          obtain ⟨i,na,ik⟩ := nu_exists (H.grid _ _ near.2.1)
          have ap : 0 < a := by have := near.2.2.2.1; grind only
          have da := ih i (by omega) a ⟨k,near.2.1⟩ na ap
          obtain ⟨iso,ep⟩ := nonwall_upper H nu gt wall' near na ik da
          have ipos : 0 < i := by
            cases i with
            | zero => exact False.elim (all_not_isolated (integer_dichotomy H na.1 ap) iso)
            | succ i => omega
          subst p
          have lo : a-bit i+1 < u := by have := near.2.2.1; grind only
          have hi : u < a+1 := by have := near.2.2.2.1; grind only
          have bi := bit_mono (show 0 ≤ i by omega)
          rw [bit] at bi
          obtain ⟨d,S,lead⟩ := leading_exists (D := a+1-u)
            (by grind only) (by grind only)
          obtain ⟨j,ed,_,_,_⟩ := leading_bit lead
          subst d
          have eq := lead.2.2.2
          have sl := lead.2.1
          by_cases sz : S = 0
          · have am := (grid_iff.mp na.1).2.finer (show i ≤ k+1 by omega)
            have dm := (am.add (OnMesh.one _)).sub (grid_iff.mp nu.1).2
            obtain ⟨jk,_⟩ := leading_mesh dm lead
            have je : j = k+1 := by
              by_cases h : j = k+1
              · exact h
              have um := (((grid_iff.mp na.1).2.finer ik).add (OnMesh.one k)).sub
                ((OnMesh.bit_self j).finer (show j ≤ k by omega))
              rw [show a+1-bit j = u by grind only] at um
              exact False.elim (nu_not_mesh nu um)
            subst j
            have all := nonwall_single H na iso ik ipos (by grind only : u = a+1-bit (k+1))
            exact ⟨all (k+1) (by omega),Or.inl all⟩
          have spos : 0 < S := by grind only
          have red := (gap_from_isolated H na iso lo hi ⟨k+1,nu.1⟩ lead).mp hu
          have nr := reduced_nu H na nu iso ik ipos lead spos red
          have rp := partner_bounds near lead (by grind only)
          have p0 := union_nonneg H iso.1.1
          have dr := ih k (by omega) _ red nr (by grind only)
          exact nonwall_multi H na iso nu ik lo hi lead spos hu dr
      intro u hu nu pos
      obtain ⟨n,_,hi⟩ := floor_nat (Rat.le_of_lt pos)
      exact units n u hu nu pos hi

/-! # Structural consequences -/

theorem all_limit (all : AllBelow A u k) : Limit (U A) u := by
  intro t ht
  obtain ⟨j,jk,sm⟩ := fine_bit (ε := u-t) (by grind only) k
  have pos := bit_pos j
  exact ⟨_,all j jk,by grind only,by grind only⟩

theorem iso_not_limit (iso : IsolatedAt A u k) : ¬ Limit (U A) u := by
  intro lim
  obtain ⟨x,hx,l,r⟩ := lim (u-bit k) iso.1.2.2.1
  exact iso.1.2.2.2 x l r hx

theorem limit_iff_all (H : IsGapRule A) {u : Rat} {k : Nat} (hu : U A u)
    (nu : Nu u k) (pos : 0 < u) : Limit (U A) u ↔ AllBelow A u k := by
  refine ⟨?_,all_limit⟩
  intro lim
  rcases (dichotomy H k u hu nu pos).2 with all | iso
  · exact all
  · exact False.elim (iso_not_limit iso lim)

/-- The positive isolated points have the precise predecessor and successor. -/
theorem isolated_iff (H : IsGapRule A) {u : Rat} {k : Nat} (hu : U A u)
    (nu : Nu u k) (pos : 0 < u) :
    ¬ Limit (U A) u ↔ IsolatedAt A u k := by
  refine ⟨?_,iso_not_limit⟩
  intro nlim
  rcases (dichotomy H k u hu nu pos).2 with all | iso
  · exact False.elim (nlim (all_limit all))
  · exact iso

theorem isolated_noninteger (H : IsGapRule A) {u : Rat} {k : Nat}
    (nu : Nu u k) (pos : 0 < u) (iso : IsolatedAt A u k) : 0 < k := by
  cases k with
  | zero => exact False.elim (all_not_isolated (integer_dichotomy H nu.1 pos) iso)
  | succ k => omega

theorem integer_limit (H : IsGapRule A) (n : Nat) (pos : 0 < n) :
    Limit (U A) (n:Rat) :=
  all_limit (integer_dichotomy H (grid_nat n 0) (by
    have := Rat.natCast_lt_natCast.mpr pos
    simpa using this))

/-- Well-order, stated using the minimum property instead of sequences. -/
def Ordered (P : Rat → Prop) : Prop :=
  ∀ Q : Rat → Prop, (∃ t, P t ∧ Q t) →
    ∃ t, P t ∧ Q t ∧ ∀ x, P x → Q x → t ≤ x

def Bound (A : Nat → Rat → Prop) (b : Rat) (x : Rat) : Prop :=
  U A x ∧ x ≤ b

theorem ordered_first (H : IsGapRule A) : Ordered (Bound A 1) := by
  intro Q ex
  by_cases lower : ∃ x, Bound A 1 x ∧ Q x ∧ x < 1
  · obtain ⟨x,hx,hq,lt⟩ := lower
    obtain ⟨j,e⟩ := (first_unit_direct H lt).mp hx.1
    let R := fun j : Nat => Q (1-bit j)
    obtain ⟨l,ql,best⟩ := leastNat R ⟨j,by unfold R; rwa [← e]⟩
    have bp := bit_pos l
    have mem := (first_unit_direct H (t := 1-bit l) (by grind only)).mpr ⟨l,rfl⟩
    refine ⟨_,⟨mem,by grind only⟩,ql,?_⟩
    intro y hy qy
    by_cases h : y < 1
    · obtain ⟨r,er⟩ := (first_unit_direct H h).mp hy.1
      have := bit_mono (best r (by unfold R; rwa [← er]))
      grind only
    · grind only
  · obtain ⟨x,hx,hq⟩ := ex
    refine ⟨x,hx,hq,?_⟩
    intro y hy qy
    have h := fun ly : y < 1 => lower ⟨y,hy,qy,ly⟩
    have := hy.2
    have := hx.2
    grind only

/-- A proof of the paper's well-ordering argument using minima rather than
descending sequences: at an isolated state, choose the least leading exponent.
Transfer the selected part of the set to the earlier bound p+1. -/
theorem ordered_extend (H : IsGapRule A) {b : Rat} (hb : U A b)
    (prior : ∀ p, U A p → p < b → Ordered (Bound A (p+1))) :
    Ordered (Bound A (b+1)) := by
  intro Q ex
  by_cases earlier : ∃ p, U A p ∧ p < b ∧ ∃ x, Bound A (p+1) x ∧ Q x
  · obtain ⟨p,hp,pb,ex'⟩ := earlier
    obtain ⟨x,hx,hq,best⟩ := prior p hp pb Q ex'
    refine ⟨x,⟨hx.1,by have := hx.2; grind only⟩,hq,?_⟩
    intro y hy qy
    by_cases le : y ≤ p+1
    · exact best y ⟨hy.1,le⟩ qy
    · have := hx.2; grind only
  have above : ∀ p, U A p → p < b → ∀ x, Bound A (b+1) x → Q x → p+1 < x := by
    intro p hp pb x hx qx
    by_cases le : p+1 < x
    · exact le
    exact False.elim (earlier ⟨p,hp,pb,x,⟨hx.1,by grind only⟩,qx⟩)
  by_cases bz : b = 0
  · subst b
    simpa [Rat.zero_add] using ordered_first H Q (by simpa [Rat.zero_add] using ex)
  obtain ⟨k,g⟩ := dyadic_mem H hb
  obtain ⟨i,nu,_⟩ := nu_exists g
  have bpos : 0 < b := by have := union_nonneg H hb; grind only
  rcases (dichotomy H i b hb nu bpos).2 with all | iso
  · obtain ⟨x,hx,hq⟩ := ex
    have eq : x = b+1 := by
      by_cases e : x = b+1
      · exact e
      have lt : x-1 < b := by have := hx.2; grind only
      obtain ⟨p,hp,xp,pb⟩ := all_limit all (x-1) lt
      have := above p hp pb x hx hq
      grind only
    refine ⟨x,hx,hq,?_⟩
    intro y hy qy
    by_cases e : x ≤ y
    · exact e
    have lt : y-1 < b := by grind only
    obtain ⟨p,hp,yp,pb⟩ := all_limit all (y-1) lt
    have := above p hp pb y hy qy
    grind only
  · let p := b-bit i
    have hp : U A p := iso.1.1
    have pb : p < b := iso.1.2.2.1
    have gp : ∀ x, Bound A (b+1) x → Q x → p+1 < x := above p hp pb
    by_cases interior : ∃ x, Bound A (b+1) x ∧ Q x ∧ x < b+1
    · obtain ⟨x,hx,qx,xb⟩ := interior
      have xp := gp x hx qx
      have bwidth := bit_mono (show 0 ≤ i by omega)
      rw [bit] at bwidth
      obtain ⟨d,S,lead⟩ := leading_exists (D := b+1-x) (by grind only) (by unfold p at xp; grind only)
      obtain ⟨j,ej,_,_,_⟩ := leading_bit lead
      subst d
      let R := fun j : Nat => ∃ y S, Bound A (b+1) y ∧ Q y ∧
        y < b+1 ∧ Leading (b+1-y) (bit j) S
      obtain ⟨l,rl,best⟩ := leastNat R ⟨j,x,S,hx,qx,xb,lead⟩
      let T := fun z : Rat => ∃ y S, Bound A (b+1) y ∧ Q y ∧ y < b+1 ∧
        Leading (b+1-y) (bit l) S ∧ z = p+1-2*S
      have mapped : ∀ y S, Bound A (b+1) y → Q y → y < b+1 →
          Leading (b+1-y) (bit l) S → Bound A (p+1) (p+1-2*S) := by
        intro y S hy qy yb ld
        have yp := gp y hy qy
        have mem := (gap_from_isolated H nu iso yp yb (dyadic_mem H hy.1) ld).mp hy.1
        have le := ld.2.1
        have eq := ld.2.2.2
        exact ⟨mem,by grind only⟩
      obtain ⟨y,Tail,hy,qy,yb,ld⟩ := rl
      have exT : ∃ z, Bound A (p+1) z ∧ T z :=
        ⟨_,mapped y Tail hy qy yb ld, y,Tail,hy,qy,yb,ld,rfl⟩
      obtain ⟨z,hz,⟨r,s,hr,qr,rb,lr,ez⟩,minz⟩ := prior p hp pb T exT
      refine ⟨r,hr,qr,?_⟩
      intro v hv qv
      by_cases vb : v < b+1
      · have vp := gp v hv qv
        obtain ⟨d,S,lv⟩ := leading_exists (D := b+1-v)
          (by grind only) (by unfold p at vp; grind only)
        obtain ⟨j,ej,_,_,_⟩ := leading_bit lv
        subst d
        have lj := best j ⟨v,S,hv,qv,vb,lv⟩
        by_cases e : j = l
        · subst j
          have le := minz (p+1-2*S) (mapped v S hv qv vb lv)
            ⟨v,S,hv,qv,vb,lv,rfl⟩
          have er := lr.2.2.2
          have ev := lv.2.2.2
          grind only
        · have bmono := bit_mono (show l+1 ≤ j by omega)
          have bt := bit_twice l
          have hr' := lr.2.1
          have hv' := lv.2.2.1
          grind only
      · grind only
    · obtain ⟨x,hx,qx⟩ := ex
      refine ⟨x,hx,qx,?_⟩
      intro y hy qy
      have h := fun lt : y < b+1 => interior ⟨y,hy,qy,lt⟩
      have := hx.2
      grind only

theorem ordered_bounded (H : IsGapRule A) (n : Nat) :
    Ordered (Bound A (n:Rat)) := by
  induction n with
  | zero =>
    intro Q ex
    obtain ⟨x,hx,qx⟩ := ex
    refine ⟨x,hx,qx,?_⟩
    intro y hy qy
    have := union_nonneg H hy.1
    have := hx.2
    simp at this
    grind only
  | succ n ih =>
    have all : ∀ b, U A b → b ≤ (n:Rat) → Ordered (Bound A (b+1)) := by
      intro b hb bn
      by_cases h : Ordered (Bound A (b+1))
      · exact h
      obtain ⟨a,ha,bad,least⟩ := ih (fun a => ¬ Ordered (Bound A (a+1))) ⟨b,⟨hb,bn⟩,h⟩
      exfalso
      apply bad
      apply ordered_extend H ha.1
      intro p hp pa
      by_cases ord : Ordered (Bound A (p+1))
      · exact ord
      have ap := least p ⟨hp,by have := ha.2; grind only⟩ ord
      grind only
    have result := all (n:Rat) ⟨0,nat_mem H 0 n⟩ Rat.le_refl
    rw [Rat.natCast_add]
    simpa using result

theorem ordered_union (H : IsGapRule A) : Ordered (U A) := by
  intro Q ex
  obtain ⟨x,hx,qx⟩ := ex
  obtain ⟨n,_,hi⟩ := floor_nat (union_nonneg H hx)
  have hi' : x ≤ ((n+1:Nat):Rat) := by rw [Rat.natCast_add]; simp; grind only
  obtain ⟨y,hy,qy,best⟩ := ordered_bounded H (n+1) Q ⟨x,⟨hx,hi'⟩,qx⟩
  refine ⟨y,hy.1,qy,?_⟩
  intro z hz qz
  by_cases le : z ≤ ((n+1:Nat):Rat)
  · exact best z ⟨hz,le⟩ qz
  · have := hy.2; grind only

/-- S1 (rational closedness): every nonnegative rational outside the union
lies strictly in an open gap with endpoints in the union. -/
theorem outside_gap (H : IsGapRule A) {x : Rat} (pos : 0 ≤ x) (out : ¬ U A x) :
    ∃ p a, Gap A p a ∧ p < x ∧ x < a := by
  obtain ⟨n,_,hi⟩ := floor_nat pos
  have ex : ∃ a, U A a ∧ x < a := by
    refine ⟨((n+1:Nat):Rat),⟨0,nat_mem H 0 (n+1)⟩,?_⟩
    rw [Rat.natCast_add]; simpa using hi
  obtain ⟨a,ha,xa,least⟩ := ordered_union H (fun a => x < a) ex
  have nlim : ¬ Limit (U A) a := by
    intro h
    obtain ⟨b,hb,xb,ba⟩ := h x xa
    have := least b hb xb
    grind only
  obtain ⟨k,g⟩ := dyadic_mem H ha
  obtain ⟨i,nu,_⟩ := nu_exists g
  have iso := (isolated_iff H ha nu (by grind only)).mp nlim
  have px : a-bit i < x := by
    by_cases lt : a-bit i < x
    · exact lt
    by_cases e : a-bit i = x
    · exact False.elim (out (e ▸ iso.1.1))
    have := least _ iso.1.1 (by grind only)
    have := iso.1.2.2.1
    grind only
  exact ⟨_,a,iso.1,px,xa⟩

/-- An abstract strict rational cut with no point of the union on its boundary.
This captures a nonnegative real outside the union: L(q) means q<x,
R(q) means x<q. Completeness of the real numbers is not needed. -/
theorem cut_gap (H : IsGapRule A) (L R : Rat → Prop)
    (partition : ∀ x, U A x → L x ∨ R x)
    (ordered : ∀ x y, L x → R y → x < y)
    (openRight : ∀ y, R y → ∃ z, R z ∧ z < y)
    (above : ∃ y, U A y ∧ R y)
    (below : ∃ y, U A y ∧ L y) :
    ∃ p a, Gap A p a ∧ L p ∧ R a := by
  obtain ⟨a,ha,ra,least⟩ := ordered_union H R above
  have nlim : ¬ Limit (U A) a := by
    intro h
    obtain ⟨z,rz,za⟩ := openRight a ra
    obtain ⟨b,hb,zb,ba⟩ := h z za
    rcases partition b hb with lb | rb
    · have := ordered b z lb rz
      grind only
    · have := least b hb rb
      grind only
  obtain ⟨y,hy,ly⟩ := below
  have ya := ordered y a ly ra
  have pos : 0 < a := by have := union_nonneg H hy; grind only
  obtain ⟨k,g⟩ := dyadic_mem H ha
  obtain ⟨i,nu,_⟩ := nu_exists g
  have iso := (isolated_iff H ha nu pos).mp nlim
  refine ⟨_,a,iso.1,?_,ra⟩
  rcases partition _ iso.1.1 with lp | rp
  · exact lp
  · have := least _ iso.1.1 rp
    have := iso.1.2.2.1
    grind only

/-- Positive isolated states are precisely the states having the two gaps
described in (S2); all positive limit states have (S3). This bundles the
pointwise assertions without identifying the family with any other set. -/
theorem structure_local (H : IsGapRule A) {u : Rat} {k : Nat}
    (hu : U A u) (nu : Nu u k) (pos : 0 < u) :
    (Limit (U A) u → AllBelow A u k) ∧
    (¬ Limit (U A) u → 0 < k ∧ IsolatedAt A u k) := by
  refine ⟨(limit_iff_all H hu nu pos).mp,?_⟩
  intro out
  have iso := (isolated_iff H hu nu pos).mp out
  exact ⟨isolated_noninteger H nu pos iso,iso⟩

/-- S4: every wall is a member and a left limit. -/
theorem wall_structure (H : IsGapRule A) {b : Rat} (hb : U A b) :
    U A (b+1) ∧ Limit (U A) (b+1) :=
  ⟨union_add_one H hb,wall_limit H hb⟩

/-- S4 at a positive isolated point, in the terminology of the manuscript. -/
theorem isolated_rule (H : IsGapRule A) {u t d S : Rat} {k : Nat}
    (hu : U A u) (nu : Nu u k) (pos : 0 < u) (iso : ¬ Limit (U A) u)
    (lo : u-bit k+1 < t) (hi : t < u+1)
    (g : ∃ j, Grid j t) (lead : Leading (u+1-t) d S) :
    U A t ↔ U A (u-bit k+1-2*S) :=
  gap_from_isolated H nu ((isolated_iff H hu nu pos).mp iso) lo hi g lead

end ENX.GapRule.Direct
