import Results.Cursor

/-!
# The gap rule

This file connects the gap rule, which is Theorem 1.1 and Definition 3.1 of
*On Fusible Numbers*, with the rest of the development, where the set `M` is
`Pilot.Digit.Model`, defined by the digit test.

* `ENX.GapRule.gap_rule` is Theorem 1.1, stated for the finite-tree set `ENX.F`.
  `gap_rule_exists` supplies the neighbours and the leading bit, and
  `gap_rule_levels` is the assertion about denominators.
* `ENX.GapRule.IsGapRule` states the clauses of Definition 3.1 for a family
  `M k` of subsets of the grids. `ENX.GapRule.M` is the family defined by
  recursion from those clauses. `M_isGapRule` shows that it satisfies them,
  `IsGapRule.unique` that the clauses have only one solution, and
  `M_iff` and `M_eq_fusible` that the solution is the set of fusible numbers.

The definitions in the first section use only rational arithmetic. They do
not mention the digit test.
-/

namespace ENX.GapRule

/-! ## Statements -/

/-- The grid `Γ_k` of nonnegative multiples of `2^(-k)`. -/
def Grid (k : Nat) (t : Rat) : Prop := ∃ n : Nat, t = (n:Rat) / (2:Rat)^k

/-- `ν(t) = k`: the least `k` with `t ∈ Γ_k`. -/
def Nu (t : Rat) (k : Nat) : Prop := Grid k t ∧ ∀ j, Grid j t → k ≤ j

/-- `p` and `a` are the members of `P` nearest to `x` on either side. -/
def Nearest (P : Rat → Prop) (p x a : Rat) : Prop :=
  P p ∧ P a ∧ p < x ∧ x < a ∧
    (∀ c, P c → c < x → c ≤ p) ∧ (∀ c, P c → x < c → a ≤ c)

/-- `D = d + S`, where `d` is the largest power of two not exceeding `D`.
Only powers `d ≤ 1` are considered. In every use below `0 < D < 1`. -/
def Leading (D d S : Rat) : Prop :=
  (∃ j : Nat, d = 1 / (2:Rat)^j) ∧ d ≤ D ∧ D < 2*d ∧ D = d + S

/-- The clauses of Definition 3.1 for a family `M k ⊆ Γ_k`. A point of
`Γ_(k+1)` outside `Γ_k` is decided by (M0), (M1) or (M2). -/
structure IsGapRule (M : Nat → Rat → Prop) : Prop where
  zero : ∀ t, M 0 t ↔ Grid 0 t
  grid : ∀ k t, M k t → Grid k t
  old : ∀ k t, Grid k t → (M (k+1) t ↔ M k t)
  m0 : ∀ k t, Grid (k+1) t → ¬ Grid k t → t < 1 →
    (M (k+1) t ↔ t = 1 - 1 / (2:Rat)^(k+1))
  m1 : ∀ k t, Grid (k+1) t → ¬ Grid k t → 1 < t → M (k+1) (t-1) → M (k+1) t
  m2 : ∀ k t p a d S, Grid (k+1) t → ¬ Grid k t → 1 < t → ¬ M (k+1) (t-1) →
    Nearest (M k) p (t-1) a → Leading (a+1-t) d S →
    (M (k+1) t ↔ M k (p+1-2*S))

/-- The new points of one level in the unit `(n, n+1)`. Here `P` is the
preceding level. For `n = 0` this is (M0). For `n+1` the first alternative
is (M1) and the second is (M2). -/
def unit (P : Rat → Prop) (k : Nat) : Nat → Rat → Prop
  | 0, t => t = 1 - 1 / (2:Rat)^k
  | n+1, t => unit P k n (t-1) ∨
      ∃ p a d S, Nearest P p (t-1) a ∧ Leading (a+1-t) d S ∧ P (p+1-2*S)

/-- The sets `M_k` of Definition 3.1. -/
def M : Nat → Rat → Prop
  | 0, t => Grid 0 t
  | k+1, t => M k t ∨ (Grid (k+1) t ∧ ¬ Grid k t ∧
      ∃ n : Nat, (n:Rat) < t ∧ t < (n:Rat)+1 ∧ unit (M k) (k+1) n t)

/-! ## Grids -/

open Pilot Pilot.Digit

theorem cast_bit (n k : Nat) : (n:Rat) / (2:Rat)^k = ((n:Int):Rat) * bit k := by
  rw [bit_formula, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.intCast_natCast]

theorem grid_iff {k : Nat} {t : Rat} : Grid k t ↔ 0 ≤ t ∧ OnMesh t k := by
  constructor
  · rintro ⟨n,rfl⟩
    rw [cast_bit]
    refine ⟨?_,⟨n,rfl⟩⟩
    have h : (0:Rat) ≤ ((n:Int):Rat) := by
      rw [Rat.intCast_natCast]
      exact Rat.natCast_le_natCast.mpr (Nat.zero_le n)
    exact Rat.mul_nonneg h (Rat.le_of_lt (bit_pos k))
  · rintro ⟨pos,z,rfl⟩
    have hz : 0 ≤ z := by
      apply Classical.byContradiction
      intro neg
      have lt : (z:Rat) < ((0:Int):Rat) := Rat.intCast_lt_intCast.mpr (by omega)
      have := (Rat.mul_lt_mul_right (bit_pos k)).mpr lt
      rw [Rat.intCast_zero, Rat.zero_mul] at this
      grind only
    refine ⟨z.toNat,?_⟩
    rw [cast_bit, Int.toNat_of_nonneg hz]

theorem Grid.mono {k j : Nat} {t : Rat} (h : Grid k t) (le : k ≤ j) : Grid j t :=
  grid_iff.mpr ⟨(grid_iff.mp h).1,(grid_iff.mp h).2.finer le⟩

theorem grid_nat (n k : Nat) : Grid k (n:Rat) := by
  refine grid_iff.mpr ⟨Rat.natCast_le_natCast.mpr (Nat.zero_le n),?_⟩
  simpa [Rat.intCast_natCast] using OnMesh.integer (n:Int) k

theorem grid_sub_one {k : Nat} {t : Rat} (h : Grid k t) (le : 1 ≤ t) : Grid k (t-1) :=
  grid_iff.mpr ⟨by grind only,(grid_iff.mp h).2.sub (OnMesh.one k)⟩

theorem grid_add_one {k : Nat} {t : Rat} (h : Grid k t) : Grid k (t+1) :=
  grid_iff.mpr ⟨by have := (grid_iff.mp h).1; grind only,
    (grid_iff.mp h).2.add (OnMesh.one k)⟩

theorem grid_shift {k : Nat} {t : Rat} (le : 1 ≤ t) : Grid k (t-1) ↔ Grid k t := by
  constructor
  · intro h
    have := grid_add_one h
    rwa [show t-1+1 = t by grind only] at this
  · exact fun h => grid_sub_one h le

theorem floor_nat {t : Rat} (pos : 0 ≤ t) : ∃ n : Nat, (n:Rat) ≤ t ∧ t < (n:Rat)+1 := by
  let n := t.floor.toNat
  have hn : (n : Int) = t.floor := by
    have : (0 : Int) ≤ t.floor := Rat.le_floor_iff.mpr (by simpa using pos)
    exact Int.toNat_of_nonneg this
  refine ⟨n,?_,?_⟩
  · simpa [← hn, Rat.intCast_natCast] using Rat.floor_le t
  · simpa [← hn, Rat.intCast_natCast] using Rat.lt_floor_add_one t

theorem nat_between {n m : Nat} {t : Rat} (a : (n:Rat) < t) (b : t < (n:Rat)+1)
    (c : (m:Rat) < t) (d : t < (m:Rat)+1) : n = m := by
  have h₁ : ¬ n < m := by
    intro lt
    have := Rat.natCast_le_natCast.mpr (show n+1 ≤ m by omega)
    rw [Rat.natCast_add] at this
    grind
  have h₂ : ¬ m < n := by
    intro lt
    have := Rat.natCast_le_natCast.mpr (show m+1 ≤ n by omega)
    rw [Rat.natCast_add] at this
    grind
  omega

/-- A new point of a grid lies strictly inside a unit. -/
theorem new_unit {k : Nat} {t : Rat} (g : Grid (k+1) t) (ng : ¬ Grid k t) :
    ∃ n : Nat, (n:Rat) < t ∧ t < (n:Rat)+1 := by
  obtain ⟨n,lo,hi⟩ := floor_nat (grid_iff.mp g).1
  refine ⟨n,?_,hi⟩
  by_cases e : t = (n:Rat)
  · exact False.elim (ng (e ▸ grid_nat n k))
  · grind only

theorem bit_not_coarser (e : Nat) : ¬ OnMesh (bit (e+1)) e := by
  intro h
  have := h.minimal (bit_pos _)
  have := bit_lt (Nat.lt_succ_self e)
  grind only

/-- A grid point strictly inside a gap of length `2^(-e-1)` whose left end
is a multiple of `2^(-e)` lies on a strictly finer grid. -/
theorem between_mesh {x p : Rat} {e n : Nat} (hp : OnMesh p e) (hx : OnMesh x n)
    (lo : p < x) (hi : x < p + bit (e+1)) : e+1 < n := by
  apply Classical.byContradiction
  intro h
  have m := ((hx.finer (show n ≤ e+1 by omega)).sub (hp.finer (Nat.le_succ e))).minimal
    (by grind only)
  grind only

theorem leastNat (Q : Nat → Prop) (ex : ∃ i, Q i) : ∃ i, Q i ∧ ∀ j, Q j → i ≤ j := by
  obtain ⟨i,hi⟩ := ex
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∃ j, j < i ∧ Q j
    · obtain ⟨j,lt,qj⟩ := h
      exact ih j lt qj
    · refine ⟨i,hi,?_⟩
      intro j qj
      apply Classical.byContradiction
      intro c
      exact h ⟨j,by omega,qj⟩

theorem nu_exists {t : Rat} {k : Nat} (g : Grid k t) : ∃ i, Nu t i ∧ i ≤ k := by
  obtain ⟨i,gi,best⟩ := leastNat (fun i => Grid i t) ⟨k,g⟩
  exact ⟨i,⟨gi,best⟩,best k g⟩

/-! ## Neighbours and leading bits -/

theorem Nearest.unique {P : Rat → Prop} {p q x a b : Rat}
    (h : Nearest P p x a) (g : Nearest P q x b) : p = q ∧ a = b := by
  obtain ⟨hp,ha,px,xa,lo,hi⟩ := h
  obtain ⟨gq,gb,qx,xb,lo',hi'⟩ := g
  exact ⟨Rat.le_antisymm (lo' p hp px) (lo q gq qx),
    Rat.le_antisymm (hi b gb xb) (hi' a ha xa)⟩

theorem Nearest.congr {P Q : Rat → Prop} {p x a : Rat} (same : ∀ t, P t ↔ Q t)
    (h : Nearest P p x a) : Nearest Q p x a := by
  obtain ⟨hp,ha,px,xa,lo,hi⟩ := h
  exact ⟨(same p).mp hp,(same a).mp ha,px,xa,
    fun c qc => lo c ((same c).mpr qc),fun c qc => hi c ((same c).mpr qc)⟩

theorem leading_bit {D d S : Rat} (h : Leading D d S) :
    ∃ j, d = bit j ∧ bit j ≤ D ∧ D < bit j + bit j ∧ D = bit j + S := by
  obtain ⟨⟨j,rfl⟩,le,lt,eq⟩ := h
  rw [← bit_formula] at le lt eq ⊢
  exact ⟨j,rfl,le,by grind only,eq⟩

theorem Leading.unique {D d S e T : Rat} (h : Leading D d S) (g : Leading D e T) :
    d = e ∧ S = T := by
  obtain ⟨i,rfl,a,b,eq⟩ := leading_bit h
  obtain ⟨j,rfl,a',b',eq'⟩ := leading_bit g
  have : i = j := by
    by_cases lt : i < j
    · have := bit_mono (show i+1 ≤ j by omega)
      have := bit_twice i
      grind only
    by_cases gt : j < i
    · have := bit_mono (show j+1 ≤ i by omega)
      have := bit_twice j
      grind only
    omega
  subst this
  exact ⟨rfl,by grind only⟩

theorem leading_exists {D : Rat} (pos : 0 < D) (le : D ≤ 1) : ∃ d S, Leading D d S := by
  obtain ⟨j,_,lo,hi⟩ := band (k := 0) pos (by rw [bit]; exact le)
  by_cases e : D = bit j
  · exact ⟨bit j,0,⟨j,bit_formula j⟩,by grind only,by grind only,by grind only⟩
  · have := bit_twice j
    exact ⟨bit (j+1),D-bit (j+1),⟨j+1,bit_formula _⟩,by grind only,by grind only,
      by grind only⟩

/-! ## The rule in the digit model -/

theorem nearest_succ {p x a : Rat} (out : ¬ Model x) (h : Nearest Model p x a) :
    Succ p a := by
  obtain ⟨hp,ha,px,xa,lo,hi⟩ := h
  refine ⟨ha,hp,by grind only,?_⟩
  intro c mc ca
  by_cases c1 : c < x
  · exact lo c mc c1
  by_cases c2 : x < c
  · have := hi c mc c2
    grind only
  have : c = x := by grind only
  exact False.elim (out (this ▸ mc))

/-- Every nonnegative rational outside the model lies in a gap. -/
theorem nearest_exists {x : Rat} (pos : 0 ≤ x) (out : ¬ Model x) :
    ∃ p a, Nearest Model p x a := by
  obtain ⟨p,mp,le,best⟩ := modelFloor pos
  obtain ⟨a,s⟩ := succ_exists mp
  have px : p < x := by
    by_cases e : p = x
    · exact False.elim (out (e ▸ mp))
    · grind only
  have xa : x < a := by
    apply Classical.byContradiction
    intro h
    have := best a s.1 (by grind only)
    have := s.2.2.1
    grind only
  refine ⟨p,a,mp,s.1,px,xa,fun c mc cx => best c mc (by grind only),?_⟩
  intro c mc xc
  exact s.le mc (by grind only)

/-- The parameters of a gap and of the leading bit of a depth below its
upper wall. The gap has length `2^(-e-1)` and the leading bit is `2^(-j)`. -/
theorem shape {t p a d S : Rat} (out : ¬ Model (t-1))
    (near : Nearest Model p (t-1) a) (lead : Leading (a+1-t) d S) :
    ∃ e j, Gap p e ∧ a = p + bit (e+1) ∧ e+1 < j ∧ d = bit j ∧
      0 ≤ S ∧ S < bit j ∧ t = a+1-bit j-S := by
  obtain ⟨j,rfl,le,lt,eq⟩ := leading_bit lead
  obtain ⟨e,g,ha⟩ := (nearest_succ out near).gap
  obtain ⟨_,_,px,xa,_,_⟩ := near
  refine ⟨e,j,g,ha,?_,rfl,by grind only,by grind only,by grind only⟩
  apply Classical.byContradiction
  intro h
  have := bit_mono (show j ≤ e+1 by omega)
  grind only

/-- The gap rule for the digit model. No assumption on `t` is needed
beyond the existence of the gap around `t-1`. -/
theorem model_rule {t p a d S : Rat} (out : ¬ Model (t-1))
    (near : Nearest Model p (t-1) a) (lead : Leading (a+1-t) d S) :
    Model t ↔ Model (p+1-2*S) := by
  obtain ⟨e,j,g,ha,ej,rfl,S0,Sj,eq⟩ := shape out near lead
  have s := nearest_succ out near
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
  have ax : OnMesh p i := g.2.finer (by omega)
  have ay : OnMesh a i := by
    rw [ha]
    exact ax.add ((OnMesh.bit_self (e+1)).finer (by omega))
  have tw := bit_twice i
  by_cases z : S = 0
  · subst z
    have h₁ := one_bit_below s.1 (ay.finer (Nat.le_succ i))
    have h₂ := model_add_one s.2.1
    rw [show t = a+1-bit (i+1) by grind only, show p+1-2*0 = p+1 by grind only]
    exact iff_of_true h₁ h₂
  · have h := block_test (f := 2*S) s ax ay (by grind only) (by grind only)
    rwa [show a+1-(bit i+2*S)/2 = t by grind] at h

/-- The assertion about denominators, in terms of meshes. -/
theorem model_levels {t p a d S : Rat} {k : Nat} (out : ¬ Model (t-1))
    (near : Nearest Model p (t-1) a) (lead : Leading (a+1-t) d S) (nt : Nu t k) :
    ∃ i j, Nu p i ∧ Nu a j ∧ i < j ∧ j < k ∧ (S ≠ 0 → Nu (p+1-2*S) (k-1)) := by
  obtain ⟨e,j,g,ha,ej,rfl,S0,Sj,eq⟩ := shape out near lead
  have s := nearest_succ out near
  obtain ⟨_,_,px,xa,_,_⟩ := near
  have p0 := nonneg s.2.1
  have a0 := nonneg s.1
  have ma : OnMesh a (e+1) := by
    rw [ha]
    exact (g.2.finer (Nat.le_succ e)).add (OnMesh.bit_self _)
  obtain ⟨i,ni,ie⟩ := nu_exists (grid_iff.mpr ⟨p0,g.2⟩)
  have na : Nu a (e+1) := by
    refine ⟨grid_iff.mpr ⟨a0,ma⟩,?_⟩
    intro n gn
    apply Classical.byContradiction
    intro h
    have m := ((grid_iff.mp gn).2.finer (show n ≤ e by omega)).sub g.2
    rw [show a-p = bit (e+1) by grind only] at m
    exact bit_not_coarser e m
  have mt := (grid_iff.mp nt.1).2
  have ek : e+1 < k := between_mesh g.2 (mt.sub (OnMesh.one k)) px (by grind only)
  refine ⟨i,e+1,ni,na,by omega,ek,?_⟩
  intro Sne
  have wall : ∀ n, j ≤ n → OnMesh (a+1-bit j) n := fun n le =>
    ((ma.finer (by omega)).add (OnMesh.one n)).sub ((OnMesh.bit_self j).finer le)
  have jk : j < k := by
    apply Classical.byContradiction
    intro h
    have m := ((wall j (Nat.le_refl j)).sub (mt.finer (show k ≤ j by omega))).minimal
      (by grind only)
    grind only
  have half := bit_mono (show 1 ≤ j by omega)
  have b1 : bit 1 + bit 1 = 1 := by have := bit_twice 0; rw [bit] at this; exact this
  obtain ⟨c,rfl⟩ : ∃ c, k = c+1 := ⟨k-1,by omega⟩
  have mS : OnMesh S (c+1) := by
    have := (wall (c+1) (by omega)).sub mt
    rwa [show a+1-bit j-t = S by grind only] at this
  have mp : ∀ n, e ≤ n → OnMesh (p+1) n := fun n le => (g.2.finer le).add (OnMesh.one n)
  refine ⟨grid_iff.mpr ⟨by grind only,?_⟩,?_⟩
  · have := (mp c (by omega)).sub mS.twice
    rwa [Nat.add_sub_cancel]
  · intro n gn
    rw [Nat.add_sub_cancel]
    apply Classical.byContradiction
    intro h
    let q := c - 1
    have m2 := (mp q (by omega)).sub ((grid_iff.mp gn).2.finer (show n ≤ q by omega))
    rw [show p+1-(p+1-2*S) = 2*S by grind only] at m2
    have m1 := m2.half
    rw [show 2*S/2 = S by grind] at m1
    have m := (wall (q+1) (by omega)).sub m1
    rw [show a+1-bit j-S = t by grind only] at m
    have := nt.2 (q+1) (grid_iff.mpr ⟨(grid_iff.mp nt.1).1,m⟩)
    omega

/-! ## The family of the digit model satisfies the gap rule -/

/-- The part of the digit model on the grid `Γ_k`. -/
def Level (k : Nat) (t : Rat) : Prop := Model t ∧ Grid k t

/-- At a new point `t` of `Γ_(k+1)` with `t-1` outside the model, the gap
of the model around `t-1` has both ends on the preceding grid. They are
therefore the neighbours of `t-1` on that grid. -/
theorem level_nearest {k : Nat} {t : Rat} (g : Grid (k+1) t) (gt : 1 < t)
    (out : ¬ Model (t-1)) :
    ∃ p a, Nearest Model p (t-1) a ∧ Nearest (Level k) p (t-1) a := by
  obtain ⟨p,a,near⟩ := nearest_exists (by grind only) out
  obtain ⟨e,gap,ha⟩ := (nearest_succ out near).gap
  have s := nearest_succ out near
  obtain ⟨mp,ma,px,xa,lo,hi⟩ := near
  have ek := between_mesh gap.2 ((grid_iff.mp g).2.sub (OnMesh.one _)) px (by grind only)
  have gp : Grid k p := grid_iff.mpr ⟨nonneg mp,gap.2.finer (by omega)⟩
  have ga : Grid k a := grid_iff.mpr ⟨nonneg ma,by
    rw [ha]
    exact (gap.2.finer (by omega)).add ((OnMesh.bit_self (e+1)).finer (by omega))⟩
  exact ⟨p,a,⟨mp,ma,px,xa,lo,hi⟩,⟨mp,gp⟩,⟨ma,ga⟩,px,xa,
    fun c mc => lo c mc.1,fun c mc => hi c mc.1⟩

theorem first_new {k : Nat} {t : Rat} (g : Grid (k+1) t) (ng : ¬ Grid k t) (lt : t < 1) :
    Model t ↔ t = 1 - 1 / (2:Rat)^(k+1) := by
  rw [← bit_formula, first_unit lt]
  constructor
  · rintro ⟨d,rfl⟩
    have m : OnMesh (bit d) (k+1) := by
      have := (OnMesh.one (k+1)).sub (grid_iff.mp g).2
      rwa [show 1-(1-bit d) = bit d by grind only] at this
    have d1 : d ≤ k+1 := by
      apply Classical.byContradiction
      intro h
      have := m.minimal (bit_pos d)
      have := bit_lt (show k+1 < d by omega)
      grind only
    have d2 : ¬ d ≤ k := by
      intro h
      apply ng
      have b := bit_mono (Nat.zero_le d)
      rw [bit] at b
      exact grid_iff.mpr ⟨by grind only,(OnMesh.one k).sub ((OnMesh.bit_self d).finer h)⟩
    rw [show d = k+1 by omega]
  · exact fun h => ⟨k+1,h⟩

theorem level_isGapRule : IsGapRule Level where
  zero := by
    intro t
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨n,rfl⟩ := h
    rw [show (n:Rat) / (2:Rat)^0 = (n:Rat) by rw [Rat.pow_zero]; grind]
    exact integer_model n
  grid := fun _ _ h => h.2
  old := fun k t g => ⟨fun h => ⟨h.1,g⟩,fun h => ⟨h.1,g.mono (Nat.le_succ k)⟩⟩
  m0 := by
    intro k t g ng lt
    rw [← first_new g ng lt]
    exact ⟨And.left,fun h => ⟨h,g⟩⟩
  m1 := by
    intro k t g _ _ h
    have := model_add_one h.1
    rw [show t-1+1 = t by grind only] at this
    exact ⟨this,g⟩
  m2 := by
    intro k t p a d S g ng gt out near lead
    have out' : ¬ Model (t-1) := fun h => out ⟨h,grid_sub_one g (by grind only)⟩
    obtain ⟨p',a',true,grid⟩ := level_nearest g gt out'
    obtain ⟨rfl,rfl⟩ := near.unique grid
    have rule := model_rule out' true lead
    refine ⟨fun h => ⟨rule.mp h.1,?_⟩,fun h => ⟨rule.mpr h.1,g⟩⟩
    obtain ⟨e,j,gap,ha,ej,rfl,S0,Sj,eq⟩ := shape out' true lead
    have gp := (grid_iff.mp near.1.2).2
    have ga := (grid_iff.mp near.2.1.2).2
    have mt := (grid_iff.mp g).2
    have jk : j ≤ k+1 := by
      apply Classical.byContradiction
      intro c
      have D := (((ga.finer (Nat.le_succ k)).add (OnMesh.one _)).sub mt).minimal
        (by grind only)
      have := bit_mono (show k+2 ≤ j by omega)
      have := bit_twice (k+1)
      grind only
    have mS : OnMesh S (k+1) := by
      have := (((ga.finer (Nat.le_succ k)).add (OnMesh.one _)).sub
        ((OnMesh.bit_self j).finer jk)).sub mt
      rwa [show a+1-bit j-t = S by grind only] at this
    have half := bit_mono (show 1 ≤ j by omega)
    have b1 : bit 1 + bit 1 = 1 := by have := bit_twice 0; rw [bit] at this; exact this
    have p0 := nonneg near.1.1
    exact grid_iff.mpr ⟨by grind only,(gp.add (OnMesh.one k)).sub mS.twice⟩

/-! ## Uniqueness -/

/-- The clauses of Definition 3.1 determine the family. This is the
induction on `k`, and for fixed `k` on the unit containing `t`. -/
theorem IsGapRule.level {M : Nat → Rat → Prop} (H : IsGapRule M) (k : Nat) (t : Rat) :
    M k t ↔ Level k t := by
  have L := level_isGapRule
  induction k generalizing t with
  | zero => rw [H.zero, L.zero]
  | succ k ih =>
    by_cases g : Grid (k+1) t
    case neg => exact ⟨fun h => False.elim (g (H.grid _ _ h)),fun h => False.elim (g h.2)⟩
    by_cases old : Grid k t
    · exact (H.old k t old).trans ((ih t).trans (L.old k t old).symm)
    have units : ∀ n : Nat, ∀ t, Grid (k+1) t → ¬ Grid k t → t < (n:Rat)+1 →
        (M (k+1) t ↔ Level (k+1) t) := by
      intro n
      induction n with
      | zero =>
        intro t g ng lt
        have lt : t < 1 := by simpa [Rat.zero_add] using lt
        rw [H.m0 k t g ng lt, L.m0 k t g ng lt]
      | succ n ihn =>
        intro t g ng lt
        by_cases small : t < 1
        · rw [H.m0 k t g ng small, L.m0 k t g ng small]
        have gt : 1 < t := by
          by_cases e : t = 1
          · exact False.elim (ng (e ▸ by simpa using grid_nat 1 k))
          · grind only
        have ng' : ¬ Grid k (t-1) := fun h => ng ((grid_shift (Rat.le_of_lt gt)).mp h)
        have prev := ihn (t-1) (grid_sub_one g (Rat.le_of_lt gt)) ng'
          (by rw [Rat.natCast_add] at lt; grind)
        by_cases m : M (k+1) (t-1)
        · exact iff_of_true (H.m1 k t g ng gt m) (L.m1 k t g ng gt (prev.mp m))
        have out : ¬ Level (k+1) (t-1) := fun h => m (prev.mpr h)
        have out' : ¬ Model (t-1) := fun h => out ⟨h,grid_sub_one g (Rat.le_of_lt gt)⟩
        obtain ⟨p,a,true,near⟩ := level_nearest g gt out'
        obtain ⟨d,S,lead⟩ := leading_exists (D := a+1-t) (by grind only [true.2.2.2.1])
          (by
            obtain ⟨e,_,ha⟩ := (nearest_succ out' true).gap
            have := bit_mono (Nat.zero_le (e+1))
            rw [bit] at this
            grind only [true.2.2.1])
        exact (H.m2 k t p a d S g ng gt m (near.congr fun x => (ih x).symm) lead).trans
          ((ih _).trans (L.m2 k t p a d S g ng gt out near lead).symm)
    obtain ⟨n,_,hi⟩ := floor_nat (grid_iff.mp g).1
    exact units n t g old hi

/-- Definition 3.1 has at most one solution. -/
theorem IsGapRule.unique {M N : Nat → Rat → Prop} (H : IsGapRule M) (G : IsGapRule N)
    (k : Nat) (t : Rat) : M k t ↔ N k t :=
  (H.level k t).trans (G.level k t).symm

/-! ## The recursive definition satisfies the clauses -/

theorem M_grid (k : Nat) (t : Rat) (h : M k t) : Grid k t := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [M] at h
    rcases h with h | h
    · exact (ih h).mono (Nat.le_succ k)
    · exact h.1

theorem M_new {k n : Nat} {t : Rat} (g : Grid (k+1) t) (ng : ¬ Grid k t)
    (lo : (n:Rat) < t) (hi : t < (n:Rat)+1) :
    M (k+1) t ↔ unit (M k) (k+1) n t := by
  rw [M]
  constructor
  · rintro (h | ⟨_,_,m,lo',hi',h⟩)
    · exact False.elim (ng (M_grid k t h))
    · rwa [nat_between lo hi lo' hi']
  · exact fun h => Or.inr ⟨g,ng,n,lo,hi,h⟩

theorem M_isGapRule : IsGapRule M where
  zero := fun _ => Iff.rfl
  grid := M_grid
  old := by
    intro k t g
    rw [M]
    exact ⟨fun h => h.elim id (fun h => False.elim (h.2.1 g)),Or.inl⟩
  m0 := by
    intro k t g ng lt
    have pos : (0:Rat) < t := by
      by_cases e : t = 0
      · exact False.elim (ng (e ▸ by simpa using grid_nat 0 k))
      · have := (grid_iff.mp g).1
        grind only
    rw [M_new (n := 0) g ng (by simpa using pos) (by simpa [Rat.zero_add] using lt), unit]
  m1 := by
    intro k t g ng gt h
    obtain ⟨n,lo,hi⟩ := new_unit g ng
    obtain ⟨c,rfl⟩ : ∃ c, n = c+1 := by
      cases n with
      | zero => exact False.elim (by simp at hi; grind only)
      | succ c => exact ⟨c,rfl⟩
    rw [Rat.natCast_add] at lo hi
    have ng' : ¬ Grid k (t-1) := fun h => ng ((grid_shift (Rat.le_of_lt gt)).mp h)
    have prev := M_new (n := c) (grid_sub_one g (Rat.le_of_lt gt)) ng'
      (by grind) (by grind)
    rw [M_new g ng (by rw [Rat.natCast_add]; exact lo) (by rw [Rat.natCast_add]; exact hi),
      unit]
    exact Or.inl (prev.mp h)
  m2 := by
    intro k t p a d S g ng gt out near lead
    obtain ⟨n,lo,hi⟩ := new_unit g ng
    obtain ⟨c,rfl⟩ : ∃ c, n = c+1 := by
      cases n with
      | zero => exact False.elim (by simp at hi; grind only)
      | succ c => exact ⟨c,rfl⟩
    rw [Rat.natCast_add] at lo hi
    have ng' : ¬ Grid k (t-1) := fun h => ng ((grid_shift (Rat.le_of_lt gt)).mp h)
    have prev := M_new (n := c) (grid_sub_one g (Rat.le_of_lt gt)) ng'
      (by grind) (by grind)
    rw [M_new g ng (by rw [Rat.natCast_add]; exact lo) (by rw [Rat.natCast_add]; exact hi),
      unit]
    constructor
    · rintro (h | ⟨p',a',d',S',near',lead',h⟩)
      · exact False.elim (out (prev.mpr h))
      · obtain ⟨rfl,rfl⟩ := near.unique near'
        obtain ⟨rfl,rfl⟩ := lead.unique lead'
        exact h
    · exact fun h => Or.inr ⟨p,a,d,S,near,lead,h⟩

/-! ## Main theorems -/

theorem fusible_eq_model : F = Model :=
  funext fun x => propext (Scan.model_tree x).symm

/-- Every fusible number lies on some grid. -/
theorem fusible_grid {t : Rat} (h : F t) : ∃ k, Grid k t := by
  rw [fusible_eq_model] at h
  obtain ⟨k,m⟩ := model_dyadic h
  exact ⟨k,grid_iff.mpr ⟨nonneg h,m⟩⟩

/-- **Theorem 1.1 (gap rule).** Let `t-1` be outside `F`, with nearest
fusible numbers `p < t-1 < a`, and let `a+1-t = d+S` with leading bit `d`.
Then `t` is fusible exactly when `p+1-2S` is. -/
theorem gap_rule {t p a d S : Rat} (out : ¬ F (t-1))
    (near : Nearest F p (t-1) a) (lead : Leading (a+1-t) d S) :
    F t ↔ F (p+1-2*S) := by
  rw [fusible_eq_model] at out near ⊢
  exact model_rule out near lead

/-- The data of Theorem 1.1 exist for every `t > 1` with `t-1` outside `F`,
and they are unique by `Nearest.unique` and `Leading.unique`. -/
theorem gap_rule_exists {t : Rat} (gt : 1 < t) (out : ¬ F (t-1)) :
    ∃ p a d S, Nearest F p (t-1) a ∧ Leading (a+1-t) d S := by
  rw [fusible_eq_model] at out ⊢
  obtain ⟨p,a,near⟩ := nearest_exists (by grind only) out
  obtain ⟨e,_,ha⟩ := (nearest_succ out near).gap
  have := bit_mono (Nat.zero_le (e+1))
  rw [bit] at this
  obtain ⟨d,S,lead⟩ := leading_exists (D := a+1-t) (by grind only [near.2.2.2.1])
    (by grind only [near.2.2.1])
  exact ⟨p,a,d,S,near,lead⟩

/-- **Theorem 1.1, the denominators.** If `ν(t) = k`, then
`ν(p) < ν(a) < k`, and `ν(p+1-2S) = k-1` when `S ≠ 0`. -/
theorem gap_rule_levels {t p a d S : Rat} {k : Nat} (out : ¬ F (t-1))
    (near : Nearest F p (t-1) a) (lead : Leading (a+1-t) d S) (nt : Nu t k) :
    ∃ i j, Nu p i ∧ Nu a j ∧ i < j ∧ j < k ∧ (S ≠ 0 → Nu (p+1-2*S) (k-1)) := by
  rw [fusible_eq_model] at out near
  exact model_levels out near lead nt

/-- The fusible numbers on the grids satisfy the clauses of Definition 3.1. -/
theorem fusible_isGapRule : IsGapRule (fun k t => F t ∧ Grid k t) := by
  rw [fusible_eq_model]
  exact level_isGapRule

/-- Any family satisfying Definition 3.1 consists of the fusible numbers
on each grid. -/
theorem IsGapRule.fusible {N : Nat → Rat → Prop} (H : IsGapRule N) (k : Nat) (t : Rat) :
    N k t ↔ F t ∧ Grid k t := by
  rw [fusible_eq_model]
  exact H.level k t

/-- `M_k = F ∩ Γ_k` for the sets of Definition 3.1. -/
theorem M_iff (k : Nat) (t : Rat) : M k t ↔ F t ∧ Grid k t :=
  M_isGapRule.fusible k t

/-- **Theorem 10.1.** The set `M = ⋃ M_k` defined by the gap rule is the
set of fusible numbers. -/
theorem M_eq_fusible (t : Rat) : (∃ k, M k t) ↔ F t := by
  constructor
  · rintro ⟨k,h⟩
    exact ((M_iff k t).mp h).1
  · intro h
    obtain ⟨k,g⟩ := fusible_grid h
    exact ⟨k,(M_iff k t).mpr ⟨h,g⟩⟩

/-- **Proposition 4.1 as a link.** The set defined by the gap rule is the
set `Pilot.Digit.Model` defined by the digit test. -/
theorem M_eq_model (t : Rat) : (∃ k, M k t) ↔ Model t := by
  rw [M_eq_fusible, fusible_eq_model]

/-! ## The examples of the introduction -/

theorem example_data :
    Nearest F 0 (9/8-1) (1/2) ∧ Leading (1/2+1-9/8) (1/4) (1/8) ∧
    Nearest F 0 (17/16-1) (1/2) ∧ Leading (1/2+1-17/16) (1/4) (3/16) := by
  rw [fusible_eq_model]
  have b1 : bit 1 = 1/2 := by rw [bit,bit]
  have half : Model (1/2) := by
    have := one_bit_model 0 1
    rwa [b1, show ((0:Nat):Rat)+1-1/2 = 1/2 by grind] at this
  have low : ∀ c, Model c → c < 1/2 → c ≤ 0 := by
    intro c mc lt
    obtain ⟨d,rfl⟩ := (first_unit (by grind)).mp mc
    cases d with
    | zero => rw [bit]; grind
    | succ d =>
      have := bit_mono (show 1 ≤ d+1 by omega)
      rw [b1] at this
      grind only
  have high : ∀ c, Model c → 0 < c → 1/2 ≤ c := by
    intro c mc pos
    apply Classical.byContradiction
    intro h
    have := low c mc (by grind)
    grind
  have lead : ∀ S : Rat, 0 ≤ S → S < 1/4 → Leading (1/4+S) (1/4) S :=
    fun S _ _ => ⟨⟨2,by grind⟩,by grind,by grind,rfl⟩
  refine ⟨⟨zero_model,half,by grind,by grind,fun c mc lt => low c mc (by grind),
      fun c mc lt => high c mc (by grind)⟩,?_,
    ⟨zero_model,half,by grind,by grind,fun c mc lt => low c mc (by grind),
      fun c mc lt => high c mc (by grind)⟩,?_⟩
  · have := lead (1/8) (by grind) (by grind)
    rwa [show (1:Rat)/4+1/8 = 1/2+1-9/8 by grind] at this
  · have := lead (3/16) (by grind) (by grind)
    rwa [show (1:Rat)/4+3/16 = 1/2+1-17/16 by grind] at this

/-- The rule sends `9/8` to `3/4`, which is fusible. -/
theorem nine_eighths : F (9/8) ∧ M 3 (9/8) := by
  have m : Model (9/8-1) → False := by
    intro h
    obtain ⟨d,e⟩ := (first_unit (by grind)).mp h
    cases d with
    | zero => rw [bit] at e; grind
    | succ d =>
      have := bit_mono (show 1 ≤ d+1 by omega)
      rw [show bit 1 = 1/2 by rw [bit,bit]] at this
      grind
  have rule := gap_rule (by rw [fusible_eq_model]; exact m) example_data.1 example_data.2.1
  have f : F (9/8) := by
    rw [rule, fusible_eq_model, show (0:Rat)+1-2*(1/8) = 1-bit 2 by rw [bit,bit,bit]; grind]
    exact (first_unit (by have := bit_pos 2; grind)).mpr ⟨2,rfl⟩
  exact ⟨f,(M_iff 3 _).mpr ⟨f,9,by grind⟩⟩

/-- The rule sends `17/16` to `5/8`, which is not fusible. -/
theorem seventeen_sixteenths : ¬ F (17/16) ∧ ∀ k, ¬ M k (17/16) := by
  have m : ∀ x : Rat, 0 < x → x < 1 → (∀ d, x ≠ 1 - bit d) → ¬ Model x :=
    fun x _ lt ne h => by
      obtain ⟨d,e⟩ := (first_unit lt).mp h
      exact ne d e
  have gaps : ∀ d, bit d = 1 ∨ bit d = 1/2 ∨ bit d = 1/4 ∨ bit d ≤ 1/8 := by
    intro d
    have b1 : bit 1 = 1/2 := by rw [bit,bit]
    have b2 : bit 2 = 1/4 := by rw [bit,b1]; grind
    have b3 : bit 3 = 1/8 := by rw [bit,b2]; grind
    by_cases h : 3 ≤ d
    · have := bit_mono h; grind
    · have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl b1)
      · exact .inr (.inr (.inl b2))
  have o₁ : ¬ Model (17/16-1) := m _ (by grind) (by grind) (fun d => by
    have := gaps d; have := bit_pos d; grind)
  have o₂ : ¬ Model (0+1-2*(3/16)) := m _ (by grind) (by grind) (fun d => by
    have := gaps d; have := bit_pos d; grind)
  have rule := gap_rule (by rw [fusible_eq_model]; exact o₁)
    example_data.2.2.1 example_data.2.2.2
  have f : ¬ F (17/16) := by
    rw [rule, fusible_eq_model]
    exact o₂
  exact ⟨f,fun k h => f ((M_iff k _).mp h).1⟩

end ENX.GapRule
