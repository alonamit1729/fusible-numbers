import Results.GapRuleDirect

/-! Direct corollaries of Section 3, under IsGapRule alone.
The exponent k in Step t k encodes m(t) = bit (k+1).
No model identification or model-specific successor/rounding result is used. -/

namespace ENX.GapRule.Direct.Corollaries
open Pilot.Digit (bit bit_pos bit_mono bit_twice bit_lt fine_bit OnMesh Limit)
variable {A : Nat → Rat → Prop}

theorem gap_not_limit {p a : Rat} (g : Gap A p a) : ¬ Limit (U A) a := by
  intro lim
  obtain ⟨x,hx,px,xa⟩ := lim p g.2.2.1
  exact g.2.2.2 x px xa hx

theorem gap_min {p a x : Rat} (g : Gap A p a) (hx : U A x) (lt : p < x) :
    a ≤ x := by
  by_cases le : a ≤ x
  · exact le
  · exact False.elim (g.2.2.2 x lt (by grind only) hx)

theorem gap_left_unique {p q a : Rat} (g : Gap A p a) (h : Gap A q a) :
    p = q := by
  by_cases pq : p < q
  · exact False.elim (g.2.2.2 q pq h.2.2.1 h.1)
  by_cases qp : q < p
  · exact False.elim (h.2.2.2 p qp g.2.2.1 g.1)
  grind only

theorem gap_right_unique {p a b : Rat} (g : Gap A p a) (h : Gap A p b) :
    a = b :=
  Rat.le_antisymm (gap_min g h.2.1 h.2.2.1) (gap_min h g.2.1 g.2.2.1)

/-- Every rational left limit is in the union. The nonnegative hypothesis
needed by outside_gap follows from the existence of a point below it. -/
theorem limit_mem (H : IsGapRule A) {u : Rat} (lim : Limit (U A) u) :
    U A u := by
  obtain ⟨x,hx,_,xu⟩ := lim (u-1) (by grind only)
  have nx := union_nonneg H hx
  by_cases mem : U A u
  · exact mem
  obtain ⟨p,a,g,pu,ua⟩ := outside_gap H (by grind only) mem
  obtain ⟨y,hy,py,yu⟩ := lim p pu
  exact False.elim (g.2.2.2 y py (by grind only) hy)

/-- Strict successors on all rational inputs, including nonmembers. -/
def StrictAbove (A : Nat → Rat → Prop) (t s : Rat) : Prop :=
  U A s ∧ t < s ∧ ∀ z, U A z → t < z → s ≤ z

theorem strict_above_exists (H : IsGapRule A) (t : Rat) :
    ∃ s, StrictAbove A t s := by
  apply ordered_union H (fun s => t < s)
  by_cases pos : 0 ≤ t
  · obtain ⟨n,_,hi⟩ := floor_nat pos
    refine ⟨((n+1:Nat):Rat),⟨0,nat_mem H 0 (n+1)⟩,?_⟩
    rw [Rat.natCast_add]
    simpa using hi
  · exact ⟨0,⟨0,by simpa using nat_mem H 0 0⟩,by grind only⟩

noncomputable def successor (H : IsGapRule A) (t : Rat) : Rat :=
  Classical.choose (strict_above_exists H t)

theorem successor_spec (H : IsGapRule A) (t : Rat) :
    StrictAbove A t (successor H t) :=
  Classical.choose_spec (strict_above_exists H t)

theorem successor_gap (H : IsGapRule A) {t : Rat} (ht : U A t) :
    Gap A t (successor H t) := by
  have s := successor_spec H t
  refine ⟨ht,s.1,s.2.1,?_⟩
  intro z tz zs hz
  have := s.2.2 z hz tz
  grind only

/-- A gap determines the actual strict successor. -/
theorem successor_eq (H : IsGapRule A) {t s : Rat} (g : Gap A t s) :
    successor H t = s := gap_right_unique (successor_gap H g.1) g

/-- At a point of exact positive mesh level, the two adjacent coarser
grid points are obtained by subtracting and adding its least bit. -/
theorem coarse_neighbors {t : Rat} {k : Nat} (nu : Nu t (k+1)) :
    Grid k (t-bit (k+1)) ∧ Grid k (t+bit (k+1)) := by
  have hm := mesh_sub_coarse (grid_iff.mp nu.1).2 (nu_not_mesh nu)
  have pos := (grid_iff.mp nu.1).1
  have nz : 0 < t := by
    by_cases eq : t = 0
    · have gz : Grid k t := eq.symm ▸ (by simpa using grid_nat 0 k)
      have := nu.2 k gz
      omega
    · grind only
  have lower := (grid_iff.mp nu.1).2.minimal nz
  refine ⟨grid_iff.mpr ⟨by grind only,hm⟩,grid_iff.mpr ⟨?_,?_⟩⟩
  · have := bit_pos (k+1)
    grind only
  · have hh := hm.add (OnMesh.bit_self k)
    rw [show t-bit (k+1)+bit k = t+bit (k+1) by
      have := bit_twice k
      grind only] at hh
    exact hh

/-- Every gap has width bit (k+1), right endpoint of exact level k+1,
and left endpoint on the twice-as-coarse grid. -/
theorem gap_shape (H : IsGapRule A) {p a : Rat} (g : Gap A p a) :
    ∃ k, Grid k p ∧ Nu a (k+1) ∧ a = p+bit (k+1) ∧
      Gap A a (a+bit (k+2)) := by
  have pos : 0 < a := by
    have := union_nonneg H g.1
    have := g.2.2.1
    grind only
  obtain ⟨j,gj⟩ := dyadic_mem H g.2.1
  obtain ⟨i,nu,_⟩ := nu_exists gj
  obtain ⟨ip,iso⟩ := (structure_local H g.2.1 nu pos).2 (gap_not_limit g)
  cases i with
  | zero => omega
  | succ k =>
    have eq := gap_left_unique g iso.1
    refine ⟨k,?_,nu,by grind only,iso.2⟩
    rw [eq]
    exact (coarse_neighbors nu).1

/-- The local gap exponent, encoded one less than the width exponent. -/
def Step (A : Nat → Rat → Prop) (t : Rat) (k : Nat) : Prop :=
  Grid k t ∧ Gap A t (t+bit (k+1))

theorem step_exists (H : IsGapRule A) {t : Rat} (ht : U A t) :
    ∃ k, Step A t k := by
  have g := successor_gap H ht
  obtain ⟨k,gt,_,eq,_⟩ := gap_shape H g
  exact ⟨k,gt,eq ▸ g⟩

theorem step_unique {t : Rat} {k l : Nat} (g : Step A t k) (h : Step A t l) :
    k = l := by
  have e := gap_right_unique g.2 h.2
  by_cases kl : k < l
  · have := bit_lt (show k+1 < l+1 by omega)
    grind only
  by_cases lk : l < k
  · have := bit_lt (show l+1 < k+1 by omega)
    grind only
  omega

theorem step_nu (H : IsGapRule A) {t : Rat} {k : Nat} (g : Step A t k) :
    Nu (t+bit (k+1)) (k+1) := by
  obtain ⟨l,gt,nu,eq,_⟩ := gap_shape H g.2
  have e : k = l := step_unique g ⟨gt,eq ▸ g.2⟩
  subst l
  exact nu

theorem step_alignment {t : Rat} {k i : Nat} (g : Step A t k) (nu : Nu t i) :
    bit k ≤ bit i := bit_mono (nu.2 k g.1)

theorem step_halve (H : IsGapRule A) {t : Rat} {k : Nat} (g : Step A t k) :
    Step A (t+bit (k+1)) (k+1) := by
  have nu := step_nu H g
  have pos : 0 < t+bit (k+1) := by
    have := union_nonneg H g.2.1
    have := bit_pos (k+1)
    grind only
  have iso := (structure_local H g.2.2.1 nu pos).2 (gap_not_limit g.2)
  exact ⟨nu.1,iso.2.2⟩

/-- Chain starting at t, with initial gap bit (k+1). -/
def chain (t : Rat) (k j : Nat) : Rat := t+bit k-bit (k+j)

theorem chain_zero (t : Rat) (k : Nat) : chain t k 0 = t := by
  unfold chain
  grind only

theorem chain_succ (t : Rat) (k j : Nat) :
    chain t k (j+1) = chain t k j+bit (k+j+1) := by
  unfold chain
  rw [← Nat.add_assoc]
  have := bit_twice (k+j)
  grind only

theorem chain_step (H : IsGapRule A) {t : Rat} {k : Nat} (g : Step A t k) (j : Nat) :
    Step A (chain t k j) (k+j) := by
  induction j with
  | zero => rw [chain_zero]; exact g
  | succ j ih => rw [chain_succ,← Nat.add_assoc]; exact step_halve H ih

theorem chain_gap (H : IsGapRule A) {t : Rat} {k : Nat} (g : Step A t k) (j : Nat) :
    Gap A (chain t k j) (chain t k (j+1)) := by
  rw [chain_succ]
  exact (chain_step H g j).2

noncomputable def succIter (H : IsGapRule A) (t : Rat) : Nat → Rat
  | 0 => t
  | n+1 => successor H (succIter H t n)

theorem succIter_eq (H : IsGapRule A) {t : Rat} {k : Nat} (g : Step A t k) (j : Nat) :
    succIter H t j = chain t k j := by
  induction j with
  | zero => rw [succIter,chain_zero]
  | succ j ih =>
    rw [succIter,ih]
    exact successor_eq H (chain_gap H g j)

theorem chain_cofinal (H : IsGapRule A) {t x : Rat} {k : Nat} (g : Step A t k)
    (lt : x < t+bit k) :
    ∃ j, x < chain t k j ∧ chain t k j < t+bit k ∧ U A (chain t k j) := by
  obtain ⟨d,_,sm⟩ := fine_bit (ε := t+bit k-x) (by grind only) k
  have := bit_mono (show d ≤ k+d by omega)
  have := bit_pos (k+d)
  exact ⟨d,by unfold chain; grind only,by unfold chain; grind only,(chain_step H g d).2.1⟩

theorem chain_limit (H : IsGapRule A) {t : Rat} {k : Nat} (g : Step A t k) :
    Limit (U A) (t+bit k) := by
  intro x lt
  obtain ⟨j,hx,hi,mem⟩ := chain_cofinal H g lt
  exact ⟨_,mem,hx,hi⟩

theorem chain_cap_mem (H : IsGapRule A) {t : Rat} {k : Nat} (g : Step A t k) :
    U A (t+bit k) := limit_mem H (chain_limit H g)

theorem chain_exhaust (H : IsGapRule A) {t y : Rat} {k : Nat} (g : Step A t k)
    (hy : U A y) (lo : t ≤ y) (hi : y < t+bit k) :
    ∃ j, y = chain t k j := by
  obtain ⟨j,gt,_,_⟩ := chain_cofinal H g hi
  apply Classical.byContradiction
  intro no
  have before : ∀ i, chain t k i < y := by
    intro i
    have ne : y ≠ chain t k i := fun e => no ⟨i,e⟩
    induction i with
    | zero => rw [chain_zero] at ne ⊢; grind only
    | succ i ih =>
      have ni : y ≠ chain t k i := fun e => no ⟨i,e⟩
      have le := gap_min (chain_gap H g i) hy (ih ni)
      grind only
  have := before j
  grind only

theorem least_limit (H : IsGapRule A) {t : Rat} {k : Nat} (g : Step A t k) :
    t < t+bit k ∧ U A (t+bit k) ∧ Limit (U A) (t+bit k) ∧
      ∀ y, t < y → U A y → Limit (U A) y → t+bit k ≤ y := by
  refine ⟨by have := bit_pos k; grind only,chain_cap_mem H g,chain_limit H g,?_⟩
  intro y ty hy lim
  by_cases le : t+bit k ≤ y
  · exact le
  obtain ⟨j,eq⟩ := chain_exhaust H g hy (by grind only) (by grind only)
  cases j with
  | zero => rw [chain_zero] at eq; grind only
  | succ j =>
    rw [eq] at lim
    exact False.elim (gap_not_limit (chain_gap H g j) lim)

/-- Exact description of the open successor block (no endpoint included). -/
theorem chain_interval_iff (H : IsGapRule A) {t y : Rat} {k : Nat} (g : Step A t k) :
    (U A y ∧ t < y ∧ y < t+bit k) ↔ ∃ j, 0 < j ∧ y = succIter H t j := by
  constructor
  · rintro ⟨hy,lo,hi⟩
    obtain ⟨j,eq⟩ := chain_exhaust H g hy (by grind only) hi
    refine ⟨j,?_,by rw [succIter_eq H g]; exact eq⟩
    cases j with
    | zero => rw [chain_zero] at eq; grind only
    | succ j => omega
  · rintro ⟨j,jp,eq⟩
    rw [succIter_eq H g] at eq
    rw [eq]
    refine ⟨(chain_step H g j).2.1,?_,?_⟩
    · have := bit_lt (show k < k+j by omega)
      unfold chain
      grind only
    · have := bit_pos (k+j)
      unfold chain
      grind only

/-- Corollary 3.7: no member lies within one mesh step of a missing
nonnegative grid point. -/
theorem round_near (H : IsGapRule A) {t r : Rat} {d : Nat} (ht : U A t) (gr : Grid d r)
    (lo : r-bit d < t) (hi : t < r+bit d) : U A r := by
  by_cases mem : U A r
  · exact mem
  obtain ⟨p,a,g,pr,ra⟩ := outside_gap H (grid_iff.mp gr).1 mem
  obtain ⟨k,gp,nu,eq,_⟩ := gap_shape H g
  have rm := (grid_iff.mp gr).2
  have pm := (grid_iff.mp gp).2
  have kd : k+1 < d := by
    by_cases le : d ≤ k+1
    · have z := ((rm.finer le).sub (pm.finer (Nat.le_succ k))).minimal (by grind only)
      grind only
    · omega
  have pm' := pm.finer (show k ≤ d by omega)
  have am := (grid_iff.mp nu.1).2.finer (show k+1 ≤ d by omega)
  have dp := (rm.sub pm').minimal (by grind only)
  have da := (am.sub rm).minimal (by grind only)
  exact False.elim (g.2.2.2 t (by grind only) (by grind only) ht)

theorem round_up_limit (H : IsGapRule A) {t r : Rat} {d : Nat} (ht : U A t) (gr : Grid d r)
    (lo : r-bit d < t) (lt : t < r) : U A r ∧ Limit (U A) r := by
  have := bit_pos d
  have mem := round_near H ht gr lo (by grind only)
  refine ⟨mem,?_⟩
  apply Classical.byContradiction
  intro nlim
  obtain ⟨i,nu,id⟩ := nu_exists gr
  have pos : 0 < r := by have := union_nonneg H ht; grind only
  have iso := (structure_local H mem nu pos).2 nlim
  have := bit_mono id
  exact iso.2.1.2.2.2 t (by grind only) lt ht

/-- Any lower grid rounding is a member, including an unchanged rounding. -/
theorem round_down_mem (H : IsGapRule A) {t r : Rat} {d : Nat}
    (ht : U A t) (gr : Grid d r) (lo : r ≤ t) (hi : t < r+bit d) : U A r := by
  have := bit_pos d
  exact round_near H ht gr (by grind only) hi

/-- Any upper grid rounding is a member; a changed upper rounding is a limit. -/
theorem round_up_mem (H : IsGapRule A) {t r : Rat} {d : Nat}
    (ht : U A t) (gr : Grid d r) (lo : r-bit d < t) (hi : t ≤ r) :
    U A r ∧ (t < r → Limit (U A) r) := by
  have := bit_pos d
  exact ⟨round_near H ht gr lo (by grind only),fun lt => (round_up_limit H ht gr lo lt).2⟩

/-- Existence of both rounded values, with the strict upper-round limit property. -/
theorem mesh_rounding (H : IsGapRule A) {t : Rat} (ht : U A t) (d : Nat) :
    ∃ a b, Grid d a ∧ Grid d b ∧ U A a ∧ U A b ∧
      a ≤ t ∧ t < a+bit d ∧ b-bit d < t ∧ t ≤ b ∧
      (t < b → Limit (U A) b) := by
  let z := (t / bit d).floor
  let a := (z:Rat)*bit d
  have am : OnMesh a d := ⟨z,rfl⟩
  have pos := bit_pos d
  have le : a ≤ t := by
    have h := Rat.floor_le (t / bit d)
    apply Classical.byContradiction
    intro n
    have l : t / bit d < (z:Rat) := (Rat.div_lt_iff pos).mpr (Rat.not_le.mp n)
    exact Rat.not_le.mpr l h
  have hi : t < a+bit d := by
    have l := (Rat.div_lt_iff pos).mp (Rat.lt_floor_add_one (t / bit d))
    rw [Rat.intCast_add,Rat.intCast_one,Rat.add_mul,Rat.one_mul] at l
    exact l
  have na : 0 ≤ a := by
    have := union_nonneg H ht
    by_cases h : a < 0
    · have ax : OnMesh 0 d := OnMesh.integer 0 d
      have := (ax.sub am).minimal (by grind only)
      grind only
    · grind only
  have ga := grid_iff.mpr ⟨na,am⟩
  have ma := round_near H ht ga (by grind only) hi
  by_cases eq : a = t
  · exact ⟨a,a,ga,ga,ma,ma,le,hi,by grind only,by grind only,by grind only⟩
  have gb : Grid d (a+bit d) := grid_iff.mpr ⟨by grind only,am.add (OnMesh.bit_self d)⟩
  have low : a+bit d-bit d < t := by grind only
  have up := round_up_limit H ht gb low hi
  exact ⟨a,a+bit d,ga,gb,ma,up.1,le,hi,low,by grind only,fun _ => up.2⟩

/-- Membership characterization following Corollary 3.7:
a dyadic noninteger is in U iff its next coarser rounding is a left limit. -/
theorem mem_iff_round_limit (H : IsGapRule A) {t : Rat} {k : Nat} (nu : Nu t (k+1)) :
    U A t ↔ Limit (U A) (t+bit (k+1)) := by
  have gr := (coarse_neighbors nu).2
  have pos := bit_pos (k+1)
  have twice := bit_twice k
  constructor
  · intro ht
    exact (round_up_limit H ht gr (by grind only) (by grind only)).2
  · intro lim
    have mem := limit_mem H lim
    obtain ⟨i,ni,ik⟩ := nu_exists gr
    have rp : 0 < t+bit (k+1) := by have := (grid_iff.mp nu.1).1; grind only
    have h := (structure_local H mem ni rp).1 lim (k+1) (by omega)
    rwa [show t+bit (k+1)-bit (k+1) = t by grind only] at h

/-- Geometric form, including j=0. -/
theorem bit_add_div (k j : Nat) :
    bit (k+j) = bit k / (2:Rat)^j := by
  induction j with
  | zero => rw [Nat.add_zero,Rat.pow_zero]; grind
  | succ j ih =>
    rw [← Nat.add_assoc k j 1,bit,ih,Rat.pow_succ]
    grind

/-- Actual first-gap width, involving no choice of a mesh exponent. -/
noncomputable def width (H : IsGapRule A) (t : Rat) : Rat := successor H t-t

theorem width_eq (H : IsGapRule A) {t : Rat} {k : Nat} (g : Step A t k) :
    width H t = bit (k+1) := by
  unfold width
  rw [successor_eq H g.2]
  grind only

/-- The manuscript's formula s^[j](t)=t+2m-(2m)/2^j, for every j≥0. -/
theorem successor_iteration_formula (H : IsGapRule A) {t : Rat} (ht : U A t) (j : Nat) :
    succIter H t j = t+2*width H t-(2*width H t)/(2:Rat)^j := by
  obtain ⟨k,g⟩ := step_exists H ht
  rw [succIter_eq H g, width_eq H g]
  unfold chain
  rw [bit_add_div]
  have eq : bit k = 2*bit (k+1) := by
    have := bit_twice k
    grind only
  rw [eq]

/-- Corollary 3.6, with m(t) the actual gap width and Nu the exact
nonnegative dyadic exponent. The least limit is strictly above t. -/
theorem gaps_corollary (H : IsGapRule A) {t : Rat} {i : Nat} (ht : U A t) (nu : Nu t i) :
    (∃ k, Nu (successor H t) (k+1) ∧ width H t = bit (k+1)) ∧
    2*width H t ≤ bit i ∧
    (∀ j, succIter H t j = t+2*width H t-(2*width H t)/(2:Rat)^j) ∧
    (∀ y, (U A y ∧ t < y ∧ y < t+2*width H t) ↔
      ∃ j, 0 < j ∧ y = succIter H t j) ∧
    t < t+2*width H t ∧ U A (t+2*width H t) ∧ Limit (U A) (t+2*width H t) ∧
    (∀ y, t < y → U A y → Limit (U A) y → t+2*width H t ≤ y) := by
  obtain ⟨k,g⟩ := step_exists H ht
  have ws := width_eq H g
  have eq : 2*width H t = bit k := by
    rw [ws]
    have := bit_twice k
    grind only
  refine ⟨⟨k,?_,ws⟩,?_,successor_iteration_formula H ht,?_,?_⟩
  · rw [successor_eq H g.2]
    exact step_nu H g
  · rw [eq]
    exact step_alignment g nu
  · intro y
    rw [eq]
    exact chain_interval_iff H g
  · rw [eq]
    exact least_limit H g

/-- A member either is a nonnegative integer or lies one admissible
power below a positive left limit. The converse is (S3). -/
theorem member_classification (H : IsGapRule A) {t : Rat} :
    U A t ↔ Grid 0 t ∨
      ∃ u i j, U A u ∧ Nu u i ∧ Limit (U A) u ∧ i ≤ j ∧ t = u-bit j := by
  constructor
  · intro ht
    obtain ⟨d,gd⟩ := dyadic_mem H ht
    obtain ⟨k,nu,_⟩ := nu_exists gd
    cases k with
    | zero => exact Or.inl nu.1
    | succ k =>
      have lim := (mem_iff_round_limit H nu).mp ht
      have gu := (coarse_neighbors nu).2
      obtain ⟨i,ni,ik⟩ := nu_exists gu
      exact Or.inr ⟨t+bit (k+1),i,k+1,limit_mem H lim,ni,lim,by omega,by grind only⟩
  · rintro (g | ⟨u,i,j,hu,nu,lim,ij,eq⟩)
    · exact ⟨0,(H.zero t).mpr g⟩
    · obtain ⟨x,hx,_,xu⟩ := lim (u-1) (by grind only)
      have pos : 0 < u := by have := union_nonneg H hx; grind only
      rw [eq]
      exact (structure_local H hu nu pos).1 lim j ij

end ENX.GapRule.Direct.Corollaries
