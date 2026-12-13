import Results.Records

namespace ENX.Scan
open Pilot Pilot.Digit

def meets (strict : Bool) (t x : Rat) : Prop := if strict then t < x else t ≤ x
instance (s : Bool) (t x : Rat) : Decidable (meets s t x) := by
  unfold meets
  split <;> infer_instance

def step (s : Bool) (t : Rat) (r : R) (j : Nat) : R :=
  if meets s t (r.x-bit j) then (append r.top r j).getD r else r

def scan (s : Bool) (t : Rat) (n : Nat) : Nat → R
  | 0 => R.whole (n+1)
  | k+1 => step s t (scan s t n k) (k+1)

structure Window (s : Bool) (t : Rat) (k : Nat) (r : R) : Prop where
  good : Good r
  pos : 0 < r.top
  last : r.last ≤ k
  upper : meets s t r.x
  lower : ¬ meets s t (r.x-bit (if r.state.isSome then k else r.last))

variable {s : Bool} {t y : Rat} {n k : Nat} {r : R}

theorem Window.advance (w : Window s t k r) :
    Window s t (k+1) (step s t r (k+1)) ∧ (step s t r (k+1)).top ≤ r.top := by
  obtain ⟨g,h,l,hi,lo⟩ := w
  by_cases ex : r.state = none
  · have a : append r.top r (k+1) = none := by
      cases r.top <;> simp [append,ex]
    have e : step s t r (k+1) = r := by simp [step,a]
    rw [e]
    exact ⟨⟨g,h,by omega,hi,by simpa [ex] using lo⟩,Nat.le_refl _⟩
  obtain ⟨b,e,⟨gb,bt,bx⟩,bj⟩ := append_ok r.top r (k+1) g h (Nat.le_refl _) (by omega) ex
  have p : 0 < b.top := by
    cases b with
    | zero => change 0 = r.x-bit (k+1) at bx
              have i := g.info h
              have := ((i.mesh k).mpr l).minimal i.pos
              have := bit_lt (Nat.lt_succ_self k)
              grind only
    | node => exact Nat.succ_pos _
  have z : r.state.isSome = true := Option.isSome_iff_ne_none.mpr ex
  rw [z,ite_eq_left rfl] at lo
  rw [step,e]
  split
  next ok =>
    change Window s t (k+1) b ∧ b.top ≤ r.top
    refine ⟨⟨gb,p,by omega,by rwa [bx],?_⟩,bt⟩
    rw [bj,ite_self,bx,show r.x-bit (k+1)-bit (k+1)=r.x-bit k by
      have := bit_twice k; grind only]
    exact lo
  next bad => exact ⟨⟨g,h,by omega,hi,by rwa [z,ite_eq_left rfl]⟩,Nat.le_refl _⟩

theorem scan_ok (lo : ¬ meets s t (n:Rat)) (hi : meets s t ((n:Rat)+1)) (k : Nat) :
    Window s t k (scan s t n k) ∧ (scan s t n k).top ≤ n+1 := by
  induction k with
  | zero =>
    obtain ⟨g,x,top,l⟩ := whole_ok (n+1)
    rw [scan]
    refine ⟨⟨g,by omega,by omega,by simpa [x] using hi,?_⟩,by omega⟩
    rw [x,l,ite_self,bit]
    simp; rwa [show (n:Rat)+1-1=n by grind]
  | succ k ih =>
    obtain ⟨w,u⟩ := ih.1.advance
    exact ⟨w,Nat.le_trans u ih.2⟩

def Best (s : Bool) (t x : Rat) : Prop :=
  Model x ∧ meets s t x ∧ ∀ z, Model z → meets s t z → x ≤ z

theorem Window.exhausted (w : Window s t k r) (e : r.state = none) :
    Best s t r.x := by
  have p := (w.good.info w.pos).pred e
  have lo := w.lower
  simp only [e,Option.isSome_none,Bool.false_eq_true,ite_false] at lo
  refine ⟨w.good.mem,w.upper,fun z mz ok => ?_⟩
  by_cases lt : z < r.x
  · have := p.2.2 _ mz lt
    cases s <;> simp [meets] at ok lo <;> grind only
  · exact Rat.not_lt.mp lt

theorem Window.weak (w : Window false t k r) (mt : OnMesh t k) :
    Best false t r.x := by
  by_cases e : r.state = none
  · exact w.exhausted e
  have lo := w.lower
  rw [Option.isSome_iff_ne_none.mpr e,ite_eq_left rfl] at lo
  have m := ((w.good.info w.pos).mesh k).mpr w.last
  refine ⟨w.good.mem,w.upper,fun z _ ok => ?_⟩
  change t ≤ z at ok
  change ¬ t ≤ _ at lo
  by_cases lt : t < r.x
  · have := (m.sub mt).minimal (by grind)
    grind only
  · grind only

theorem Window.strict (w : Window true t k r) (b : Best true t y) (my : OnMesh y k) :
    r.x = y ∧ r.state = none := by
  have le := b.2.2 _ w.good.mem w.upper
  have i := w.good.info w.pos
  by_cases e : r.state = none
  · exact ⟨Rat.le_antisymm ((w.exhausted e).2.2 _ b.1 b.2.1) le,e⟩
  have lo := w.lower
  rw [Option.isSome_iff_ne_none.mpr e,ite_eq_left rfl] at lo
  change ¬ t < _ at lo
  have gt : t < y := b.2.1
  by_cases lt : y < r.x
  · have := (((i.mesh k).mpr w.last).sub my).minimal (by grind)
    grind only
  · have eq : r.x = y := by grind only
    refine ⟨eq,i.status.mpr ?_⟩
    intro lim
    obtain ⟨z,mz,zt,zx⟩ := lim t (by grind only)
    have := b.2.2 z mz zt
    grind only


theorem unit_floor (ht : 0 ≤ t) :
    (t.floor.toNat:Rat) ≤ t ∧ t < (t.floor.toNat:Rat)+1 := by
  have h : (t.floor.toNat:Int) = t.floor :=
    Int.toNat_of_nonneg (Rat.le_floor_iff.mpr (by simpa using ht))
  rw [← Rat.intCast_natCast,h]
  exact ⟨Rat.floor_le t,by simpa using Rat.lt_floor_add_one t⟩

theorem wide_unit (m : OnMesh t k) (lo : (n:Rat) < t) (hi : t ≤ (n:Rat)+1)
    (le : k ≤ n) : Model t := by
  obtain ⟨i,g⟩ := gap_exists (integer_model n)
  obtain ⟨j,f⟩ := gap_exists (integer_model 0)
  have := f.later g (Nat.zero_le _)
  have b := (m.sub (nat_mesh n k)).minimal (by grind)
  have := bit_lt (show k < i+2 by omega)
  exact g.grid (m.finer (by omega)) (by grind only) hi

def weakGrid (t : Rat) (k : Nat) : Rat :=
  if t < 0 then 0 else
    let n := t.floor.toNat
    if t = (n:Rat) ∨ k ≤ n then t else (scan false t n k).x

theorem weakGrid_ok (m : OnMesh t k) : Best false t (weakGrid t k) := by
  unfold weakGrid
  split
  next neg => exact ⟨zero_model,Rat.le_of_lt neg,fun _ mz _ => nonneg mz⟩
  next nn =>
    obtain ⟨l,h⟩ := unit_floor (Rat.not_lt.mp nn)
    dsimp only
    split
    next early =>
      have mt : Model t := by
        by_cases e : t = (t.floor.toNat:Rat)
        · rw [e]; exact integer_model _
        · exact wide_unit m (by grind only : (t.floor.toNat:Rat) < t)
            (Rat.le_of_lt h) (early.resolve_left e)
      exact ⟨mt,Rat.le_refl,fun _ _ ok => ok⟩
    next late =>
      have ne := (not_or.mp late).1
      exact (scan_ok (s:=false) (n:=t.floor.toNat) (t:=t)
        (show ¬ t ≤ (t.floor.toNat:Rat) by grind only) (Rat.le_of_lt h) k).1.weak m

theorem divisor_two {d : Nat} (h : d ∣ 2^k) : ∃ i : Nat, d = 2^i := by
  induction k generalizing d with
  | zero => exact ⟨0,Nat.eq_one_of_dvd_one h⟩
  | succ k ih =>
    obtain ⟨b,h⟩ := h
    rw [Nat.pow_succ] at h
    have even : d % 2 = 0 ∨ b % 2 = 0 := by
      have e := congrArg (· % 2) h
      rw [Nat.mul_mod d b] at e
      by_cases l : d % 2 = 0
      · exact Or.inl l
      · rw [show d%2=1 by omega,Nat.one_mul] at e
        omega
    rcases even with l|l
    · have s : 2^k = d/2*b := by
        apply Nat.mul_right_cancel (by decide : 0 < 2)
        rw [h,Nat.mul_right_comm,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero l)]
      obtain ⟨i,e⟩ := ih ⟨b,s⟩
      exact ⟨i+1,by rw [Nat.pow_succ,← e]; omega⟩
    · apply ih
      exact ⟨b/2, Nat.mul_right_cancel (by decide : 0 < 2) (by
        rw [h,Nat.mul_assoc,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero l)])⟩

theorem cast_bit (z : Int) (k : Nat) : (z:Rat)*bit k = mkRat z (2^k) := by
  rw [bit_formula,← Rat.divInt_ofNat,Rat.divInt_eq_div,Rat.intCast_natCast,
    Rat.natCast_pow,Rat.div_def,Rat.one_mul,Rat.div_def]
  rfl

theorem den_power (m : Dyadic t) : t.den = 2^t.den.log2 := by
  obtain ⟨k,z,e⟩ := m
  rw [cast_bit] at e
  have h : t.den ∣ 2^k := by
    rw [e,Rat.den_mkRat,ite_eq_right (Nat.ne_of_gt (Nat.two_pow_pos k))]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  obtain ⟨i,u⟩ := divisor_two h
  rw [u,Nat.log2_two_pow]

theorem den_mesh (e : t.den = 2^k) : OnMesh t k :=
  ⟨t.num,by rw [cast_bit,← e,Rat.mkRat_self]⟩

def member (t : Rat) : Bool :=
  decide (t.den = 2^t.den.log2) && decide (weakGrid t t.den.log2 = t)

theorem model_tree (x : Rat) : Model x ↔ F x :=
  (model_eq_fusible x).trans (tree_iff x).symm

theorem member_iff (t : Rat) : member t = true ↔ F t := by
  rw [← model_tree]
  simp only [member,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨u,e⟩
    exact e ▸ (weakGrid_ok (den_mesh u)).1
  · intro mt
    have u := den_power (model_dyadic mt)
    have b := weakGrid_ok (den_mesh u)
    exact ⟨u,Rat.le_antisymm (b.2.2 _ mt (Rat.le_refl)) b.2.1⟩


/-- The least possible strict answer bounds the depth of the search.
This witness is used only in termination proofs. -/
theorem has_answer (ht : 0 ≤ t) : ∃ y, Best true t y := by
  have u := (unit_floor ht).2
  have m : Model ((t.floor.toNat:Rat)+1) := by simpa using integer_model (t.floor.toNat+1)
  exact modelOrdered (fun z => t < z) ⟨_,m,u⟩

theorem Best.unique {a b : Rat} (u : Best s t a) (v : Best s t b) : a = b :=
  Rat.le_antisymm (u.2.2 _ v.1 v.2.1) (v.2.2 _ u.1 u.2.1)

noncomputable def depth (t : Rat) (ht : 0 ≤ t) :=
  (has_answer ht).choose.den.log2

theorem depth_eq (ht : 0 ≤ t) (b : Best true t y) : depth t ht = y.den.log2 := by
  unfold depth
  rw [(has_answer ht).choose_spec.unique b]

theorem live_lt (ht : 0 ≤ t) (w : Window true t k r) (h : r.state ≠ none) :
    k < depth t ht := by
  obtain ⟨z,b⟩ := has_answer ht
  rw [depth_eq ht b]
  apply Nat.lt_of_not_ge
  intro le
  exact h (w.strict b ((den_mesh (den_power (model_dyadic b.1))).finer le)).2

/-- The computation inspects only the exhaustion flag and executes one
step for each binary place. No search for the bound occurs at runtime. -/
def finish (t : Rat) (ht : 0 ≤ t) (k : Nat) (r : R) (w : Window true t k r) :
    {z : Rat // Best true t z} :=
  if h : r.state = none then ⟨r.x,w.exhausted h⟩
  else finish t ht (k+1) (step true t r (k+1)) w.advance.1
termination_by depth t ht - k
decreasing_by have := live_lt ht w h; omega

def strict (t : Rat) : Rat :=
  if h : 0 ≤ t then
    let n := t.floor.toNat
    (finish t h 0 (R.whole (n+1)) (scan_ok (s:=true) (t:=t) (n:=n)
      (Rat.not_lt.mpr (unit_floor h).1) (unit_floor h).2 0).1).val
  else 0

theorem strict_ok (t : Rat) : Best true t (strict t) := by
  unfold strict
  split
  next h => exact Subtype.property _
  next h => exact ⟨zero_model,Rat.not_le.mp h,fun _ mz _ => nonneg mz⟩

def weak (t : Rat) : Rat :=
  if t.den = 2^t.den.log2 then weakGrid t t.den.log2 else strict t

theorem weak_ok (t : Rat) : Best false t (weak t) := by
  unfold weak
  split
  next e => exact weakGrid_ok (den_mesh e)
  next e =>
    obtain ⟨m,u,b⟩ := strict_ok t
    refine ⟨m,Rat.le_of_lt u,fun z mz tz => b _ mz ?_⟩
    have ne : t ≠ z := by intro eq; subst z; exact e (den_power (model_dyadic mz))
    change t ≤ z at tz
    change t < z
    grind only

theorem successors (t : Rat) :
    (F (weak t) ∧ t ≤ weak t ∧ ∀ z, F z → t ≤ z → weak t ≤ z) ∧
    (F (strict t) ∧ t < strict t ∧ ∀ z, F z → t < z → strict t ≤ z) := by
  obtain ⟨m,u,b⟩ := weak_ok t
  obtain ⟨m',u',b'⟩ := strict_ok t
  exact ⟨⟨(model_tree _).mp m,u,fun z f => b z ((model_tree _).mpr f)⟩,
    ⟨(model_tree _).mp m',u',fun z f => b' z ((model_tree _).mpr f)⟩⟩

end ENX.Scan
