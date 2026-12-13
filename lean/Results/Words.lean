import Results.Memo

/-! Bounds on the registers of the dyadic search. Reach describes
control positions, including those reached after a child returns.
A memo hit can supply the same return by Run.correct and uniqueness. -/
namespace ENX.Search
open Pilot Pilot.Digit Scan

inductive Reach (R : Rat) : Frame → Prop where
  | root : Reach R (.call R)
  | enter : Reach R (.call r) → 0 < r → Reach R (.loop r r none)
  | askL : Reach R (.loop r y a) → Reach R (.call (query r y))
  | gotL : Reach R (.loop r y a) → Run false (.call (query r y)) x c →
      Reach R (.first r y a x)
  | askR : Reach R (.first r y a x) → x ≠ query r y → Reach R (.call (query r x))
  | gotR : Reach R (.first r y a x) → x ≠ query r y →
      Run false (.call (query r x)) b c → Reach R (.second r x a b)
  | resume : Reach R (.second r x a b) → b ≠ query r x → r-1/2 ≤ reset b →
      Reach R (.loop r (reset b) (some (update a x b)))

variable {R r y x b t : Rat} {a : Option Rat} {k p : Nat}

structure Range (k : Nat) (R t : Rat) : Prop where
  mesh : OnMesh t k
  lo : -1 ≤ t
  hi : t ≤ R + 1

structure Row (k : Nat) (R r y : Rat) (a : Option Rat) : Prop where
  inv : Inv false r y a
  high : r ≤ R
  mr : OnMesh r k
  my : OnMesh y k
  acc : ∀ t, a = some t → Range (k+1) R t

def Ready (k : Nat) (R : Rat) : Frame → Prop
  | .call r => OnMesh r k ∧ -1 ≤ r ∧ r ≤ R
  | .loop r y a => Row k R r y a
  | .first r y a x => Row k R r y a ∧ Best false (query r y) x
  | .second r x a b => ∃ y, Row k R r y a ∧ Best false (query r y) x ∧
      ¬ Hit false (query r y) x ∧ Best false (query r x) b

theorem Row.candidate (h : Row k R r y a) (f : Best false (query r y) x)
    (n : ¬ Hit false (query r y) x) (g : Best false (query r x) b) :
    Range (k+1) R ((x+b+1)/2) ∧ Range (k+1) R (update a x b) ∧
    Range k R (reset b) := by
  have mx := mesh_answer (mesh_query h.mr h.my) f
  have mb := mesh_answer (mesh_query h.mr mx) g
  have nx := nonneg f.1
  have nb := nonneg g.1
  have := h.high
  have := h.inv.left_le f
  have := h.inv.right_le f n g
  have m : Range (k+1) R ((x+b+1)/2) :=
    ⟨((mx.add mb).add (OnMesh.one _)).half,by grind only,by grind only⟩
  refine ⟨m,?_,mesh_reset g.1 mb,?_,?_⟩
  · cases a with
    | none => exact m
    | some t =>
      have prev := h.acc t rfl
      simp only [update]
      split <;> assumption
  · rw [reset_eq g.1]
    have := below_unit b.den.log2
    grind only
  · rw [reset_eq g.1]
    have := bit_pos b.den.log2
    grind only

theorem Reach.ready {q} (h : Reach R q) (m : OnMesh R k) (p : 0 ≤ R) :
    Ready k R q := by
  induction h with
  | root => exact ⟨m,by grind only,Rat.le_refl⟩
  | enter _ pr ih =>
    exact ⟨Inv.initial (Rat.not_le.mpr pr),ih.2.2,ih.1,ih.1,by simp⟩
  | askL _ ih =>
    have := ih.inv.high
    have := ih.inv.nonneg
    have lt := ((meet ..).mp ih.inv.low).1
    have := ih.high
    exact ⟨mesh_query ih.mr ih.my,by unfold query; grind only,by unfold query; grind only⟩
  | gotL _ run ih => exact ⟨ih,run.correct⟩
  | askR _ n ih =>
    obtain ⟨h,f⟩ := ih
    obtain ⟨_,_,v,l⟩ := h.inv.middle f (fun e => n e.2)
    have := h.inv.high
    have := h.high
    exact ⟨mesh_query h.mr (mesh_answer (mesh_query h.mr h.my) f),v,by grind only⟩
  | gotR _ n run ih => exact ⟨_,ih.1,ih.2,fun e => n e.2,run.correct⟩
  | resume _ ne lo ih =>
    obtain ⟨y,h,f,n,g⟩ := ih
    obtain ⟨_,up,q⟩ := h.candidate f n g
    refine ⟨(h.inv.advance f n g (fun e => ne e.2)).1 lo,h.high,h.mr,q.mesh,?_⟩
    intro t eq
    cases eq
    exact up



/-- Values held at a control position, including the candidate and
reset computed in the second continuation, even if an equality exits. -/
def Register (t : Rat) : Frame → Prop
  | .call r => t = r
  | .loop r y a => t = r ∨ t = y ∨ a = some t
  | .first r y a x => t = r ∨ t = y ∨ a = some t ∨ t = x
  | .second r x a b => t = r ∨ t = x ∨ a = some t ∨ t = b ∨
      t = (x+b+1)/2 ∨ t = update a x b ∨ t = reset b

theorem Range.finer (h : Range k R t) : Range (k+1) R t :=
  ⟨h.mesh.finer (Nat.le_succ _),h.lo,h.hi⟩

theorem Row.bounds (h : Row k R r y a) : Range (k+1) R r ∧ Range (k+1) R y := by
  have := h.high
  have := h.inv.nonneg
  have := h.inv.high
  have := ((meet ..).mp h.inv.low).1
  exact ⟨Range.finer ⟨h.mr,by grind only,by grind only⟩,
         Range.finer ⟨h.my,by grind only,by grind only⟩⟩

theorem Row.x_bound (h : Row k R r y a) (f : Best false (query r y) x) :
    Range k R x := by
  have := h.high
  have := h.inv.left_le f
  have := nonneg f.1
  exact ⟨mesh_answer (mesh_query h.mr h.my) f,by grind only,by grind only⟩

theorem Reach.range {q} (h : Reach R q) (m : OnMesh R k) (p : 0 ≤ R)
    (v : Register t q) : Range (k+1) R t := by
  have g := h.ready m p
  cases q with
  | call r =>
    change t = r at v
    rw [v]
    exact Range.finer ⟨g.1,g.2.1,by have := g.2.2; grind only⟩
  | loop r y a =>
    rcases v with rfl|rfl|e
    · exact g.bounds.1
    · exact g.bounds.2
    · exact g.acc _ e
  | first r y a x =>
    rcases v with rfl|rfl|e|rfl
    · exact g.1.bounds.1
    · exact g.1.bounds.2
    · exact g.1.acc _ e
    · exact (g.1.x_bound g.2).finer
  | second r x a b =>
    obtain ⟨y,w,f,n,l⟩ := g
    obtain ⟨c,u,s⟩ := w.candidate f n l
    rcases v with rfl|rfl|e|rfl|rfl|rfl|rfl
    · exact w.bounds.1
    · exact (w.x_bound f).finer
    · exact w.acc _ e
    · have := nonneg l.1
      have := w.high
      have := w.inv.right_le f n l
      exact Range.finer ⟨mesh_answer (mesh_query w.mr (w.x_bound f).mesh) l,
        by grind only,by grind only⟩
    · exact c
    · exact u
    · exact s.finer

theorem size (m : OnMesh t k) (limit : Nat)
    (l : -((limit:Rat)*bit k) ≤ t) (h : t ≤ (limit:Rat)*bit k) :
    t.num.natAbs ≤ limit ∧ t.den ≤ 2^k := by
  obtain ⟨i,ei⟩ := m
  have e : ((limit:Int):Rat) = (limit:Rat) := Rat.intCast_natCast _
  have hi : ¬ (limit:Int) < i := by
    intro lt
    have a := (Rat.mul_lt_mul_right (bit_pos k)).mpr (Rat.intCast_lt_intCast.mpr lt)
    rw [e] at a
    grind only
  have lo : ¬ i < -(limit:Int) := by
    intro lt
    have a := (Rat.mul_lt_mul_right (bit_pos k)).mpr (Rat.intCast_lt_intCast.mpr lt)
    rw [Rat.intCast_neg,e,Rat.neg_mul] at a
    grind only
  rw [cast_bit] at ei
  obtain ⟨j,nj,num,den⟩ := Rat.mkRat_num_den (Nat.ne_of_gt (Nat.two_pow_pos k)) ei.symm
  have q := congrArg Int.natAbs num
  rw [Int.natAbs_mul,Int.natAbs_natCast] at q
  have := Nat.le_mul_of_pos_right t.num.natAbs (Nat.pos_of_ne_zero nj)
  have := Nat.le_mul_of_pos_right t.den (Nat.pos_of_ne_zero nj)
  omega


theorem register_size (p k : Nat) {q : Frame}
    (h : Reach ((p:Rat)/2^k) q) (v : Register t q) :
    t.num.natAbs ≤ 2*p+2^(k+1) ∧ t.den ≤ 2^(k+1) := by
  have e : (p:Rat)/2^k = ((p:Int):Rat)*bit k := by
    simp only [bit_formula,Rat.intCast_natCast,Rat.div_def,Rat.one_mul]
  have m : OnMesh ((p:Rat)/2^k) k := ⟨_,e⟩
  have pos : 0 ≤ (p:Rat)/2^k := by
    rw [e,Rat.intCast_natCast]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (bit_pos k))
  obtain ⟨mt,lo,hi⟩ := h.range m pos v
  have eq : ((2*p+2^(k+1):Nat):Rat)*bit (k+1) = (p:Rat)/2^k + 1 := by
    have u : (2:Rat)^(k+1)*bit (k+1) = 1 := by
      rw [bit_formula,Rat.mul_comm]
      exact Rat.div_mul_cancel (by
        have a := Nat.two_pow_pos (k+1)
        have g := Rat.intCast_lt_intCast.mpr (show (0:Int) < (2^(k+1):Nat) by omega)
        simp only [Rat.intCast_natCast,Rat.intCast_zero,Rat.natCast_pow,Rat.natCast_ofNat] at g
        exact Rat.ne_of_gt g)
    rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat,
      Rat.add_mul,u,e,Rat.intCast_natCast,← bit_twice k]
    grind
  apply size mt
  · rw [eq]; grind only
  · rwa [eq]

/-- A sound cache supplies a genuine return for every positive grid hit.
Hence the reachability rules can use the ordinary child run also on hits. -/
theorem cached_return {T : Table} (s : Sound k T) (m : OnMesh r k) (p : 0 < r)
    (e : T (idx k r) = some x) : ∃ c, Run false (.call r) x c := by
  obtain ⟨z,c,h,_⟩ := weak_bound m
  rw [(s _ m p _ e).unique h.correct]
  exact ⟨_,h⟩
end ENX.Search
