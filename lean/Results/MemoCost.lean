import Results.Words

/-! Section 16. Count arithmetic and comparison slots and random-access
table operations, including the equality tests in both continuations.
The scale 2^k and 1/2 are input constants. Computing an index on this
grid shifts by k places then increments. One table read or write is
one slot. No list implementation of this table is assumed. -/
namespace ENX.Search
open Pilot Pilot.Digit Scan

/-- At a call test the sign (1). On a positive input allow five more
slots for forming the grid index, lookup, and hit testing. A miss
also pays one store. The loop computes a query (3). Each continuation
recomputes its query and compares (4). A nonexact first return also
prepares the right query (3). After a nonexact second return allow
ten more for reset, testing the loop guard, fusion, and minimum. -/
inductive Priced (k : Nat) (R : Rat) : Table → Frame → Rat → Table → Nat → Prop where
  | base : Reach R (.call r) → r ≤ 0 → Priced k R T (.call r) 0 T 1
  | hit : Reach R (.call r) → 0 < r → T (idx k r) = some z →
      Priced k R T (.call r) z T 6
  | start : Reach R (.call r) → 0 < r → T (idx k r) = none →
      Priced k R T (.loop r r none) z U c →
      Priced k R T (.call r) z (put U (idx k r) z) (7+c)
  | left : Reach R (.loop r y a) →
      Priced k R T (.call (query r y)) x U i → Priced k R U (.first r y a x) z V j →
      Priced k R T (.loop r y a) z V (3+i+j)
  | exactL : Reach R (.first r y a x) → x = query r y →
      Priced k R T (.first r y a x) r T 4
  | right : Reach R (.first r y a x) → x ≠ query r y →
      Priced k R T (.call (query r x)) b U i → Priced k R U (.second r x a b) z V j →
      Priced k R T (.first r y a x) z V (7+i+j)
  | exactR : Reach R (.second r x a b) → b = query r x →
      Priced k R T (.second r x a b) r T 4
  | stop : Reach R (.second r x a b) → b ≠ query r x → reset b < r-1/2 →
      Priced k R T (.second r x a b) (update a x b) T 14
  | more : Reach R (.second r x a b) → b ≠ query r x → r-1/2 ≤ reset b →
      Priced k R T (.loop r (reset b) (some (update a x b))) z U c →
      Priced k R T (.second r x a b) z U (14+c)

variable {k p i j c : Nat} {T U V : Table} {R r y x b z t : Rat} {a : Option Rat} {f : Frame}

theorem Priced.unique (h : Priced k R T f z U c) :
    ∀ {w V d}, Priced k R T f w V d → z = w ∧ U = V ∧ c = d := by
  induction h <;> intro w V d g <;> cases g <;> grind

theorem Priced.erase (h : Priced k R T f z U c) : ∃ d, Memo k T f z U d := by
  induction h with
  | base _ l => exact ⟨_,.base l⟩
  | hit _ p e => exact ⟨_,.hit p e⟩
  | start _ p e _ ih => obtain ⟨_,m⟩ := ih; exact ⟨_,.start p e m⟩
  | left _ _ _ ih jh =>
    obtain ⟨_,m⟩ := ih; obtain ⟨_,n⟩ := jh; exact ⟨_,.left m n⟩
  | exactL _ e => exact ⟨_,.exactL e⟩
  | right _ e _ _ ih jh =>
    obtain ⟨_,m⟩ := ih; obtain ⟨_,n⟩ := jh; exact ⟨_,.right e m n⟩
  | exactR _ e => exact ⟨_,.exactR e⟩
  | stop _ e l => exact ⟨_,.stop e l⟩
  | more _ e l _ ih => obtain ⟨_,m⟩ := ih; exact ⟨_,.more e l m⟩

def allowanceOps : Frame → Nat
  | .call _ => 0
  | .loop .. => 24
  | .first .. => 32
  | .second .. => 40

/-- The 24 slots reserved from each procedure entry pay for the
surrounding instructions. Soundness must be propagated from the
left child to the continuation, even on hit paths. -/
theorem Memo.annotate (m : OnMesh R k) (p : 0 ≤ R) (h : Memo k T f z U c)
    (a : Reach R f) (b : Sound k T) :
    (∃ d, Priced k R T f z U d ∧ d+24 ≤ 32*c+allowanceOps f) ∧
      (∃ i, Run false f z i) ∧ Sound k U := by
  induction h with
  | base le =>
    exact ⟨⟨_,.base a le,by simp [allowanceOps]⟩,⟨_,.base le⟩,b⟩
  | hit pr e =>
    exact ⟨⟨_,.hit a pr e,by simp [allowanceOps]⟩,cached_return b (a.ready m p).1 pr e,b⟩
  | start pr e _ ih =>
    obtain ⟨⟨_,d,l⟩,⟨_,u⟩,s⟩ := ih (.enter a pr) b
    have r := Run.start (s:=false) (Rat.not_le.mpr pr) u
    exact ⟨⟨_,.start a pr e d,by simp only [allowanceOps] at *; omega⟩,
      ⟨_,r⟩,(store s (a.ready m p).1 pr r.correct).1⟩
  | left _ _ ih jh =>
    obtain ⟨⟨_,d,l⟩,⟨_,u⟩,s⟩ := ih (.askL a) b
    obtain ⟨⟨_,e,q⟩,⟨_,v⟩,w⟩ := jh (.gotL a u) s
    exact ⟨⟨_,.left a d e,by simp only [allowanceOps] at *; omega⟩,⟨_,.left u v⟩,w⟩
  | exactL e =>
    exact ⟨⟨_,.exactL a e,by simp [allowanceOps]⟩,⟨_,.exactL ⟨rfl,e⟩⟩,b⟩
  | right ne _ _ ih jh =>
    obtain ⟨⟨_,d,l⟩,⟨_,u⟩,s⟩ := ih (.askR a ne) b
    obtain ⟨⟨_,e,q⟩,⟨_,v⟩,w⟩ := jh (.gotR a ne u) s
    exact ⟨⟨_,.right a ne d e,by simp only [allowanceOps] at *; omega⟩,
      ⟨_,.right (fun h => ne h.2) u v⟩,w⟩
  | exactR e =>
    exact ⟨⟨_,.exactR a e,by simp [allowanceOps]⟩,⟨_,.exactR ⟨rfl,e⟩⟩,b⟩
  | stop e l =>
    exact ⟨⟨_,.stop a e l,by simp [allowanceOps]⟩,⟨_,.stop (fun h => e h.2) (Rat.not_le.mpr l)⟩,b⟩
  | more e l _ ih =>
    obtain ⟨⟨_,d,g⟩,⟨_,u⟩,s⟩ := ih (.resume a e l) b
    exact ⟨⟨_,.more a e l d,by simp only [allowanceOps] at *; omega⟩,
      ⟨_,.more (fun h => e h.2) l u⟩,s⟩


theorem Priced.reachable (h : Priced k R T f z U c) : Reach R f := by
  cases h <;> assumption

theorem Priced.source (h : Priced k R T f z U c) {j : Nat} {v : Rat}
    (l : U j = some v) :
    T j = some v ∨ ∃ r, Reach R (.call r) ∧ 0 < r ∧ j = idx k r := by
  induction h with
  | base | hit | exactL | exactR | stop => exact Or.inl l
  | start g pr _ _ ih =>
    rw [put] at l
    split at l
    next e => exact Or.inr ⟨_,g,pr,e⟩
    next => exact ih l
  | left _ _ _ ih jh | right _ _ _ _ ih jh =>
    exact (jh l).elim ih Or.inr
  | more _ _ _ _ ih => exact ih l

theorem grid_data (p k : Nat) :
    let R := (p:Rat)/2^k
    OnMesh R k ∧ 0 ≤ R ∧ idx k R = p+1 ∧ ((p+2^k:Nat):Rat)*bit k = R+1 := by
  intro R
  have e : R = ((p:Int):Rat)*bit k := by
    simp only [R,bit_formula,Rat.intCast_natCast,Rat.div_def,Rat.one_mul]
  have l : 0 ≤ R := by
    rw [e,Rat.intCast_natCast]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (bit_pos k))
  have u : (2:Rat)^k*bit k = 1 := by
    rw [bit_formula,Rat.mul_comm]
    exact Rat.div_mul_cancel (by
      have a := Nat.two_pow_pos k
      have g := Rat.intCast_lt_intCast.mpr (show (0:Int) < (2^k:Nat) by omega)
      simp only [Rat.intCast_natCast,Rat.intCast_zero,Rat.natCast_pow,Rat.natCast_ofNat] at g
      exact Rat.ne_of_gt g)
  refine ⟨⟨_,e⟩,l,by rw [e,idx_of]; omega,?_⟩
  rw [Rat.natCast_add,Rat.natCast_pow,Rat.natCast_ofNat,Rat.add_mul,u,e,Rat.intCast_natCast]

theorem call_index (p k : Nat) (h : Reach ((p:Rat)/2^k) (.call r)) :
    idx k r ≤ p+1 := by
  obtain ⟨m,l,e,_⟩ := grid_data p k
  have a := h.ready m l
  exact Nat.le_trans (idx_le a.1 m a.2.2) (Nat.le_of_eq e)

theorem cache_word (p k : Nat) (h : Priced k ((p:Rat)/2^k) empty f z U c)
    (s : Sound k U) (l : U j = some t) :
    0 < j ∧ j ≤ p+1 ∧ t.num.natAbs ≤ p+2^k ∧ t.den ≤ 2^k := by
  obtain ⟨m,u,_,e⟩ := grid_data p k
  rcases h.source l with g|⟨r,a,b,rfl⟩
  · cases g
  have d := a.ready m u
  have v := s _ d.1 b _ l
  have non := nonneg v.1
  obtain ⟨low,hi⟩ := unit_floor u
  have suc := model_add_one (integer_model ((p:Rat)/2^k).floor.toNat)
  have up := v.2.2 _ suc (Rat.le_trans d.2.2 (Rat.le_of_lt hi))
  refine ⟨idx_pos d.1 (Rat.le_of_lt b),call_index p k a,?_⟩
  apply size (mesh_answer d.1 v)
  · rw [e]; grind only
  · rw [e]; grind only

theorem memo_arithmetic (p k : Nat) :
    let R := (p:Rat)/2^k
    ∃ z U d, Priced k R empty (.call R) z U d ∧
      d ≤ 8+64*((p+1)*(p+1)) ∧
      (F z ∧ R ≤ z ∧ ∀ w, F w → R ≤ w → z ≤ w) ∧
      (∀ j t, U j = some t → 0 < j ∧ j ≤ p+1 ∧ t.num.natAbs ≤ p+2^k ∧ t.den ≤ 2^k) ∧
      (∀ w V i, Priced k R empty (.call R) w V i → z = w ∧ U = V ∧ d = i) := by
  intro R
  obtain ⟨m,l,_,_⟩ := grid_data p k
  obtain ⟨z,U,c,h,b,s,g,u,q,_⟩ := memo_calls p k
  obtain ⟨⟨d,e,r⟩,_⟩ := h.annotate m l .root (by simp [Sound,empty])
  refine ⟨_,_,_,e,?_,⟨g,u,q⟩,fun _ _ t => cache_word p k e s t,fun _ _ _ => e.unique⟩
  rw [allowanceOps] at r
  rw [Nat.mul_left_comm (p+1) 2] at b
  omega
end ENX.Search

