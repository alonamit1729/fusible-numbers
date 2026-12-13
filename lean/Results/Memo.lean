import Results.Weak

/-! Top-down memoization of Algorithm 3. Each procedure entry costs
one, including negative inputs and cache hits. The table is abstract
(random access by nonnegative integer grid index). -/
namespace ENX.Search
open Pilot Pilot.Digit Scan
abbrev Table := Nat → Option Rat
def empty : Table := fun _ => none
def put (T : Table) (i : Nat) (z : Rat) : Table :=
  fun j => if j = i then some z else T j
def Ext (T U : Table) : Prop := ∀ j z, T j = some z → U j = some z
def Sound (k : Nat) (T : Table) : Prop :=
  ∀ r, OnMesh r k → 0 < r → ∀ z, T (idx k r) = some z → Best false r z
def holes (T : Table) : Nat → Nat
  | 0 => 0
  | j+1 => holes T j + if T (j+1) = none then 1 else 0
def bank (p : Nat) (T : Table) := holes T p * (2*p)

section
variable {k p i j : Nat} {T U V : Table} {r y x b z : Rat} {a : Option Rat}

theorem Ext.trans (e : Ext T U) (d : Ext U V) : Ext T V :=
  fun j z m => d j z (e j z m)

theorem Ext.holes_le (e : Ext T U) (p : Nat) : holes U p ≤ holes T p := by
  induction p with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [holes,holes]
    cases eq : T (i+1) with
    | none => split <;> simp <;> omega
    | some z => rw [e _ _ eq]; simp; omega

theorem Ext.fewer (e : Ext T U) (pos : 0 < i) (le : i ≤ p)
    (miss : T i = none) (hit : U i = some z) : holes U p < holes T p := by
  induction p with
  | zero => omega
  | succ j ih =>
    rw [holes,holes]
    by_cases eq : i = j+1
    · subst i
      rw [miss,hit]
      have := e.holes_le j
      simp; omega
    · have := ih (by omega)
      cases q : T (j+1) with
      | none => split <;> simp <;> omega
      | some w => rw [e _ _ q]; simp; omega

theorem Ext.bank_le (e : Ext T U) (p : Nat) : bank p U ≤ bank p T :=
  Nat.mul_le_mul_right _ (e.holes_le _)

theorem Ext.save (e : Ext T U) (pos : 0 < i) (le : i ≤ p)
    (miss : T i = none) (hit : U i = some z) : bank p U + 2*p ≤ bank p T := by
  have h := Nat.mul_le_mul_right (2*p) (e.fewer pos le miss hit)
  change (holes U p + 1) * (2*p) ≤ _ at h
  rwa [Nat.add_mul,Nat.one_mul] at h

theorem holes_empty (p : Nat) : holes empty p = p := by
  induction p with
  | zero => rfl
  | succ p ih => rw [holes,ih]; rfl

theorem store (st : Sound k T) (m : OnMesh r k) (pr : 0 < r) (f : Best false r z) :
    Sound k (put T (idx k r) z) ∧ Ext T (put T (idx k r) z) := by
  constructor
  · intro y my py w e
    unfold put at e
    split at e
    next eq =>
      cases e
      have yr : y = r := by
        by_cases h : y < r
        · have := idx_lt my m h (Rat.le_of_lt pr); omega
        by_cases g : r < y
        · have := idx_lt m my g (Rat.le_of_lt py); omega
        grind only
      rwa [yr]
    next => exact st _ my py _ e
  · intro j w e
    unfold put
    split
    next eq =>
      subst j
      rw [f.unique (st _ m pr _ e)]
    next => exact e

end
inductive Memo (k : Nat) : Table → Frame → Rat → Table → Nat → Prop where
  | base : r ≤ 0 → Memo k T (.call r) 0 T 1
  | hit : 0 < r → T (idx k r) = some z → Memo k T (.call r) z T 1
  | start : 0 < r → T (idx k r) = none → Memo k T (.loop r r none) z U c →
      Memo k T (.call r) z (put U (idx k r) z) (1+c)
  | left : Memo k T (.call (query r y)) x U i → Memo k U (.first r y a x) z V j →
      Memo k T (.loop r y a) z V (i+j)
  | exactL : x = query r y → Memo k T (.first r y a x) r T 0
  | right : x ≠ query r y → Memo k T (.call (query r x)) b U i →
      Memo k U (.second r x a b) z V j → Memo k T (.first r y a x) z V (i+j)
  | exactR : b = query r x → Memo k T (.second r x a b) r T 0
  | stop : b ≠ query r x → reset b < r-1/2 →
      Memo k T (.second r x a b) (update a x b) T 0
  | more : b ≠ query r x → r-1/2 ≤ reset b →
      Memo k T (.loop r (reset b) (some (update a x b))) z U c →
      Memo k T (.second r x a b) z U c

variable {k p i j : Nat} {T U V : Table} {r y x b z : Rat} {a : Option Rat}
theorem Memo.unique {f c} (h : Memo k T f z U c) :
    ∀ {w V d}, Memo k T f w V d → z = w ∧ U = V ∧ c = d := by
  induction h <;> intro w V d g <;> cases g <;> grind


theorem idx_pos (my : OnMesh y k) (ny : 0 ≤ y) : 0 < idx k y := by
  have := idx_lt ((OnMesh.one k).sub ((OnMesh.one k).add (OnMesh.one k))) my
    (by grind only) ny
  omega

/-- The credit belongs to the whole cache. For a call we need one
extra unit. For a loop we reserve two units per remaining row. -/
def Paid (k p : Nat) (T : Table) (r : Rat) (f : Frame) (allowance ceiling : Nat) : Prop :=
  ∃ z U c, Memo k T f z U c ∧ Best false r z ∧ Sound k U ∧ Ext T U ∧
    (∀ j, ceiling ≤ j → U j = T j) ∧
    c + bank p U ≤ allowance + bank p T

theorem paid_loop (mr : OnMesh r k)
    (children : ∀ u, OnMesh u k → idx k u < idx k r →
      ∀ U, Sound k U → Paid k p U u (.call u) 1 (idx k u+1))
    (my : OnMesh y k) (h : Inv false r y a) (st : Sound k T) :
    Paid k p T r (.loop r y a) (2*idx k y) (idx k r) := by
  induction iy : idx k y using Nat.strongRecOn generalizing y a T with
  | ind i ih =>
    have pr : 0 < r := by
      have t := h.live
      change ¬ r ≤ 0 at t
      grind only
    have py : 0 ≤ y := h.point.elim (by grind only) nonneg
    have ip := idx_pos my py
    have lo : r-1/2 ≤ y := h.low
    have hi := h.high
    have mu := mesh_query mr my
    have lr := idx_lt mu mr (by unfold query; grind only) h.nonneg
    obtain ⟨x,U,c,rx,f,su,tu,fu,bc⟩ := children _ mu lr T st
    by_cases el : x = query r y
    · exact ⟨_,_,_,.left rx (.exactL el),h.hitL f ⟨rfl,el⟩,su,tu,fun j l => fu j (by omega),by omega⟩
    have n : ¬ Hit false (query r y) x := fun g => el g.2
    obtain ⟨_,xl,v,vy⟩ := h.middle f n
    have mx := mesh_answer mu f
    have mv := mesh_query mr mx
    have sy := idx_lt mv my vy py
    have sr := idx_lt mv mr (by grind only) h.nonneg
    obtain ⟨b,V,d,rb,g,sv,uv,fv,bd⟩ := children _ mv sr U su
    by_cases er : b = query r x
    · exact ⟨_,_,_,.left rx (.right el rb (.exactR er)),h.hitR f n g ⟨rfl,er⟩,
        sv,tu.trans uv,fun j l => (fv j (by omega)).trans (fu j (by omega)),by omega⟩
    have miss : ¬ Hit false (query r x) b := fun q => er q.2
    by_cases ag : Again false r b
    · have h' := (h.advance f n g miss).1 ag
      have mq := mesh_reset g.1 (mesh_answer mv g)
      have sl : false = false → -1 < query r x := by unfold query; grind only
      have qv := (reset_info g (strict_of_miss g miss) v sl).2.1 rfl
      have le := idx_le mq mv (Rat.le_of_lt qv)
      obtain ⟨z,W,e,re,best,sw,vw,fw,be⟩ := ih _ (by omega) mq h' sv rfl
      exact ⟨_,_,_,.left rx (.right el rb (.more er ag re)),best,sw,
        tu.trans (uv.trans vw),fun j l => (fw j l).trans ((fv j (by omega)).trans (fu j (by omega))),by omega⟩
    · have stop : reset b < r-1/2 := Rat.not_le.mp ag
      exact ⟨_,_,_,.left rx (.right el rb (.stop er stop)),(h.advance f n g miss).2 ag,
        sv,tu.trans uv,fun j l => (fv j (by omega)).trans (fu j (by omega)),by omega⟩

theorem paid_call (mr : OnMesh r k) (le : idx k r ≤ p) (st : Sound k T) :
    Paid k p T r (.call r) 1 (idx k r+1) := by
  induction ir : idx k r using Nat.strongRecOn generalizing r T with
  | ind i ih =>
    by_cases e : r ≤ 0
    · exact ⟨_,_,_,.base e,⟨zero_model,e,fun _ m _ => nonneg m⟩,st,
        fun _ _ h => h,fun _ _ => rfl,Nat.le_refl _⟩
    have pr := Rat.not_le.mp e
    cases hit : T (idx k r) with
    | some z =>
      exact ⟨_,_,_,.hit pr hit,st _ mr pr _ hit,st,fun _ _ h => h,fun _ _ => rfl,Nat.le_refl _⟩
    | none =>
      obtain ⟨z,U,c,h,f,su,tu,fu,bc⟩ := paid_loop (p:=p) mr
        (fun u m lt V v => ih _ (by omega) m (by omega) v rfl)
        mr (Inv.initial e) st
      obtain ⟨sw,uw⟩ := store su mr pr f
      have tw := tu.trans uw
      have absent := (fu _ (Nat.le_refl _)).trans hit
      have save := uw.save (idx_pos mr (Rat.le_of_lt pr)) le absent
        (show put U (idx k r) z (idx k r) = some z by simp [put])
      refine ⟨_,_,_,.start pr hit h,f,sw,tw,?_,by omega⟩
      intro j l
      rw [put,ite_eq_right (show j ≠ idx k r by omega)]
      exact fu j (by omega)

/-- The cache starts empty. The maximum count includes every hit,
every nonpositive base case and the initial procedure entry. -/
theorem memo_calls (p k : Nat) :
    let r := (p:Rat)/2^k
    ∃ z U c, Memo k empty (.call r) z U c ∧
      c ≤ 1+(p+1)*(2*(p+1)) ∧ Sound k U ∧
      F z ∧ r ≤ z ∧ (∀ w, F w → r ≤ w → z ≤ w) ∧
      (∀ w V d, Memo k empty (.call r) w V d → z = w ∧ U = V ∧ c = d) := by
  intro r
  have e : r = ((p:Int):Rat)*bit k := by
    simp only [r,bit_formula,Rat.intCast_natCast,Rat.div_def,Rat.one_mul]
  have m : OnMesh r k := ⟨_,e⟩
  have i : idx k r ≤ p+1 := by rw [e,idx_of]; omega
  have se : Sound k empty := by simp [Sound,empty]
  obtain ⟨z,U,c,h,f,su,_,_,bc⟩ := paid_call m i se
  rw [bank,bank,holes_empty] at bc
  exact ⟨_,_,_,h,by omega,su,(model_tree _).mp f.1,f.2.1,
    fun w mw l => f.2.2 _ ((model_tree _).mpr mw) l,fun _ _ _ => h.unique⟩

end ENX.Search
