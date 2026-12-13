import Results.Search

/-! Algorithm 3 on a fixed dyadic grid. Both streams share a geometric
budget. All negative queries share slot 0 and return immediately. -/
namespace ENX.Search
open Pilot Pilot.Digit Scan
variable {k p : Nat} {u r v x y b : Rat} {a : Option Rat}

theorem mesh_query (mr : OnMesh r k) (my : OnMesh y k) :
    OnMesh (query r y) k := by
  rw [query,show 2*r=r+r by grind only]
  exact ((mr.add mr).sub my).sub (OnMesh.one _)

theorem mesh_answer (m : OnMesh u k) (f : Best false u x) : OnMesh x k := by
  obtain ⟨l,_,ml,_,hm,_,lo,hi,_⟩ := mesh_rounding f.1 k
  have le : u ≤ x := f.2.1
  have ul : u ≤ l := by
    by_cases a : l < u
    · have := (m.sub ml).minimal (by grind only)
      grind only
    · grind only
  have := f.2.2 _ hm ul
  rwa [show x=l by grind only]

theorem mesh_reset (m : Model b) (mb : OnMesh b k) : OnMesh (reset b) k := by
  rw [reset_eq m]
  exact mb.sub ((OnMesh.bit_self _).finer (precision_le mb))

def idx (k : Nat) (r : Rat) := ((r / bit k).floor+1).toNat

theorem idx_of (i : Int) (k : Nat) : idx k ((i:Rat)*bit k) = (i+1).toNat := by
  rw [idx,Rat.mul_div_cancel (Rat.ne_of_gt (bit_pos _)),Rat.floor_intCast]

theorem idx_lt (mx : OnMesh x k) (my : OnMesh y k) (l : x < y) (p : 0 ≤ y) :
    idx k x < idx k y := by
  obtain ⟨i,rfl⟩ := mx
  obtain ⟨j,rfl⟩ := my
  rw [idx_of,idx_of]
  rw [Rat.mul_lt_mul_right (bit_pos _),Rat.intCast_lt_intCast] at l
  have nj : ¬ j < 0 := by
    intro h
    have t := (Rat.mul_lt_mul_right (bit_pos k)).mpr (Rat.intCast_lt_intCast.mpr h)
    simp at t
    grind only
  omega

theorem idx_le (mx : OnMesh x k) (my : OnMesh y k) (l : x ≤ y) :
    idx k x ≤ idx k y := by
  obtain ⟨i,rfl⟩ := mx
  obtain ⟨j,rfl⟩ := my
  rw [idx_of,idx_of]
  have nj : ¬ j < i := by
    intro h
    have t := (Rat.mul_lt_mul_right (bit_pos k)).mpr (Rat.intCast_lt_intCast.mpr h)
    grind only
  omega

def credit : Nat → Nat
  | 0 => 0
  | i+1 => credit i + 3^i

theorem credit_mono {i j} (h : i ≤ j) : credit i ≤ credit j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [credit]; exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem spend {i j c : Nat} (l : i < j) (h : c ≤ 3^i) : credit i + c ≤ credit j :=
  Nat.le_trans (Nat.add_le_add_left h _) (credit_mono (Nat.succ_le_of_lt l))

theorem credit_sum (i : Nat) : 1 + credit i + credit i = 3^i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [credit,Nat.pow_succ]; omega

def Bounded (k : Nat) (r : Rat) : Prop :=
  ∃ z c, Run false (.call r) z c ∧ c ≤ 3^(idx k r)

def Budget (k : Nat) (r y : Rat) (a : Option Rat) : Prop :=
  ∃ z c, Run false (.loop r y a) z c ∧
    c + credit (idx k (query r y)) ≤ credit (idx k r) + credit (idx k y)


theorem loop_budget (mr : OnMesh r k)
    (children : ∀ u, OnMesh u k → idx k u < idx k r → Bounded k u)
    (my : OnMesh y k) (h : Inv false r y a) : Budget k r y a := by
  induction iy : idx k y using Nat.strongRecOn generalizing y a with
  | ind i ih =>
    have pr : 0 < r := by
      have t := h.live
      change ¬ r ≤ 0 at t
      grind only
    have py : 0 ≤ y := h.point.elim (by grind only) nonneg
    have lo : r-1/2 ≤ y := h.low
    have hi := h.high
    have mu := mesh_query mr my
    have lr := idx_lt mu mr (by unfold query; grind only) h.nonneg
    obtain ⟨x,c,rx,bc⟩ := children _ mu lr
    have f := rx.correct
    have c1 := spend lr bc
    by_cases el : Hit false (query r y) x
    · exact ⟨_,_,.left rx (.exactL el),by omega⟩
    obtain ⟨_,xl,v,vy⟩ := h.middle f el
    have mx := mesh_answer mu f
    have mv := mesh_query mr mx
    have sy := idx_lt mv my vy py
    have sr := idx_lt mv mr (by grind only) h.nonneg
    obtain ⟨b,d,rb,bd⟩ := children _ mv sr
    have g := rb.correct
    have c2 := spend sy bd
    by_cases er : Hit false (query r x) b
    · exact ⟨_,_,.left rx (.right el rb (.exactR er)),by omega⟩
    by_cases ag : Again false r b
    · have h' := (h.advance f el g er).1 ag
      have mq := mesh_reset g.1 (mesh_answer mv g)
      have sl : false = false → -1 < query r x := by unfold query; grind only
      have qv := (reset_info g (strict_of_miss g er) v sl).2.1 rfl
      have le := idx_le mq mv (Rat.le_of_lt qv)
      have ix := idx_lt mx (mesh_query mr mq) (by unfold query at *; grind only)
        (by have := nonneg f.1; unfold query at *; grind only)
      have ux : query r y ≤ x := f.2.1
      have more := spend (Nat.lt_of_le_of_lt (idx_le mu mx ux) ix) bc
      have less := credit_mono le
      obtain ⟨z,e,re,be⟩ := ih _ (by omega) mq h' rfl
      exact ⟨_,_,.left rx (.right el rb (.more er ag re)),by omega⟩
    · exact ⟨_,_,.left rx (.right el rb (.stop er ag)),by omega⟩

theorem weak_bound (mr : OnMesh r k) : Bounded k r := by
  induction ir : idx k r using Nat.strongRecOn generalizing r with
  | ind i ih =>
    by_cases e : Done false r
    · exact ⟨_,_,.base e,Nat.one_le_pow _ _ (by decide)⟩
    obtain ⟨z,c,run,b⟩ := loop_budget mr (fun u m l => ih _ (by omega) m rfl)
      mr (Inv.initial e)
    refine ⟨_,_,.start e run,?_⟩
    have := credit_sum (idx k r)
    omega


/-- The printed WeakSucc recursion terminates. Its unique result is
the least eligible finite-tree value and its count includes the root. -/
theorem dyadic_calls (p k : Nat) :
    let r := (p:Rat)/2^k
    ∃ z c, Run false (.call r) z c ∧ c ≤ 3^(p+1) ∧
      F z ∧ r ≤ z ∧ (∀ w, F w → r ≤ w → z ≤ w) ∧
      (r = z ↔ F r) ∧ (∀ w d, Run false (.call r) w d → z = w ∧ c = d) := by
  intro r
  have e : r = ((p:Int):Rat)*bit k := by
    simp only [r,bit_formula,Rat.intCast_natCast,Rat.div_def,Rat.one_mul]
  have m : OnMesh r k := ⟨_,e⟩
  obtain ⟨z,c,h,l⟩ := weak_bound m
  have f := h.correct
  have i : idx k r = p+1 := by rw [e,idx_of]; omega
  rw [i] at l
  refine ⟨_,_,h,l,(model_tree _).mp f.1,f.2.1,
    fun w mw le => f.2.2 _ ((model_tree w).mpr mw) le,?_,fun _ _ => h.unique⟩
  constructor
  · intro eq
    rw [eq]
    exact (model_tree _).mp f.1
  · intro fr
    exact Rat.le_antisymm f.2.1 (f.2.2 _ ((model_tree _).mpr fr) Rat.le_refl)

/-- Every positive integer exits after the first child, without a
second child. In particular a binary input 2^j uses 2^j+1 calls. -/
theorem integer_calls (n : Nat) : Run false (.call (n:Rat)) (n:Rat) (n+1) := by
  induction n with
  | zero =>
    exact .base Rat.le_refl
  | succ n ih =>
    rw [Rat.natCast_add,Rat.natCast_ofNat]
    have e : query ((n:Rat)+1) ((n:Rat)+1) = (n:Rat) := by unfold query; grind only
    have g : ¬ Done false ((n:Rat)+1) := by
      change ¬ (n:Rat)+1 ≤ 0
      have := Rat.natCast_nonneg (a:=n)
      grind only
    have child : Run false (.call (query ((n:Rat)+1) ((n:Rat)+1))) n (n+1) := by
      rwa [e]
    rw [show n+1+1=1+(n+1+0) by omega]
    exact .start g (.left child (.exactL ⟨rfl,e.symm⟩))

theorem binary_calls (j : Nat) :
    ∀ z d, Run false (.call ((2^j : Nat):Rat)) z d ↔
      z = ((2^j : Nat):Rat) ∧ d = 2^j+1 := by
  intro z d
  exact ⟨fun h => h.unique (integer_calls _),by rintro ⟨rfl,rfl⟩; exact integer_calls _⟩
end ENX.Search
