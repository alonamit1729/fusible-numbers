import Pilot.Floor
import Pilot.Transition
import Pilot.Order
import Pilot.Interval

/-! Successors of the guarded model, without any assumption on fusion. -/
namespace Pilot.Digit
open Pilot.Exchange

def Succ (x y : Rat) : Prop := Model y ∧ Pred Model y x

variable {x y z : Rat}

theorem nonneg (h : Model x) : 0 ≤ x := (stage_bounds h.choose_spec).1

theorem Succ.le (h : Succ x y) (mz : Model z) (lt : x < z) : y ≤ z := by
  by_cases a : z < y
  · have := h.2.2.2 z mz a
    grind only
  · grind only

theorem Succ.unique (h : Succ x y) (g : Succ x z) : y = z :=
  Rat.le_antisymm (h.le g.1 g.2.2.1) (g.le h.1 h.2.2.1)

theorem succ_exists (mx : Model x) : ∃ y, Succ x y := by
  obtain ⟨y,my,lt,best⟩ :=
    modelOrdered (fun z => x < z) ⟨_,model_add_one mx,by grind only⟩
  refine ⟨y,my,mx,lt,?_⟩
  intro z mz zy
  by_cases h : x < z
  · have := best z mz h
    grind only
  · grind only

/-- Every positive isolated endpoint has a nonempty accepted deficit. -/
theorem isolatedWord (mx : Model x) (pos : 0 < x) (iso : ¬ Limit Model x) :
    ∃ (n : Nat) (u : List Nat) (d : Nat),
      Valid 1 (u ++ [d+1]) ∧ Accept Model n (u ++ [d+1]) ∧
      x = (n:Rat) + 1 - value (u ++ [d+1]) := by
  obtain ⟨n,hn⟩ := mx
  induction n with
  | zero => rw [Stage] at hn; grind only
  | succ n ih =>
    rw [Stage] at hn
    rcases hn with h | ⟨w,hw,ha,eq⟩
    · exact ih h
    rcases last_cases w with rfl | ⟨u,d,rfl⟩
    · rw [value] at eq
      have h : x = (n:Rat)+1 := by grind only
      exact False.elim (iso (h.symm ▸ integer_limit n))
    cases d with
    | zero => have := (valid_last hw).1; omega
    | succ d => exact ⟨n,u,d,hw,stage_test.mp ha,eq⟩

/-- If a sibling admits a further bit, the original digit can also
be followed by one. Its state before the last reading was positive. -/
private theorem change_penultimate {a : Rat} {p k d e j : Nat} {u v : List Nat}
    (ma : Model a) (pk : p ≤ k) (mesh : OnMesh a (k-p))
    (hv : Valid (k+1) (u ++ [d]))
    (run : Run Model a p (u ++ e :: j :: v)) :
    Run Model a p (u ++ [d,d+1]) := by
  induction u generalizing a p k with
  | nil =>
    rw [List.nil_append,Run] at run
    have pos := (run.resolve_left (by simp)).1
    obtain ⟨b,q,_,_,_,_,_,step⟩ := safeStep ma pos pk (d := d) hv.1 mesh
    exact (step [d+1]).mpr (Or.inl rfl)
  | cons i is ih =>
    rw [List.cons_append] at run ⊢
    have pos : 0 < a := by
      rw [Run] at run
      exact (run.resolve_left (by simp)).1
    obtain ⟨b,q,mb,_,qi,bm,_,step⟩ := safeStep ma pos pk (d := i) hv.1 mesh
    exact (step _).mpr (ih mb qi bm hv.2 ((step _).mp run))

/-- All finer siblings of an isolated endpoint are isolated.
A point in the open interval below such a sibling would extend its word. -/
theorem sibling {n d e : Nat} {u : List Nat}
    (hw : Valid 1 (u ++ [d])) (ha : Accept Model n (u ++ [d]))
    (iso : ¬ Limit Model ((n:Rat)+1-value (u ++ [d]))) (de : d ≤ e) :
    Succ ((n:Rat)+1-value (u ++ [e])-bit e) ((n:Rat)+1-value (u ++ [e])) := by
  have hv := (valid_finer hw de).2
  have hr : Accept Model n (u ++ [e]) := replace_tail ha e
  have := bit_pos e
  refine ⟨(integer_test n hv).mpr hr, predecessorCandidate hv hr,by grind only,?_⟩
  intro z mz lt
  apply Classical.byContradiction
  intro h
  have bound := carryBound (k := 0) hv hr
  rw [bit] at bound
  have := value_nonneg (u ++ [e])
  obtain ⟨v,vv,rv,eq⟩ := (unit_iff (n := n)).mpr ⟨mz,by grind only⟩
  obtain ⟨j,js,rfl⟩ := interiorExtension (k := 0) hv hr vv (by grind only) (by grind only)
  rw [List.append_assoc,List.singleton_append] at rv
  have m0 : OnMesh (n:Rat) (0-0) := by
    simpa [Rat.intCast_natCast] using OnMesh.integer (n:Int) 0
  have ext := change_penultimate (k := 0) (p := 0) (integer_model n)
    (Nat.le_refl _) m0 hw rv
  have val : Valid 1 ((u ++ [d]) ++ [d+1]) := by
    rw [List.append_assoc,List.singleton_append]
    exact valid_extend hw ⟨Nat.le_refl _,True.intro⟩
  apply iso
  apply (prefix_limit val ?_).2
  rw [List.append_assoc,List.singleton_append]
  exact ext


/-- The gap is a single bit and its lower endpoint lies on the grid
of twice the width. No explicit successor function is needed. -/
def Gap (x : Rat) (k : Nat) : Prop :=
  Succ x (x + bit (k+1)) ∧ OnMesh x k

theorem Succ.gap (s : Succ x y) : ∃ k, Gap x k ∧ y = x + bit (k+1) := by
  have pos : 0 < y := by have := nonneg s.2.1; have := s.2.2.1; grind only
  have iso := pred_not_limit s.2
  obtain ⟨n,u,k,hw,ha,eq⟩ := isolatedWord s.1 pos iso
  have low := pred_unique s.2 (by rw [eq] at iso ⊢; exact isolatedPredecessor hw ha iso :
    Pred Model y (y - bit (k+1)))
  have hi : OnMesh ((n:Rat)+1) k := by
    simpa [Rat.intCast_natCast] using OnMesh.integer ((n:Int)+1) k
  have al := (hi.sub (stem_mesh hw)).sub (OnMesh.bit_self k)
  have e : y = x + bit (k+1) := by grind only
  refine ⟨k,⟨e ▸ s,?_⟩,e⟩
  rw [value_append,value,value] at eq
  have := bit_twice k
  rw [show x = (n:Rat)+1-value u-bit k by grind only]
  exact al

theorem gap_exists (mx : Model x) : ∃ k, Gap x k := by
  obtain ⟨y,s⟩ := succ_exists mx
  obtain ⟨k,g,_⟩ := s.gap
  exact ⟨k,g⟩

theorem bit_lt {i j : Nat} (h : i < j) : bit j < bit i := by
  have := bit_mono (d := i+1) (e := j) h
  have := bit_twice i
  have := bit_pos (i+1)
  grind only

theorem bit_inj {i j : Nat} (eq : bit i = bit j) : i = j := by
  by_cases a : i < j
  · have := bit_lt a; grind only
  by_cases b : j < i
  · have := bit_lt b; grind only
  omega

variable {k : Nat}

theorem Gap.unique {j : Nat} (g : Gap x k) (h : Gap x j) : k = j := by
  have := g.1.unique h.1
  have := bit_inj (i := k+1) (j := j+1) (by grind only)
  omega

theorem Gap.halve (g : Gap x k) : Gap (x + bit (k+1)) (k+1) := by
  let y := x + bit (k+1)
  have s : Succ x y := g.1
  have iso := pred_not_limit s.2
  have pos : 0 < y := by have := nonneg s.2.1; have := s.2.2.1; grind only
  obtain ⟨n,u,d,hw,ha,eq⟩ := isolatedWord s.1 pos iso
  have low := pred_unique s.2 (by rw [eq] at iso ⊢; exact isolatedPredecessor hw ha iso :
    Pred Model y (y - bit (d+1)))
  have h : bit (d+1) = bit (k+1) := by unfold y at low; grind only
  have hd := bit_inj h
  have : d = k := by omega
  subst d
  rw [eq] at iso
  have step := sibling (e := k+2) hw ha iso (by omega)
  have half := bit_twice (k+1)
  rw [value_append,value,value] at eq step
  have ts : (n:Rat)+1-(value u+(bit (k+2)+0)) = y+bit (k+2) := by grind only
  rw [ts,show y+bit (k+2)-bit (k+2)=y by grind only] at step
  exact ⟨step,(g.2.finer (Nat.le_succ _)).add (OnMesh.bit_self _)⟩

/-- Consecutive successor gaps halve everywhere. -/
theorem Succ.halve (s : Succ x y) (t : Succ y z) : 2*(z-y) = y-x := by
  obtain ⟨k,g,rfl⟩ := s.gap
  have := t.unique g.halve.1
  have := bit_twice (k+1)
  grind only

/-- The j-th point, counting x as point zero. -/
def chain (x : Rat) (k j : Nat) := x + bit k - bit (k+j)

theorem chain_zero : chain x k 0 = x := by unfold chain; grind only

theorem chain_add (x : Rat) (k j : Nat) :
    chain x k (j+1) = chain x k j + bit (k+j+1) := by
  unfold chain
  rw [← Nat.add_assoc]
  have := bit_twice (k+j)
  grind only

theorem Gap.chain_gap (g : Gap x k) (j : Nat) : Gap (chain x k j) (k+j) := by
  induction j with
  | zero => rw [chain_zero]; exact g
  | succ j ih => rw [chain_add,← Nat.add_assoc]; exact ih.halve

theorem Gap.chain_succ (g : Gap x k) (j : Nat) :
    Succ (chain x k j) (chain x k (j+1)) := by
  rw [chain_add]
  exact (g.chain_gap j).1

theorem Gap.cofinal (g : Gap x k) {t : Rat} (h : t < x+bit k) :
    ∃ j, t < chain x k j ∧ chain x k j < x+bit k ∧ Model (chain x k j) := by
  obtain ⟨d,_,lt⟩ := fine_bit (ε := x+bit k-t) (by grind only) k
  have := bit_mono (show d ≤ k+d by omega)
  have := bit_pos (k+d)
  exact ⟨d,by unfold chain; grind only,by unfold chain; grind only,
    (g.chain_succ d).2.1⟩


theorem Gap.nextLimit (g : Gap x k) : NextLimit Model x (x+bit k) := by
  have lim : Limit Model (x+bit k) := by
    intro t h
    obtain ⟨j,lt,up,m⟩ := g.cofinal h
    exact ⟨_,m,lt,up⟩
  refine ⟨by have := bit_pos k; grind only, modelClosed lim,lim,?_⟩
  intro t xt _ ht
  by_cases lt : t < x+bit k
  · obtain ⟨j,gt,_⟩ := g.cofinal lt
    have before : ∀ i, chain x k i < t := by
      intro i
      induction i with
      | zero => rw [chain_zero]; exact xt
      | succ i ih =>
        obtain ⟨b,mb,bi,bt⟩ := ht _ ih
        have := (g.chain_succ i).le mb bi
        grind only
    have := before j
    grind only
  · grind only

theorem Gap.exhaust (g : Gap x k) (my : Model y) (lo : x ≤ y)
    (hi : y < x+bit k) : ∃ i, y = chain x k i := by
  obtain ⟨j,gt,_⟩ := g.cofinal hi
  apply Classical.byContradiction
  intro no
  have before : ∀ i, chain x k i < y := by
    intro i
    have ne : y ≠ chain x k i := fun e => no ⟨i,e⟩
    induction i with
    | zero => rw [chain_zero] at ne ⊢; grind only
    | succ i ih =>
      have ne' : y ≠ chain x k i := fun e => no ⟨i,e⟩
      have := (g.chain_succ i).le my (ih ne')
      grind only
  have := before j
  grind only

/-- A closed formula using the actual first gap, with j=0 at the
first successor. -/
theorem chain_formula (x : Rat) (k : Nat) (j : Nat) :
    chain x k (j+1) = x + 2*bit (k+1) - bit (k+1) / (2:Rat)^j := by
  have e : bit (k+(j+1)) = bit (k+1) / (2:Rat)^j := by
    induction j with
    | zero => rw [Rat.pow_zero]; grind
    | succ j ih =>
      rw [← Nat.add_assoc k (j+1) 1, bit, ih, Rat.pow_succ]
      grind
  unfold chain
  rw [e]
  have := bit_twice k
  grind only

end Pilot.Digit
