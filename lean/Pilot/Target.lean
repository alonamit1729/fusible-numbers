import Pilot.WellOrder
import Pilot.Application

/-! A rational statement of the target, using the ordinary fusible
set's own successors. Its implication from closure uses no hypothesis
about the ordering of Fusible. The converse uses well-ordering as
proved in Pilot.WellOrder. -/
namespace Pilot
open Digit Exchange

def HasGap (S : Rat → Prop) (x m : Rat) : Prop :=
  S x ∧ 0 < m ∧ S (x+m) ∧ ∀ y, S y → x < y → x+m ≤ y

/-- Starting at x, take n immediate successors in S. -/
def Steps (S : Rat → Prop) (x : Rat) : Nat → Rat → Prop
  | 0, a => S x ∧ a = x
  | n+1, a => ∃ b, Steps S x n b ∧ S a ∧ Pred S a b

theorem Steps.unique {S : Rat → Prop} {x a b : Rat} {n : Nat}
    (h : Steps S x n a) (g : Steps S x n b) : a = b := by
  induction n generalizing a b with
  | zero => rw [Steps] at h g; exact h.2.trans g.2.symm
  | succ n ih =>
    rw [Steps] at h g
    obtain ⟨i,hi,ma,_,ia,bestA⟩ := h
    obtain ⟨j,hj,mb,_,jb,bestB⟩ := g
    have := ih hi hj
    by_cases lt : a < b
    · have := bestB _ ma lt; grind only
    by_cases gt : b < a
    · have := bestA _ mb gt; grind only
    grind only

/-- Agreement strictly below x+1 suffices to identify every finite
successor of x. This avoids using the conjecture to identify successors. -/
theorem chain_steps {S : Rat → Prop} {x : Rat} {k : Nat} (g : Gap x k)
    (incl : ∀ {t}, Model t → S t) (low : ∀ t, S t → t < x+1 → Model t)
    (n : Nat) : Steps S x n (chain x k n) := by
  induction n with
  | zero => rw [Steps]; exact ⟨incl g.1.2.1,chain_zero⟩
  | succ n ih =>
    rw [Steps]
    have s := g.chain_succ n
    refine ⟨_,ih,incl s.1,incl s.2.1,s.2.2.1,?_⟩
    intro y sy lt
    apply s.2.2.2 _ _ lt
    apply low _ sy
    have a := bit_mono (Nat.zero_le k)
    rw [bit] at a
    have := bit_pos (k+(n+1))
    unfold chain at lt
    grind only

def Prescribed (S : Rat → Prop) : Prop :=
  ∀ x m, HasGap S x m → ∀ (j : Nat) (r : Rat), S r →
    let w := m / (2:Rat)^j
    x+1+m-w ≤ r → r < x+1+m-w/2 →
      ∃ a z, Steps S x (j+1) a ∧ Split S r a z ∧ x+1-w ≤ z ∧ z < x+1

def Conjecture71 : Prop := Prescribed Fusible

theorem width (k j : Nat) :
    bit (k+1) / (2:Rat)^j = bit (k+(j+1)) := by
  have h := chain_formula 0 k j
  unfold chain at h
  have := bit_twice k
  grind only

theorem model_prescribed : Prescribed Model := by
  intro x m gm j r mr w lo hi
  obtain ⟨k,g⟩ := gap_exists gm.1
  have em : m = bit (k+1) := by
    have := g.1.le gm.2.2.1 (by have := gm.2.1; grind only)
    have := gm.2.2.2 _ g.1.1 g.1.2.2.1
    grind only
  let B : Cell := ⟨x,k,k+(j+1),g,by omega⟩
  have ew : w = bit B.d := by unfold w; rw [em]; exact width k j
  have et : B.top = x+1+m := by change x+bit (k+1)+1 = _; grind only
  have ef : B.fixed = x+2*m-w := by
    change x+bit k-bit B.d = _
    have := bit_twice k
    grind only
  have h : B.Contains r := by
    have := bit_twice B.d
    unfold Cell.Contains Cell.left Cell.edge
    grind
  have range := B.range h
  change x+1-bit B.d ≤ B.child r ∧ B.child r < x+1 at range
  have := B.strict h
  have steps : Steps Model x (j+1) B.fixed := by
    rw [ef,em]
    have wdef : w = bit (k+1) / (2:Rat)^j := by unfold w; rw [em]
    rw [wdef,← chain_formula]
    exact chain_steps g (fun h => h) (fun _ h _ => h) _
  exact ⟨B.fixed,B.child r,steps,⟨B.fixed_mem,(B.affine h).mp mr,by grind only,this.2,
    by unfold Cell.child; grind only⟩,by grind only⟩

theorem conjecture_of_closure (closed : ClosedUnderFusion Model) : Conjecture71 := by
  have eq : Model = Fusible := funext fun x => propext (model_eq_iff_closure.mpr closed x)
  unfold Conjecture71
  rw [← eq]
  exact model_prescribed

theorem closure_of_conjecture (wo : OrderedSet Fusible) (c : Conjecture71) :
    ClosedUnderFusion Model := by
  apply Classical.byContradiction
  intro bad
  have ex : ∃ r, Fusible r ∧ ¬ Model r := by
    apply Classical.byContradiction
    intro no
    apply bad
    apply model_eq_iff_closure.mp
    intro t
    exact ⟨model_subset_fusible,fun ft => Classical.byContradiction (fun nt => no ⟨t,ft,nt⟩)⟩
  obtain ⟨r,fr,nr,least⟩ := wo (fun t => ¬ Model t) ex
  have lower : ∀ z, Fusible z → z < r → Model z := by
    intro z fz lt
    apply Classical.byContradiction
    intro nz
    have := least z fz nz
    grind only
  have big : 1 < r := by
    by_cases le : r ≤ 1
    · apply False.elim
      apply nr
      have repr : ∀ t, Fusible t → t = 0 ∨ ∃ a b, Split Fusible t a b := by
        intro t ft
        cases ft with
        | zero => exact .inl rfl
        | fuse a b fa fb ab ba => exact .inr ⟨a,b,fa,fb,ab,ba,by grind⟩
      rcases repr r fr with h | ⟨a,b,fa,fb,ab,ba,e⟩
      · rw [h]; exact zero_model
      have ma := lower _ fa (by grind only)
      have mb := lower _ fb (by grind only)
      by_cases h : a ≤ b
      · exact small_fusion ⟨ma,mb,ab,ba,e⟩ h le
      · exact small_fusion (u := b) (v := a) ⟨mb,ma,ba,ab,by grind only⟩ (by grind only) le
    · grind only
  obtain ⟨B,h⟩ := Cell.exists_cell (show 1 ≤ r by grind only)
  have low := (B.bounds h).1
  have gm : HasGap Fusible B.base (bit (B.k+1)) := by
    refine ⟨model_subset_fusible B.base_mem,bit_pos _,model_subset_fusible B.g.1.1,?_⟩
    intro y fy hy
    by_cases lt : y < r
    · exact B.g.1.le (lower _ fy lt) hy
    · have a := bit_mono (Nat.zero_le (B.k+1))
      rw [bit] at a
      grind only
  let j := B.d-(B.k+1)
  have ew : bit (B.k+1) / (2:Rat)^j = bit B.d := by
    rw [width,show B.k+(j+1) = B.d by unfold j; have := B.kd; omega]
  have ht := h
  unfold Cell.Contains Cell.left Cell.edge Cell.top at ht
  have := bit_twice B.d
  obtain ⟨a,z,sa,sz,_,zu⟩ := c _ _ gm j r fr (by grind only) (by grind)
  have mz := lower z sz.2.1 (by grind only)
  have eq := sz.2.2.2.2
  have steps := chain_steps (S := Fusible) B.g model_subset_fusible
    (fun t ft lt => lower _ ft (by grind only)) (j+1)
  have ea := sa.unique steps
  rw [chain_formula,ew] at ea
  have := bit_twice B.k
  have ez : B.child r = z := by unfold Cell.child Cell.fixed; grind only
  exact nr ((B.affine h).mpr (ez.symm ▸ mz))

theorem conjecture_iff_closure :
    Conjecture71 ↔ ClosedUnderFusion Model :=
  ⟨closure_of_conjecture fusibleOrdered,conjecture_of_closure⟩

end Pilot
