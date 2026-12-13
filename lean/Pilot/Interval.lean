import Pilot.Digit
import Pilot.Exchange

/-! The interval exchange, including the strict last-bit bound.
The hypotheses are local properties of blocks, isolated points and the
configuration after the cutoff. -/
namespace Pilot.Exchange
open Pilot.Digit

def Isolated (M : Rat → Prop) (p : Rat) : Prop := M p ∧ ¬ Limit M p

/-- Give zero the conventional path length 0. At a positive isolated
point the step to its predecessor is 2^(-e), and the right child
has exponent one smaller. -/
structure Precision (M : Rat → Prop) (A : Rat → Rat) (e : Rat → Nat) : Prop where
  zero : e 0 = 0
  step : ∀ {p}, Isolated M p → 0 < p →
    Isolated M (A p) ∧ e p = e (A p) + 1 ∧ Pred M p (p - bit (e p))

/-- l is the first limit strictly above z. -/
def NextLimit (M : Rat → Prop) (z l : Rat) : Prop :=
  z < l ∧ M l ∧ Limit M l ∧ ∀ y, z < y → M y → Limit M y → l ≤ y

variable {M Wall : Rat → Prop} {A cap : Rat → Rat} {e : Rat → Nat}
  {r u v β b x z l p : Rat}

theorem path_length (B : Blocks M A cap Wall) (P : Precision M A e)
    (hp : Isolated M p) (n : Nat) : path A n p = 0 ↔ e p ≤ n := by
  induction n generalizing p with
  | zero =>
    change p = 0 ↔ e p ≤ 0
    constructor
    · intro h; rw [h,P.zero]; omega
    · intro h
      by_cases he : p = 0
      · exact he
      · have := B.nonneg hp.1
        have := (P.step hp (by grind only)).2.1
        omega
  | succ n ih =>
    by_cases h : p = 0
    · have := B.nonneg (B.child hp.1)
      have := B.down hp.1
      have ha : A p = p := by grind only
      change path A n (A p) = 0 ↔ e p ≤ n+1
      rw [ha,ih hp,h,P.zero]
      omega
    · have := B.nonneg hp.1
      obtain ⟨iso,ee,_⟩ := P.step hp (by grind only)
      change path A n (A p) = 0 ↔ e p ≤ n+1
      rw [ih iso,ee]
      omega

theorem path_nonneg (B : Blocks M A cap Wall) (hp : M p) (n : Nat) :
    0 ≤ path A n p := by
  induction n generalizing p with
  | zero => exact B.nonneg hp
  | succ n ih => exact ih (B.child hp)

/-- Section 4 after the cutoff. Here l = x + 2m(x) and z is the base
of v's block. The first-limit hypotheses describe the two local successor
chains. The right child of u is A u. -/
theorem intervalExchange
    (B : Blocks M A cap Wall) (P : Precision M A e)
    (H : Minimal M r u v) (iu : Isolated M u) (ib : Isolated M β)
    (bp : 0 < β) (right : Split M v β b) (bb : β ≤ b)
    (base : z+1 ≤ v) (upper : v < x+1) (cutoff : l < u)
    (nx : NextLimit M x l) (nz : NextLimit M z (β + bit (e β))) :
    β < u ∧ (∀ n, path A (n+1) u ≤ path A n β) ∧
      bit (e β) / 2 < bit (e u) := by
  have omegaPos := bit_pos (e β)
  have top := nz.2.2.2 l (by have := nx.1; grind only) nx.2.1 nx.2.2.1
  have bu : β < u := by grind only
  have up : 0 < u := by grind only
  have uv := H.ordered
  have ur : u < r := by have := H.pair.2.2.2.2; grind only
  have ub : u < β + 1 := by
    have := right.2.2.2.1
    have := right.2.2.2.2
    grind only
  obtain ⟨c,mc,ca,ac,eq⟩ := B.split iu.1 up
  have left : Split M u c (A u) := ⟨mc,B.child iu.1,by grind only,ac,eq⟩
  have forbid := noShift H left right ca bb
  have paths := comparison (A := A) (cap := cap) (Wall := Wall)
    (r := r) ⟨B,H.earlier⟩ iu.1 ib.1 bu ur ub forbid
  refine ⟨bu,paths,?_⟩
  obtain ⟨ia,ee,_⟩ := P.step iu up
  have bz := (path_length B P ib (e β)).mpr (by omega)
  have az : path A (e β) (A u) = 0 :=
    Rat.le_antisymm (by have := paths (e β); grind only) (path_nonneg B ia.1 _)
  have le := bit_mono ((path_length B P ia (e β)).mp az)
  have ne : bit (e (A u)) ≠ bit (e β) := by
    intro he
    have ap := B.nonneg ia.1
    have lt : 0 < A u := by
      by_cases h : A u = 0
      · rw [h,P.zero,bit] at he
        have := (P.step ib bp).2.1
        have hsmall := bit_mono (d := 1) (e := e β) (by omega)
        have hhalf : bit 1 < 1 := by
          have H1 := bit_twice 0
          rw [show bit 0 = 1 by rfl] at H1
          grind only
        grind only
      · grind only
    have pred := (P.step ia lt).2.2.1
    rw [he] at pred
    exact forbid _ omegaPos (by grind only) pred nz.2.1 (by grind only)
  rw [ee]
  have := bit_twice (e (A u))
  have : 2 * (bit (e β) / 2) = bit (e β) := by grind
  grind only

end Pilot.Exchange
