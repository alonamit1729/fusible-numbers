import Pilot.Meek
import Pilot.TreeBridge
import Pilot.Terminal
import Pilot.Transfer
import Pilot.Edges
import Pilot.Cutoff
import Pilot.Target
import Pilot.Nesting
import Pilot.Bridge
import Pilot.Floor
import Pilot.Live

/-! A concrete consequence of the model construction, and the conditional
interface between the digit construction and the exchange. -/
namespace Pilot
open Digit Exchange

/-- If the guarded model fails closure, both inputs of a minimal
counterexample must be isolated. No block assumptions enter here. -/
theorem modelObstruction (bad : ¬ ClosedUnderFusion Model) :
    ∃ r u v, Minimal Model r u v ∧ Isolated Model u ∧ Isolated Model v := by
  have ex : ∃ t x y, Split Model t x y ∧ ¬ Model t := by
    apply Classical.byContradiction
    intro h
    apply bad
    intro t x y pair
    exact Classical.byContradiction fun nt => h ⟨t,x,y,pair,nt⟩
  obtain ⟨r,u,v,H⟩ := modelMinimal ex
  have swap : Split Model r v u := by
    obtain ⟨mu,mv,uv,vu,eq⟩ := H.pair
    exact ⟨mv,mu,vu,uv,by grind only⟩
  exact ⟨r,u,v,H,missing_isolated modelClosed H.missing H.earlier H.pair,
    missing_isolated modelClosed H.missing H.earlier swap⟩

/-- Section 4 in abstract form, instantiated in Digit.concreteExchange. The inequality on r
is r < x + 1 + m(x) when l = x + 2m(x). No bound on n is imposed. -/
theorem modelExchange {A cap : Rat → Rat} {Wall : Rat → Prop} {e : Rat → Nat}
    {r u v β b x z l : Rat}
    (B : Blocks Model A cap Wall) (P : Precision Model A e)
    (H : Minimal Model r u v)
    (ib : Isolated Model β) (bp : 0 < β)
    (right : Split Model v β b) (bb : β ≤ b)
    (base : z+1 ≤ v) (upper : 2*r < x+l+2) (cutoff : l < u)
    (nx : NextLimit Model x l) (nz : NextLimit Model z (β + bit (e β))) :
    β < u ∧ (∀ n, path A (n+1) u ≤ path A n β) ∧
      bit (e β) / 2 < bit (e u) := by
  have iu := missing_isolated modelClosed H.missing H.earlier H.pair
  have eq := H.pair.2.2.2.2
  exact intervalExchange B P H iu ib bp right bb base (by grind only) cutoff nx nz

/-- Equality and the literal successor formulation are equivalent. -/
theorem conjecture_iff_model :
    Conjecture71 ↔ ∀ t, Model t ↔ Fusible t :=
  conjecture_iff_closure.trans model_eq_iff_closure.symm

/-- The remaining branches of a possible failure. No cutoff, precision,
ordering, or earlier closure premise is needed as input here. -/
theorem obstruction_of_failure (bad : ¬ Conjecture71) :
    ∃ r u v, Minimal Model r u v ∧ Isolated Model u ∧ Isolated Model v ∧
    ∃ B : Cell, B.Contains r ∧ B.left < r ∧ ¬ Model (A r) ∧
     ((∃ j, u = chain B.base B.k (j+1) ∧ B.k+(j+1) ≠ B.d) ∨
      (B.base + bit B.k < u ∧ ∃ D : Cell, D.Contains v ∧ D.fixed < u ∧
       (∀ n, path A (n+1) u ≤ path A n D.fixed) ∧ bit (D.d+1) < bit (exponent u))) := by
  obtain ⟨r,u,v,H,iu,iv⟩ := modelObstruction (fun h => bad (conjecture_of_closure h))
  exact ⟨r,u,v,H,iu,iv,alternatives H⟩

end Pilot

namespace Pilot
open Digit Exchange

/-- The remaining task is to rule out the projected configuration.
This theorem keeps the actual missing output and the precise grid
and path hypotheses available for the descent. -/
theorem projected_failure (bad : ¬ Conjecture71) :
    ∃ (B D : Cell) (r u v Q y c : Rat), Projection B D r u v Q y c := by
  obtain ⟨r,u,v,H,_,_⟩ := modelObstruction (fun h => bad (conjecture_of_closure h))
  obtain ⟨B,hr,_⟩ := missing_cell H
  obtain ⟨D,Q,y,c,P⟩ := projection H B hr
  exact ⟨B,D,r,u,v,Q,y,c,P⟩

end Pilot

namespace Pilot
open Digit Exchange

/-- No counterexample to closure exists. Only closure at strictly
earlier outputs was available in the minimal-counterexample argument. -/
theorem modelClosure : ClosedUnderFusion Model := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨r,u,v,H,_,_⟩ := modelObstruction bad
  obtain ⟨B,hr,_⟩ := missing_cell H
  obtain ⟨D,Q,y,c,P⟩ := projection H B hr
  exact P.start.impossible

theorem model_eq_fusible (t : Rat) : Model t ↔ Fusible t :=
  model_eq_iff_closure.mpr modelClosure t

/-- Erickson–Nivasch–Xu, Conjecture 7.1, with n = j+1. -/
theorem conjecture71 : Conjecture71 := conjecture_of_closure modelClosure

end Pilot

namespace Pilot
open Digit Exchange

/-- The gap premise is inhabited at every fusible number. The actual
successors exist independently of any choice of interval point r. -/
theorem fusible_gap_and_steps {x : Rat} (fx : Fusible x) :
    (∃ m, HasGap Fusible x m) ∧ ∀ n, ∃ a, Steps Fusible x n a := by
  obtain ⟨k,g⟩ := gap_exists ((model_eq_fusible x).mpr fx)
  refine ⟨⟨bit (k+1),fx,bit_pos _,model_subset_fusible g.1.1,?_⟩,?_⟩
  · intro y fy lt
    exact g.1.le ((model_eq_fusible y).mpr fy) lt
  · intro n
    exact ⟨_,chain_steps g model_subset_fusible (fun t ft _ => (model_eq_fusible t).mpr ft) n⟩

/-- A second presentation. Take any actual successor y and any
(j+1)-st successor a. Specify the interval using y, and state the
conclusion directly as a strict legal fusion with value r. -/
theorem sectionSeven {x y a r : Rat} {j : Nat} (fx : Fusible x) (fy : Fusible y)
    (xy : x < y) (least : ∀ t, Fusible t → x < t → y ≤ t)
    (sa : Steps Fusible x (j+1) a) (fr : Fusible r)
    (lo : y+1-(y-x)/(2:Rat)^j ≤ r) (hi : r < y+1-(y-x)/(2:Rat)^(j+1)) :
    ∃ z, Fusible z ∧ x+1-(y-x)/(2:Rat)^j ≤ z ∧ z < x+1 ∧
      a < z+1 ∧ z < a+1 ∧ r = (a+z+1)/2 := by
  have eq : x+(y-x) = y := by grind only
  have gap : HasGap Fusible x (y-x) := ⟨fx,by grind only,by rwa [eq],by rwa [eq]⟩
  have half : (y-x)/(2:Rat)^(j+1) = (y-x)/(2:Rat)^j/2 := by
    rw [Rat.pow_succ]; grind
  rw [half] at hi
  obtain ⟨b,z,sb,⟨_,fz,bz,zb,val⟩,zl,zh⟩ :=
    conjecture71 x (y-x) gap j r fr (by grind only) (by grind only)
  have := sa.unique sb
  exact ⟨z,fz,zl,zh,by grind only,by grind only,by grind⟩

end Pilot

/-- Section 7 with the finite-tree statement from the Init-only file. -/
theorem ENX.every_fusible_is_meek : ENX.Statement :=
  ENX.statement_iff.mpr Pilot.conjecture71

namespace Pilot
open Digit

theorem model_eq_meek : ∀ r, Model r ↔ Meek r :=
  equality_by_initial_segment modelClosure (S := Fusible)
    (fun _ h => meek_fusible h) (fun _ h => h) Meek.base (fun _ _ _ => Meek.join)

theorem every_fusible_is_meek (r : Rat) : Fusible r ↔ Meek r :=
  (model_eq_fusible r).symm.trans (model_eq_meek r)

theorem internal_meek {X : Rat → Prop} (sub : ∀ t, X t → Fusible t)
    (base : ∀ j, X (1-bit j))
    (build : ∀ r a z, X a → X z → Allowed X r a z → X r) :
    ∀ r, Model r ↔ X r :=
  equality_by_initial_segment modelClosure (fun _ h => h) sub base build

end Pilot
