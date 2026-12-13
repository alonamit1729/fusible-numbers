import Std

/-! Choosing the two minima in Section 4 and ruling out a compensating shift.
All numerical variables are rationals. The doubled equation avoids division.
The two strict inequalities are equivalent to |x - y| < 1. -/
namespace Pilot.Exchange

def Split (M : Rat → Prop) (r x y : Rat) : Prop :=
  M x ∧ M y ∧ x < y + 1 ∧ y < x + 1 ∧ 2*r = x+y+1

def Earlier (M : Rat → Prop) (r : Rat) : Prop :=
  ∀ {c d t : Rat}, M c → M d → c < d + 1 → d < c + 1 →
    2*t = c+d+1 → t < r → M t

structure Minimal (M : Rat → Prop) (r u v : Rat) : Prop where
  missing : ¬ M r
  pair : Split M r u v
  ordered : u ≤ v
  earlier : Earlier M r
  least : ∀ {x y}, Split M r x y → x ≤ y → u ≤ x

/-- This only asks for minima of subsets of M, never of its sumset. -/
def OrderedSet (M : Rat → Prop) : Prop :=
  ∀ P : Rat → Prop, (∃ x, M x ∧ P x) →
    ∃ x, M x ∧ P x ∧ ∀ y, M y → P y → x ≤ y

variable {M : Rat → Prop} {r u v a b c β : Rat}

def HasMinSum (M : Rat → Prop) (P : Rat → Rat → Prop) : Prop :=
  ∃ x y, M x ∧ M y ∧ P x y ∧
    ∀ i j, M i → M j → P i j → x+y ≤ i+j

/-- Minimize the first coordinate. Any improvement in the sum must
strictly lower the second coordinate. Apply the argument again to just
those improvements, using well-foundedness in the second coordinate. -/
theorem minimumPair (wo : OrderedSet M) (P : Rat → Rat → Prop)
    (hex : ∃ x y, M x ∧ M y ∧ P x y) : HasMinSum M P := by
  let Bad (d : Rat) := ∃ (Q : Rat → Rat → Prop) (c : Rat),
    M c ∧ Q c d ∧ (∀ i j, M i → M j → Q i j → c ≤ i) ∧ ¬ HasMinSum M Q
  have chooseBad (Q : Rat → Rat → Prop) (ex : ∃ i j, M i ∧ M j ∧ Q i j)
      (f : ¬ HasMinSum M Q) :
      ∃ d, M d ∧ Bad d ∧ ∃ c, M c ∧ Q c d := by
    obtain ⟨i,j,mi,mj,qij⟩ := ex
    obtain ⟨c,mc,⟨d,md,qcd⟩,low⟩ :=
      wo (fun x => ∃ y, M y ∧ Q x y) ⟨i,mi,j,mj,qij⟩
    exact ⟨d,md,⟨Q,c,mc,qcd,fun x y mx my q => low x mx ⟨y,my,q⟩,f⟩,c,mc,qcd⟩
  apply Classical.byContradiction
  intro fail
  obtain ⟨j,mj,bj,_⟩ := chooseBad P hex fail
  obtain ⟨d,md,⟨Q,c,mc,qcd,first,nq⟩,low⟩ := wo Bad ⟨j,mj,bj⟩
  let R := fun i j => Q i j ∧ i+j < c+d
  by_cases ex : ∃ i j, M i ∧ M j ∧ R i j
  · have good : HasMinSum M R := by
      apply Classical.byContradiction
      intro nr
      obtain ⟨y,my,bad,x,mx,qxy,lt⟩ := chooseBad R ex nr
      have := low y my bad
      have := first x y mx my qxy
      grind only
    obtain ⟨x,y,mx,my,⟨qxy,lt⟩,best⟩ := good
    apply nq
    refine ⟨x,y,mx,my,qxy,?_⟩
    intro i j mi mj qij
    by_cases h : i+j < c+d
    · exact best i j mi mj ⟨qij,h⟩
    · grind only
  · apply nq
    refine ⟨c,d,mc,md,qcd,?_⟩
    intro i j mi mj qij
    exact Classical.byContradiction fun h => ex ⟨i,j,mi,mj,qij,Rat.not_le.mp h⟩

/-- If closure fails, obtain both minima, including earlier closure,
without assuming well-ordering of the outputs. -/
theorem chooseMinimal (wo : OrderedSet M)
    (bad : ∃ t x y, Split M t x y ∧ ¬ M t) :
    ∃ t x y, Minimal M t x y := by
  let P := fun x y => ∃ t, Split M t x y ∧ ¬ M t
  obtain ⟨t,x,y,hxy,nt⟩ := bad
  obtain ⟨a,b,ma,mb,⟨w,hw,nw⟩,best⟩ :=
    minimumPair wo P ⟨x,y,hxy.1,hxy.2.1,t,hxy,nt⟩
  have early : Earlier M w := by
    intro i j s mi mj ij ji eq lt
    apply Classical.byContradiction
    intro ns
    have := best i j mi mj ⟨s,⟨mi,mj,ij,ji,eq⟩,ns⟩
    have := hw.2.2.2.2
    grind only
  obtain ⟨u,mu,⟨v,uv⟩,minu⟩ :=
    wo (fun i => ∃ j, Split M w i j) ⟨a,ma,b,hw⟩
  have ord : u ≤ v := by
    obtain ⟨_,mv,lt,gt,eq⟩ := uv
    exact minu v mv ⟨u,mv,mu,gt,lt,by grind only⟩
  exact ⟨w,u,v,nw,uv,ord,early,fun {i j} h _ => minu i h.1 ⟨j,h⟩⟩

/-- A shift would preserve the sum and supply a smaller left input. -/
theorem noShift (H : Minimal M r u v)
    (left : Split M u c a) (right : Split M v β b)
    (ca : c ≤ a) (bb : β ≤ b) :
    ∀ h : Rat, 0 < h → h < 1 → M (a-h) → M (β+h) → β+h < u → False := by
  intro h hp hs ma mb lt
  obtain ⟨mc,_,_,ac,eu⟩ := left
  obtain ⟨_,mb',_,br,ev⟩ := right
  obtain ⟨_,_,_,vu,er⟩ := H.pair
  have uv := H.ordered
  have half : 2*(h/2) = h := by grind
  have ml : M (u-h/2) :=
    H.earlier mc ma (by grind only) (by grind only) (by grind only) (by grind only)
  have mr : M (v+h/2) :=
    H.earlier mb mb' (by grind only) (by grind only) (by grind only) (by grind only)
  have small := H.least (x := u-h/2) (y := v+h/2)
    ⟨ml,mr,by grind only,by grind only,by grind only⟩ (by grind only)
  grind only

end Pilot.Exchange
