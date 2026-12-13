import Results.Emitter
import Results.Frontier
import Results.Ordered

/-! A deterministic compiler from the binary digit test to straight-line
programs, independent of the exhaustive search for minimum size. -/
namespace ENX.Sharing.Emit
open Pilot Pilot.Digit ENX.Scan
variable {P : Code} {V : List Rat} {t x : Rat} {n j k i : Nat}

def produce (t : Rat) (n : Nat) : Nat → Gates
  | 0 => whole (n+1)
  | j+1 =>
    let H := produce t n j
    let r := scan false t n j
    if meets false t (r.x-bit (j+1)) then
      match Scan.append r.top r (j+1) with
      | none => H
      | some _ => stamp H r.top r (j+1) ++ H
    else H

theorem produce_ok (lo : ¬ meets false t (n:Rat)) (hi : meets false t ((n:Rat)+1)) (l : j ≤ k) :
    (produce t n j).length ≤ 2*(n+1)+j*((n+1)*rowCost k) ∧
    Ready (produce t n j) k (scan false t n j) := by
  induction j with
  | zero => simpa only [produce,scan,Nat.zero_mul,Nat.add_zero] using whole_ready k (n+1)
  | succ j ih =>
    obtain ⟨d,u⟩ := ih (by omega)
    obtain ⟨w,e⟩ := scan_ok lo hi j
    rw [produce,scan,step,Nat.succ_mul j]
    split
    · cases eq : Scan.append (scan false t n j).top (scan false t n j) (j+1) with
      | none => exact ⟨by dsimp only; omega,u⟩
      | some b =>
        obtain ⟨z,a⟩ := works _ k _ u w.good w.pos (Nat.le_refl _) (Nat.succ_le_succ w.last) l eq
        have := Nat.mul_le_mul_right (rowCost k) e
        refine ⟨?_,a⟩
        dsimp only
        rw [List.length_append]; simp only [Nat.succ_eq_add_one] at z; omega
    · exact ⟨by omega,u⟩

def localPlan (x : Rat) (n k : Nat) := if x = (n:Rat) then whole n else produce x n k

theorem local_ok (m : Model x) (mesh : OnMesh x k)
    (l : (n:Rat) ≤ x) (hi : x < (n:Rat)+1) :
    (localPlan x n k).length ≤ 2*(n+1)+k*((n+1)*rowCost k) ∧ Holds (localPlan x n k) x := by
  unfold localPlan
  split
  next eq =>
    obtain ⟨b,g⟩ := whole_ready k n
    have w := g.holds
    rw [(whole_ok n).2.1,← eq] at w
    exact ⟨by omega,w⟩
  next eq =>
    have lo : ¬ meets false x (n:Rat) := show ¬ x ≤ _ by grind only
    have up : meets false x ((n:Rat)+1) := Rat.le_of_lt hi
    obtain ⟨b,g⟩ := produce_ok lo up (Nat.le_refl k)
    have best := (scan_ok lo up k).1.weak mesh
    have a := g.holds
    have low : x ≤ (scan false x n k).x := best.2.1
    have high := best.2.2 _ m (show meets false x x from Rat.le_refl)
    rw [show (scan false x n k).x = x by grind only] at a
    exact ⟨b,a⟩

abbrev Program := Code × Nat

def Gives (p : Program) (x : Rat) := ∃ V, Exec p.1 V ∧ V[p.2]? = some x

def assemble (H : Gates) (x : Rat) : Program :=
  let T := table H
  (T.1,(T.2.map Prod.fst).idxOf x)

theorem assemble_ok {H : Gates} (h : Holds H x) :
    Gives (assemble H x) x ∧ (assemble H x).1.length ≤ H.length := by
  obtain ⟨e,l,v,_⟩ := table_ok H
  exact ⟨⟨_,e,address (v _ h)⟩,l⟩

/-- Final translation uses no more rational comparisons. -/
def move (p : Program) : Nat → Program
  | 0 => p
  | d+1 => (List.replicate (2*d+1) (0,0) ++ (p.2,p.2)::p.1,0)

theorem move_ok {p : Program} (h : Gives p x) (d : Nat) :
    Gives (move p d) (x+(d:Rat)) ∧ (move p d).1.length = p.1.length+2*d := by
  cases d with
  | zero => simpa [move,Rat.add_zero] using h
  | succ d =>
    obtain ⟨V,e,u⟩ := h
    obtain ⟨L,f⟩ := peak_extend (e.gate u u (by grind) (by grind)) (2*d+1)
    refine ⟨⟨_,f,?_⟩,by simp [move]; omega⟩
    simp only [move,List.getElem?_cons_zero,Option.some.injEq,Rat.natCast_add,
      Rat.natCast_mul,Rat.natCast_ofNat]
    grind

def construct (x : Rat) (n k : Nat) : Program :=
  let a := min n k
  let d := n-a
  let y := x-(d:Rat)
  move (assemble (localPlan y a k) y) d

theorem construct_ok (m : Model x) (mesh : OnMesh x k)
    (lo : (n:Rat) ≤ x) (hi : x < (n:Rat)+1) :
    Gives (construct x n k) x ∧ (construct x n k).1.length ≤ 2*n+allowance k := by
  let a := min n k
  let d := n-a
  have e : (n:Rat) = (a:Rat)+(d:Rat) := by
    rw [← Rat.natCast_add,show a+d=n by unfold d a; omega]
  have l : (a:Rat) ≤ x-(d:Rat) := by grind only
  have u : x-(d:Rat) < (a:Rat)+1 := by grind only
  have g := mesh.sub (nat_mesh d k)
  have b : Model (x-(d:Rat)) := by
    by_cases h : n ≤ k
    · rwa [show d=0 by unfold d a; omega, show ((0:Nat):Rat)=0 by rfl,show x-0=x by grind only]
    by_cases q : x-(d:Rat) = (a:Rat)
    · rw [q]; exact integer_model _
    exact wide_unit g (by grind only : (a:Rat) < x-(d:Rat)) (Rat.le_of_lt u)
      (by unfold a; omega)
  obtain ⟨v,w⟩ := local_ok b g l u
  obtain ⟨r,z⟩ := assemble_ok w
  obtain ⟨t,y⟩ := move_ok r d
  rw [show x-(d:Rat)+(d:Rat)=x by grind only] at t
  have le : k*((a+1)*rowCost k) ≤ k*((k+1)*rowCost k) := Nat.mul_le_mul_left k (Nat.mul_le_mul_right (rowCost k)
    (Nat.succ_le_succ (show a ≤ k by unfold a; omega)))
  have na : a+d=n := by unfold d a; omega
  refine ⟨t,?_⟩
  unfold construct allowance
  dsimp only
  unfold d a at *
  omega

def generate (x : Rat) : Option Program :=
  if member x then some (construct x x.floor.toNat x.den.log2) else none

theorem generate_ok (x : Rat) :
    (generate x = none ↔ ¬ F x) ∧
    ∀ p, generate x = some p →
      (∃ V, Exec p.1 V ∧ V[p.2]? = some x) ∧ p.1.length ≤ 2*x.floor.toNat+allowance x.den.log2 := by
  unfold generate
  split
  next e =>
    have f := (member_iff _).mp e
    have m := (model_tree _).mpr f
    obtain ⟨l,h⟩ := unit_floor (nonneg m)
    refine ⟨by simp [f],?_⟩
    intro p eq
    cases eq
    exact construct_ok m (den_mesh (den_power (model_dyadic m))) l h
  next e => simp [← member_iff,e]

def replay : Code → Option (List Rat)
  | [] => some [0]
  | g::P => do
    let V ← replay P
    let z ← candidate V g
    return z::V

theorem replay_exact : replay P = some V ↔ Exec P V := by
  constructor
  · induction P generalizing V with
    | nil => intro h; simp [replay] at h; subst V; exact .start
    | cons g P ih =>
      intro h
      cases e : replay P with
      | none => simp [replay,e] at h
      | some U =>
        cases t : candidate U g with
        | none => simp [replay,e,t] at h
        | some z =>
          simp [replay,e,t] at h
          subst V
          exact candidate_ok (ih e) t
  · intro h
    induction h with
    | start => rfl
    | gate _ u v l r ih => simp [replay,ih,candidate,u,v,l,r]

def evaluate (p : Program) : Option Rat := do
  let V ← replay p.1
  V[p.2]?

theorem roundtrip (x : Rat) :
    (generate x).bind evaluate = (if member x then some x else none) := by
  cases h : generate x with
  | none => cases e : member x <;> simp_all [generate]
  | some p =>
    obtain ⟨⟨V,e,v⟩,_⟩ := (generate_ok x).2 p h
    have a : member x = true := by
      by_cases q : member x = true
      · exact q
      simp [generate,q] at h
    simp [evaluate,replay_exact.mpr e,v,a]

end ENX.Sharing.Emit
