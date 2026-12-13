import Results.Peel
import Results.Frontier

/-! Exact minimization with a finite search depending on fractional
precision only.  We store a repeated sequence of self-fusions by count. -/
namespace ENX.Sharing
open Pilot Pilot.Digit ENX.Scan
variable {P : Code} {V : List Rat} {x r : Rat} {k m n u : Nat}

theorem Optimal.head (o : Optimal x P.length) (e : Exec P V) (v : x ∈ V) :
    ∃ L, V = x::L := by
  cases e with
  | start => simp at v; simp [v]
  | gate f _ _ _ _ =>
    rcases List.mem_cons.mp v with q|q
    · simp [q]
    have := o.2 _ _ f q
    simp at this; omega

theorem Optimal.bound (o : Optimal x m) (mesh : OnMesh x k)
    (lo : (n:Rat) ≤ x) (hi : x < (n:Rat)+1) :
    m ≤ 2*n+allowance k := by
  obtain ⟨P,V,e,v,_⟩ := o.1
  obtain ⟨Q,W,f,w,h⟩ := shared_code ((model_tree _).mpr (e.bounds v).1) mesh lo hi
  exact Nat.le_trans (o.2 _ _ f w) h

def cutoff (k : Nat) := 3*allowance k / 2

theorem cutoff_le (k : Nat) : k ≤ cutoff k ∧ 2*cutoff k ≤ 3*allowance k ∧
    3*allowance k < 2*cutoff k+3 := by
  unfold cutoff
  rw [allowance_eq]
  omega

/-- Unconditional threshold on a whole grid, without a supplied program. -/
theorem stable_grid (mesh : OnMesh x k) (lo : (n:Rat) ≤ x) (hi : x < (n:Rat)+1)
    (large : cutoff k ≤ n) :
    ∃ m, m ≤ 2*n+allowance k ∧ ∀ d : Nat, Optimal (x+(d:Rat)/2) (m+d) := by
  have model : Model x := by
    by_cases eq : x = (n:Rat)
    · rw [eq]; exact integer_model _
    exact wide_unit mesh (by grind only : (n:Rat) < x) (Rat.le_of_lt hi)
      (Nat.le_trans (cutoff_le _).1 large)
  have f := (model_tree _).mp model
  cases s : shortest x with
  | none => exact False.elim (((shortest_correct x).1.mp s) f)
  | some P =>
    have o := ((shortest_correct x).2 _ s).2
    have b := o.bound mesh lo hi
    refine ⟨_,b,o.ray ?_⟩
    have t := (cutoff_le k).2.2
    have v := Rat.natCast_lt_natCast.mpr (show 3*P.length < 8*n+3 by omega)
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at v
    grind only

/-- Run an exact search only at a small translate of the fractional part.
Accept it when the ray criterion holds or it is already the target. -/
def probe (r : Rat) (n u : Nat) : Option (Code × Nat) := do
  let P ← shortest (r+(u:Rat))
  if u = n ∨ 3*(P.length:Rat) < 8*(r+(u:Rat))+3 then
    some (P,2*(n-u))
  else none

def expand (p : Code × Nat) : Code := List.replicate p.2 (0,0) ++ p.1

def Best (p : Code × Nat) (x : Rat) (k : Nat) : Prop :=
  p.1.length ≤ 4*allowance k ∧
  (∃ L, Exec (expand p) (x::L)) ∧ Optimal x (p.1.length+p.2)

theorem probe_ok {p : Code × Nat} (mesh : OnMesh r k) (lo : 0 ≤ r) (hi : r < 1)
    (a : u ≤ min n (cutoff k)) (h : probe r n u = some p) :
    Best p (r+(n:Rat)) k := by
  cases s : shortest (r+(u:Rat)) with
  | none => simp [probe,s] at h
  | some P =>
    obtain ⟨⟨V,e,v⟩,o⟩ := (shortest_correct _).2 _ s
    obtain ⟨L,rfl⟩ := o.head e v
    have b := o.bound (mesh.add (nat_mesh u k)) (by grind only : (u:Rat) ≤ r+u) (by grind only)
    have t := (cutoff_le k).2.1
    have eq : r+(u:Rat)+((2*(n-u):Nat):Rat)/2 = r+(n:Rat) := by
      have na : (u:Rat)+((n-u:Nat):Rat) = (n:Rat) := by
        rw [← Rat.natCast_add,show u+(n-u)=n by omega]
      rw [Rat.natCast_mul,Rat.natCast_ofNat]
      grind only
    simp only [probe,s,bind,Option.bind] at h
    split at h
    · rename_i cond
      cases h
      refine ⟨show P.length ≤ 4*allowance k by omega,?_,?_⟩
      · have := peak_extend e (2*(n-u))
        rw [eq] at this
        exact this
      rcases cond with rfl|fast
      · simpa using o
      have := o.ray fast (2*(n-u))
      rw [eq] at this
      exact this
    cases h

theorem probe_exists (mesh : OnMesh r k) (lo : 0 ≤ r) (hi : r < 1)
    (f : F (r+(n:Rat))) : probe r n (min n (cutoff k)) ≠ none := by
  by_cases q : n ≤ cutoff k
  · rw [Nat.min_eq_left q]
    cases s : shortest (r+(n:Rat)) with
    | none => exact ((shortest_correct _).1.mp s f).elim
    | some P => simp [probe,s]
  rw [Nat.min_eq_right (by omega : cutoff k ≤ n)]
  obtain ⟨m,b,t⟩ := stable_grid (mesh.add (nat_mesh (cutoff k) k))
    (by grind only : (cutoff k:Rat) ≤ r+(cutoff k:Rat)) (by grind only) (Nat.le_refl _)
  have o := t 0
  rw [show r+(cutoff k:Rat)+((0:Nat):Rat)/2=r+(cutoff k:Rat) by grind, Nat.add_zero] at o
  obtain ⟨Q,W,g,w,_⟩ := o.1
  cases s : shortest (r+(cutoff k:Rat)) with
  | none => exact ((shortest_correct _).1.mp s (g.bounds w).1).elim
  | some P =>
    have h := ((shortest_correct _).2 _ s).2
    have b' := h.bound (mesh.add (nat_mesh (cutoff k) k))
      (by grind only : (cutoff k:Rat) ≤ r+(cutoff k:Rat)) (by grind only)
    have u := (cutoff_le k).2.2
    have v := Rat.natCast_lt_natCast.mpr (show 3*P.length < 8*cutoff k+3 by omega)
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at v
    have g' : 3*(P.length:Rat) < 8*(r+(cutoff k:Rat))+3 := by grind only
    simp [probe,s,g']

def packed (x : Rat) : Option (Code × Nat) :=
  if member x then
    let n := x.floor.toNat
    (List.range (min n (cutoff x.den.log2)+1)).findSome? (probe (x-(n:Rat)) n)
  else none

theorem packed_ok (x : Rat) :
    (packed x = none ↔ ¬ F x) ∧ ∀ p, packed x = some p → Best p x x.den.log2 := by
  unfold packed
  split
  next a =>
    have f := (member_iff _).mp a
    have m := (model_tree _).mpr f
    obtain ⟨l,h⟩ := unit_floor (nonneg m)
    let n := x.floor.toNat
    let r := x-(n:Rat)
    have mesh : OnMesh r x.den.log2 :=
      (den_mesh (den_power (model_dyadic m))).sub (nat_mesh n _)
    have lo : 0 ≤ r := by unfold r n; grind only
    have hi : r < 1 := by unfold r n; grind only
    have eq : r+(n:Rat) = x := by unfold r; grind only
    constructor
    · refine ⟨fun no => ?_,fun bad => (bad f).elim⟩
      have b := List.findSome?_eq_none_iff.mp no _ (List.mem_range.mpr (Nat.lt_succ_self _))
      exact (probe_exists (n:=n) mesh lo hi (by rwa [eq]) b).elim
    intro p s
    obtain ⟨_,u,_,w,t,_⟩ := List.findSome?_eq_some_iff.mp s
    have mem : u ∈ List.range (min n (cutoff x.den.log2)+1) := by unfold n; rw [w]; simp
    have z := probe_ok (n:=n) mesh lo hi (Nat.le_of_lt_succ (List.mem_range.mp mem)) t
    rwa [eq] at z
  next a => simp [← member_iff,a]

end ENX.Sharing
