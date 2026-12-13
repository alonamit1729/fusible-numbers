import Pilot

/-! Integer tails in the unified paper, Section 13.
Gap x k means that the distance is bit (k+1), not bit k. -/
namespace Pilot.Digit

/-- Consecutive bit positions, beginning with i+1. -/
def ones (i : Nat) : Nat → List Nat
  | 0 => []
  | d+1 => (i+1) :: ones (i+1) d

theorem ones_valid (i d : Nat) : Valid (i+1) (ones i d) := by
  induction d generalizing i with
  | zero => exact True.intro
  | succ d ih => exact ⟨Nat.le_refl _,ih _⟩

theorem ones_value (i d : Nat) : value (ones i d) = bit i - bit (i+d) := by
  induction d generalizing i with
  | zero => rw [ones,value]; grind only
  | succ d ih =>
    rw [ones,value,ih,show i+1+d=i+(d+1) by omega]
    have := bit_twice i
    grind only

theorem ones_dom {i d : Nat} {v : List Nat} (hv : Valid (i+1) v)
    (hl : v.length ≤ d) : Dom 0 0 (ones i d) v := by
  induction d generalizing i v with
  | zero =>
    have : v = [] := List.length_eq_zero_iff.mp (by omega)
    subst v; exact True.intro
  | succ d ih =>
    cases v with
    | nil => exact True.intro
    | cons j js =>
      simp only [List.length_cons] at hl
      rw [Valid] at hv
      refine ⟨hv.1,ih (i:=i+1) (v:=js) ?_ (by omega)⟩
      cases js with
      | nil => exact True.intro
      | cons l ls => exact ⟨by have := hv.2.1; omega,hv.2.2⟩

/-- Equality in the bound on the number of digits forces all positions. -/
theorem length_last {i d : Nat} {u : List Nat} (v : Valid (i+1) (u++[d])) :
    i + u.length + 1 ≤ d ∧
    (i + u.length + 1 = d → u++[d] = ones i (u.length+1)) := by
  induction u generalizing i with
  | nil =>
    simp only [List.nil_append,List.length_nil,Nat.add_zero] at v ⊢
    exact ⟨v.1,fun h => by rw [←h]; rfl⟩
  | cons j js ih =>
    rw [List.cons_append,Valid] at v
    obtain ⟨h,eq⟩ := ih v.2
    have := v.1
    rw [List.length_cons,List.cons_append]
    refine ⟨by omega,fun e => ?_⟩
    have e' := eq (by omega)
    rw [ones,show i+1=j by omega,e']

theorem nat_mesh (n k : Nat) : OnMesh (n:Rat) k := by
  simpa [Rat.intCast_natCast] using OnMesh.integer (n:Int) k

/-- First gap at n is the length of the longest accepted consecutive word,
expressed in binary places. -/
theorem gap_ones {n k : Nat} (g : Gap (n:Rat) k) :
    Accept Model n (ones 0 (k+1)) ∧ ¬ Accept Model n (ones 0 (k+2)) := by
  rw [←integer_test n (ones_valid 0 (k+1)),←integer_test n (ones_valid 0 (k+2)),
    ones_value,ones_value,bit,Nat.zero_add,Nat.zero_add]
  constructor
  · rw [show (n:Rat)+1-(1-bit (k+1))=n+bit (k+1) by grind only]
    exact g.1.1
  · intro m
    have := bit_pos (k+2)
    have := bit_twice (k+1)
    have := g.1.le m (by grind only)
    grind only

theorem Gap.all_short {n k : Nat} (g : Gap (n:Rat) k)
    {v : List Nat} (hv : Valid 1 v) (len : v.length ≤ k+1) :
    Model ((n:Rat)+1-value v) := by
  have aa := nat_mesh n 0
  have vo := ones_valid 0 (k+1)
  apply (integer_test n hv).mpr
  exact nested (integer_model n) (integer_model n) Rat.le_refl aa aa
    vo.zero hv.zero (Rat.le_of_lt (value_lt vo)) (Rat.le_of_lt (value_lt hv))
    (ones_dom hv len) (gap_ones g).1

theorem Gap.grid {n k : Nat} (g : Gap (n:Rat) k)
    {t : Rat} (mesh : OnMesh t (k+2)) (lo : (n:Rat)+bit (k+2) < t)
    (hi : t ≤ (n:Rat)+1) : Model t := by
  have b := bit_pos (k+2)
  have a := ((nat_mesh n (k+2)).add (OnMesh.one _)).sub mesh
  obtain ⟨w,v,e⟩ := expansion ⟨_,a⟩ (by grind only) (by grind only)
  have v' := finer_word (d:=0) v (by rw [bit]; grind only)
  have et : t = (n:Rat)+1-value w := by grind only
  rw [et]
  apply g.all_short v'
  rcases last_cases w with rfl | ⟨u,d,rfl⟩
  · simp
  rw [et] at mesh
  have j := (mesh_iff v').mp mesh
  obtain ⟨h,eq⟩ := length_last (i:=0) v'
  simp only [List.length_append,List.length_singleton]
  by_cases l : u.length + 1 ≤ k+1
  · exact l
  have same := eq (by omega)
  rw [same,ones_value,bit,Nat.zero_add,show u.length+1=k+2 by omega] at et
  grind only

/-- At the next integer the first gap is at most half as large.
Fuse n+1 with the successor of n. Strict legality uses positivity of the gap. -/
theorem Gap.next_integer {n k l : Nat} (g : Gap (n:Rat) k)
    (f : Gap ((n+1:Nat):Rat) l) : k < l := by
  have p := bit_pos (k+1)
  have q := below_unit (k+1)
  have h := bit_twice (k+1)
  have step : ((n+1 : Nat):Rat) = (n:Rat)+1 := by grind
  have m : Model (((n+1:Nat):Rat)+bit (k+2)) :=
    Pilot.modelClosure ⟨integer_model (n+1),g.1.1,by grind only,by grind only,by grind⟩
  have := bit_pos (k+2)
  have := f.1.le m (by grind only)
  by_cases hh : l ≤ k
  · have := bit_mono (Nat.succ_le_succ hh)
    grind only
  · omega

theorem Gap.later {n k N j : Nat} (g : Gap (n:Rat) k)
    (f : Gap (N:Rat) j) (le : n ≤ N) : k+(N-n) ≤ j := by
  induction N generalizing j with
  | zero =>
    have : n = 0 := by omega
    subst n
    have := g.unique f
    omega
  | succ N ih =>
    by_cases eq : n = N+1
    · subst n
      have := g.unique f
      omega
    obtain ⟨l,gl⟩ := gap_exists (integer_model N)
    have := gl.next_integer f
    have := ih gl (by omega)
    omega

theorem Gap.in_unit {N k j : Nat} {x : Rat} (g : Gap (N:Rat) k)
    (f : Gap x j) (lt : (N:Rat) < x) (hi : x < (N:Rat)+1) : k < j := by
  by_cases h : j ≤ k
  · have t := f.2.finer (show j ≤ k+2 by omega)
    have m := (nat_mesh N (k+2)).add (OnMesh.one _)
    have dist := (m.sub t).minimal (by grind only)
    have a := g.grid (t.add (OnMesh.bit_self (k+2))) (by grind only) (by grind only)
    have := bit_pos (k+2)
    have := f.1.le a (by grind only)
    have := bit_twice (k+1)
    have := bit_mono (Nat.succ_le_succ h)
    grind only
  · omega

theorem Gap.tail {n k j : Nat} {x : Rat} (g : Gap (n:Rat) k)
    (f : Gap x j) (lt : (n:Rat) < x) : k < j := by
  let N := x.floor.toNat
  have hn : (N : Int) = x.floor := by
    have hx := nonneg f.1.2.1
    have : (0 : Int) ≤ x.floor := Rat.le_floor_iff.mpr (by simpa using hx)
    exact Int.toNat_of_nonneg this
  have lo : (N:Rat) ≤ x := by simpa [←hn,Rat.intCast_natCast] using Rat.floor_le x
  have hi : x < (N:Rat)+1 := by simpa [←hn,Rat.intCast_natCast] using Rat.lt_floor_add_one x
  have nav : ((N+1:Nat):Rat) = (N:Rat)+1 := by grind
  have le : n ≤ N := by
    by_cases e : N+1 ≤ n
    · have := Rat.natCast_le_natCast.mpr e
      grind only
    · omega
  obtain ⟨l,gl⟩ := gap_exists (integer_model N)
  have bound := g.later gl le
  by_cases eq : x = (N:Rat)
  · rw [eq] at f
    have ne : n ≠ N := by intro e; rw [e,eq] at lt; grind only
    have := gl.unique f
    omega
  · have := gl.in_unit f (by grind only) hi
    omega

end Pilot.Digit

namespace ENX
open Pilot Pilot.Digit

def integerPoint (n : Nat) : Point :=
  ⟨n,(tree_iff _).mpr (model_subset_fusible (integer_model n))⟩

noncomputable def spacing (x : Point) : Rat := (s x).val - x.val

theorem spacing_eq (x : Point) {k : Nat} (h : Gap x.val k) :
    spacing x = bit (k+1) := by
  obtain ⟨_,pos,mem,best⟩ := gap x
  have a := h.1.le ((model_eq_fusible _).mpr mem) (by grind only)
  have b := best _ (model_subset_fusible h.1.1) h.1.2.2.1
  unfold spacing
  grind only

/-- All later gaps are at most half the first gap. -/
theorem tail_half (n : Nat) (x : Point) (gt : (n:Rat) < x.val) :
    2 * spacing x ≤ spacing (integerPoint n) := by
  obtain ⟨k,g⟩ := gap_exists (integer_model n)
  obtain ⟨j,f⟩ := gap_exists ((model_eq_fusible _).mpr (ordinary x))
  have := bit_mono (Nat.succ_le_succ (g.tail f gt))
  have := bit_twice (k+1)
  rw [spacing_eq x f,spacing_eq (integerPoint n) g]
  grind

/-- The unique maximizer, stated solely using the original tree
definition and its own minimum successor. No restriction on depth. -/
theorem largest_gap (n : Nat) :
    0 < spacing (integerPoint n) ∧
    ∀ x : Point, (n:Rat) ≤ x.val →
      spacing x ≤ spacing (integerPoint n) ∧
      (spacing x = spacing (integerPoint n) ↔ x.val = (n:Rat)) := by
  have p : 0 < spacing (integerPoint n) := (gap (integerPoint n)).2.1
  refine ⟨p, fun x hx => ?_⟩
  by_cases eq : x.val = (n:Rat)
  · have same : x = integerPoint n := Subtype.ext eq
    rw [same]
    exact ⟨Rat.le_refl,iff_of_true rfl rfl⟩
  have h := tail_half n x (by grind only)
  grind

end ENX
