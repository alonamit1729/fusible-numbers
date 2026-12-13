import Results.Tradeoff

/-! The output of a legal gate is strictly above both inputs. Thus we
can enumerate only strictly increasing lists of register values, even
when the benchmark program is unordered, redundant or has dead code. -/
namespace ENX.Sharing
open Pilot Pilot.Digit ENX.Scan
variable {P Q : Code} {V W : List Rat} {x y z a b : Rat} {n : Nat}

def rest (W : List Rat) (a : Rat) := W.filter fun u => decide (a < u)

theorem mem_rest : x ∈ rest W a ↔ x ∈ W ∧ a < x := by simp [rest]

theorem rest_lt (h : z ∈ rest W a) : (rest W z).length < (rest W a).length := by
  have az := (mem_rest.mp h).2
  have sub : (rest W z).Sublist (rest W a) := by
    have eq : rest W z = rest (rest W a) z := by
      unfold rest
      rw [List.filter_filter]
      apply List.filter_congr
      intro t _
      by_cases l : z < t
      · simp [l,show a < t by grind]
      · simp [l]
    rw [eq]
    exact List.filter_sublist
  have := sub.length_le
  by_cases q : (rest W z).length = (rest W a).length
  · rw [← sub.eq_of_length q,mem_rest] at h
    exact False.elim (Rat.lt_irrefl h.2)
  omega

theorem Exec.producer (e : Exec P W) (h : z ∈ W) (p : 0 < z) :
    ∃ x ∈ W, ∃ y ∈ W, x < y+1 ∧ y < x+1 ∧ (x+y+1)/2 = z ∧ x < z ∧ y < z := by
  induction e with
  | start => simp at h; grind
  | @gate P V i x j y e u v l r ih =>
    rcases List.mem_cons.mp h with eq|old
    · exact ⟨x,.tail _ (List.mem_iff_getElem?.mpr ⟨_,u⟩),y,
        .tail _ (List.mem_iff_getElem?.mpr ⟨_,v⟩),l,r,eq.symm,by grind,by grind⟩
    obtain ⟨s,m,t,w,k,d⟩ := ih old
    exact ⟨_,.tail _ m,_,.tail _ w,k,d⟩

theorem Exec.room (e : Exec P W) (ha : 0 ≤ a) (v : x ∈ W) :
    2*x ≤ 2*a+((rest W a).length:Rat) := by
  induction e generalizing x with
  | start =>
    simp at v
    have : (0:Rat) ≤ ((rest [0] a).length:Rat) := Rat.natCast_nonneg
    grind
  | @gate P V i u j t e l r _ _ ih =>
    by_cases q : a < (u+t+1)/2
    · simp only [rest,List.filter_cons,decide_eq_true_eq,q,ite_true,List.length_cons,
        Rat.natCast_add,Rat.natCast_ofNat]
      have l' := ih (List.mem_iff_getElem?.mpr ⟨_,l⟩)
      have r' := ih (List.mem_iff_getElem?.mpr ⟨_,r⟩)
      rcases List.mem_cons.mp v with eq|old
      · unfold rest at *; grind
      · have := ih old; unfold rest at *; grind
    · have eq : rest ((u+t+1)/2::V) a = rest V a := by simp [rest,q]
      rw [eq]
      rcases List.mem_cons.mp v with f|old
      · have : (0:Rat) ≤ ((rest V a).length:Rat) := Rat.natCast_nonneg
        grind
      exact ih old

def pairs (V : List Rat) : Code :=
  (List.range V.length).flatMap fun i => (List.range (i+1)).map fun j => (i,j)

theorem addresses (l : x ∈ V) (r : y ∈ V) :
    ∃ g ∈ pairs V, (V[g.1]? = some x ∧ V[g.2]? = some y) ∨
      (V[g.1]? = some y ∧ V[g.2]? = some x) := by
  obtain ⟨i,u⟩ := List.mem_iff_getElem?.mp l
  obtain ⟨j,v⟩ := List.mem_iff_getElem?.mp r
  have hv := (List.getElem?_eq_some_iff.mp v).choose
  have hu := (List.getElem?_eq_some_iff.mp u).choose
  by_cases h : j ≤ i
  · exact ⟨(i,j),List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hu,
      List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩⟩,.inl ⟨u,v⟩⟩
  exact ⟨(j,i),List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hv,
      List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩⟩,.inr ⟨v,u⟩⟩

def candidate (V : List Rat) (g : Nat × Nat) : Option Rat := do
  let x ← V[g.1]?
  let y ← V[g.2]?
  if x < y+1 ∧ y < x+1 then some ((x+y+1)/2) else none

theorem candidate_ok {g : Nat × Nat} (e : Exec P V) (c : candidate V g = some z) :
    Exec (g::P) (z::V) := by
  unfold candidate at c
  cases u : V[g.1]? with
  | none => simp [u] at c
  | some x =>
    cases v : V[g.2]? with
    | none => simp [u,v] at c
    | some y =>
      simp [u,v] at c
      obtain ⟨⟨l,r⟩,rfl⟩ := c
      exact e.gate u v l r

theorem next_gate (e : Exec Q W) (h : x ∈ W) (ha : 0 ≤ a) (l : a < x)
    (cover : ∀ t ∈ W, t ≤ a → t ∈ V) :
    ∃ z ∈ rest W a, z ≤ x ∧ (∀ t ∈ W, t ≤ z → t ∈ z::V) ∧
    ∃ g ∈ pairs V, candidate V g = some z := by
  have w : x ∈ rest W a := mem_rest.mpr ⟨h,l⟩
  cases eq : (rest W a).min? with
  | none => rw [List.min?_eq_none_iff.mp eq] at w; cases w
  | some z =>
    obtain ⟨hz,m⟩ := List.min?_eq_some_iff.mp eq
    obtain ⟨u,az⟩ := mem_rest.mp hz
    have prior : ∀ t ∈ W, t < z → t ∈ V := by
      intro t ht lt
      apply cover t ht
      by_cases b : a < t
      · have := m _ (mem_rest.mpr ⟨ht,b⟩); grind
      exact Rat.not_lt.mp b
    refine ⟨z,hz,m _ w,?_,?_⟩
    · intro t ht le
      by_cases f : t=z
      · simp [f]
      exact .tail _ (prior _ ht (by grind))
    obtain ⟨s,r,t,d,p,q,b,c,f⟩ := e.producer u (by grind)
    obtain ⟨g,mg,o⟩ := addresses (prior _ r c) (prior _ d f)
    refine ⟨g,mg,?_⟩
    rcases o with ⟨i,j⟩|⟨i,j⟩
    · simp [candidate,i,j,p,q,b]
    · simp [candidate,i,j,p,q]; grind
end ENX.Sharing
