import Results.Shortest

/-! Losing a half-unit in a fast increasing program saves a gate.
The shorter program need only reproduce the last open unit of values,
translated by -1/2. Strict legality ensures that this is enough. -/
namespace ENX.Sharing
open Pilot Pilot.Digit ENX.Scan
variable {P Q : Code} {V W : List Rat} {a b x y z : Rat} {n m : Nat}

def Peel (V : List Rat) (a : Rat) (m : Nat) : Prop :=
  ∃ Q W, Exec Q W ∧ Q.length + 1 = m ∧ ∀ t ∈ V, a-1 < t → t-1/2 ∈ W

/-- b is a bound for the values other than the current maximum.
A high potential requires the preceding value to be exactly a-1/2. -/
def Slow (V : List Rat) (a : Rat) (m : Nat) : Prop :=
  8*a ≤ 3*(m:Rat)+1 ∧
  (∃ b, 8*a+8*b ≤ 6*(m:Rat)-2 ∧ ∀ t ∈ V, t = a ∨ t ≤ b) ∧
  (8*a ≤ 3*(m:Rat) ∨ (a-1/2 ∈ V ∧ ∀ t ∈ V, t = a ∨ t ≤ a-1/2))

theorem initial_slow : Slow [0] 0 0 := by
  refine ⟨by simp; grind,⟨-1/2,by simp; grind,?_⟩,.inl (by simp)⟩
  simp

theorem Peel.step (h : Peel V a m) (u : x ∈ V) (v : y ∈ V)
    (l : x < y+1) (r : y < x+1) (eq : z = (x+y+1)/2) (lt : a < z) :
    Peel (z::V) z (m+1) := by
  obtain ⟨Q,W,e,q,p⟩ := h
  obtain ⟨i,s⟩ := List.mem_iff_getElem?.mp (p x u (by grind only))
  obtain ⟨j,t⟩ := List.mem_iff_getElem?.mp (p y v (by grind only))
  refine ⟨_,_,e.gate s t (by grind only) (by grind only),by simp [q],?_⟩
  intro w hw f
  rcases List.mem_cons.mp hw with g|g
  · exact List.mem_cons.mpr (.inl (by grind only))
  exact .tail _ (p w g (by grind only))

theorem Slow.step (e : Exec P V) (ha : a ∈ V) (mx : ∀ t ∈ V, t ≤ a)
    (h : Slow V a P.length) (u : x ∈ V) (v : y ∈ V)
    (eq : z = (x+y+1)/2) :
    Slow (z::V) z (P.length+1) ∨ Peel (z::V) z (P.length+1) := by
  obtain ⟨c,⟨b,d,w⟩,g⟩ := h
  have ux := mx _ u
  have vy := mx _ v
  have prev : ∀ t ∈ z::V, t = z ∨ t ≤ a := by
    intro t ht
    exact (List.mem_cons.mp ht).imp_right (mx _)
  by_cases full : z = a+1/2
  · rcases g with low|⟨mem,cut⟩
    · refine .inl ⟨?_,⟨a,?_,prev⟩,.inr ?_⟩
      · rw [Rat.natCast_add,Rat.natCast_ofNat]; grind only
      · rw [Rat.natCast_add,Rat.natCast_ofNat]; grind only
      rw [show z-1/2=a by grind only]
      exact ⟨.tail _ ha,prev⟩
    refine .inr ⟨_,_,e,rfl,?_⟩
    intro t ht near
    rcases List.mem_cons.mp ht with q|q
    · rwa [show t-1/2=a by grind only]
    have := cut _ q
    rwa [show t=a by grind only]
  have wx := w _ u
  have wy := w _ v
  have sum : x+y ≤ a+b := by grind only
  left
  simp only [Slow,Rat.natCast_add,Rat.natCast_ofNat]
  exact ⟨by grind only,⟨a,by grind only,prev⟩,.inl (by grind only)⟩

theorem seek_peel (e : Exec P V) (ha : a ∈ V) (mx : ∀ t ∈ V, t ≤ a)
    (h : Slow V a P.length ∨ Peel V a P.length) (s : seek x P V a n = some Q) :
    8*x ≤ 3*(Q.length:Rat)+1 ∨
    ∃ R U, Exec R U ∧ x-1/2 ∈ U ∧ R.length+1 = Q.length := by
  induction n generalizing P V a with
  | _ =>
    rw [seek] at s
    split at s
    · cases s
      subst a
      rcases h with slow|⟨R,U,f,t,p⟩
      · exact .inl slow.1
      exact .inr ⟨_,_,f,p _ ha (by grind only),t⟩
    first
    | cases s
    | rename_i n ih _
      obtain ⟨_,g,_,_,t,_⟩ := List.findSome?_eq_some_iff.mp s
      cases c : candidate V g with
      | none => simp [c] at t
      | some z =>
        simp only [c] at t
        split at t
        · rename_i cond
          have lt := cond.1
          apply ih (candidate_ok e c) (.head _) _ _ t
          · intro w hw
            rcases List.mem_cons.mp hw with f|f
            · rw [f]; exact Rat.le_refl
            have := mx _ f
            grind only
          rw [List.length_cons]
          unfold candidate at c
          cases i : V[g.1]? with
          | none => simp [i] at c
          | some u =>
            cases j : V[g.2]? with
            | none => simp [i,j] at c
            | some v =>
              simp [i,j] at c
              obtain ⟨⟨l,r⟩,q⟩ := c
              have p := List.mem_iff_getElem?.mpr ⟨_,i⟩
              have d := List.mem_iff_getElem?.mpr ⟨_,j⟩
              rcases h with slow|peel
              · exact slow.step e ha mx p d q.symm
              exact .inr (peel.step p d l r q.symm lt)
        cases t

/-- Any program with output above the speed threshold can be shortened
for the translated output. The input program may be unordered. -/
theorem save_gate (e : Exec P V) (v : x ∈ V) (h : 3*(P.length:Rat)+1 < 8*x) :
    ∃ R U, Exec R U ∧ x-1/2 ∈ U ∧ R.length < P.length := by
  have ok := trySize_iff.mpr ⟨_,_,e,v,Nat.le_refl _⟩
  unfold trySize at ok
  split at ok
  · cases s : seek x [] [0] 0 P.length with
    | none => contradiction
    | some Q =>
      have b := (seek_sound .start (.head _) s).2
      simp at b
      rcases seek_peel .start (.head _) (by simp) (.inl initial_slow) s with f|⟨R,U,t,w,c⟩
      · have := Rat.natCast_le_natCast.mpr b
        grind only
      exact ⟨_,_,t,w,by omega⟩
  contradiction

theorem Exec.half_step (e : Exec P V) (v : x ∈ V) :
    ∃ Q W, Exec Q W ∧ x+1/2 ∈ W ∧ Q.length = P.length+1 := by
  obtain ⟨i,t⟩ := List.mem_iff_getElem?.mp v
  exact ⟨_,_,e.gate t t (by grind only) (by grind only),
    List.mem_cons.mpr (.inl (by grind only)),rfl⟩

theorem Optimal.next (o : Optimal x m) (h : 3*(m:Rat) < 8*x+3) :
    Optimal (x+1/2) (m+1) := by
  obtain ⟨⟨P,V,e,v,rfl⟩,l⟩ := o
  refine ⟨e.half_step v,?_⟩
  intro Q W g w
  by_cases b : Q.length ≤ P.length
  · have := Rat.natCast_le_natCast.mpr b
    obtain ⟨R,U,t,u,c⟩ := save_gate g w (by grind only)
    rw [show x+1/2-1/2=x by grind only] at u
    have := l R U t u
    omega
  omega

theorem Optimal.ray (o : Optimal x m) (h : 3*(m:Rat) < 8*x+3) (d : Nat) :
    Optimal (x+(d:Rat)/2) (m+d) := by
  induction d with
  | zero => rw [show x+((0:Nat):Rat)/2=x by simp; grind]; exact o
  | succ d ih =>
    have w : (0:Rat) ≤ (d:Rat) := Rat.natCast_nonneg
    rw [show x+((d+1:Nat):Rat)/2=x+(d:Rat)/2+1/2 by
      rw [Rat.natCast_add,Rat.natCast_ofNat]; grind only, ← Nat.add_assoc]
    exact ih.next (by rw [Rat.natCast_add]; grind only)

end ENX.Sharing
