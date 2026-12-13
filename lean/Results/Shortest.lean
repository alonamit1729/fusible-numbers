import Results.Ordered

namespace ENX.Sharing
open Pilot Pilot.Digit ENX.Scan

variable {P Q : Code} {V W : List Rat} {x y z a : Rat} {n m : Nat}

/-- At most n new gates, with current maximum a. -/
def seek (x : Rat) (P : Code) (V : List Rat) (a : Rat) : Nat → Option Code
  | 0 => if a = x then some P else none
  | n+1 =>
    if a = x then some P else
      (pairs V).findSome? fun g =>
        match candidate V g with
        | none => none
        | some z =>
          if a < z ∧ z ≤ x ∧ 2*x ≤ 2*z+(n:Rat) then seek x (g::P) (z::V) z n else none

theorem seek_sound (e : Exec P V) (h : a ∈ V) (u : seek x P V a n = some Q) :
    (∃ W, Exec Q W ∧ x ∈ W) ∧ Q.length ≤ P.length+n := by
  induction n generalizing a P V with
  | zero =>
    rw [seek] at u
    split at u
    · cases u; subst a; exact ⟨⟨_,e,h⟩,by omega⟩
    cases u
  | succ n ih =>
    rw [seek] at u
    split at u
    · cases u; subst a; exact ⟨⟨_,e,h⟩,by omega⟩
    obtain ⟨_,g,_,_,t,_⟩ := List.findSome?_eq_some_iff.mp u
    cases c : candidate V g with
    | none => simp [c] at t
    | some z =>
      simp only [c] at t
      split at t
      · obtain ⟨w,r⟩ := ih (candidate_ok e c) (.head _) t
        rw [List.length_cons] at r
        exact ⟨w,by omega⟩
      cases t

theorem seek_complete (e : Exec Q W) (h : x ∈ W) (ha : 0 ≤ a) (l : a ≤ x)
    (cover : ∀ t ∈ W, t ≤ a → t ∈ V) (size : (rest W a).length ≤ n) :
    seek x P V a n ≠ none := by
  induction n generalizing a P V with
  | zero =>
    have f : a = x := by
      by_cases eq : a=x
      · exact eq
      have := List.length_pos_of_mem (mem_rest.mpr ⟨h,show a < x by grind⟩)
      omega
    simp [seek,f]
  | succ n ih =>
    rw [seek]
    split
    · simp
    obtain ⟨z,v,u,c,g,m,t⟩ := next_gate e h ha (by grind) cover
    have az := (mem_rest.mp v).2
    have sz : (rest W z).length ≤ n := by have := rest_lt v; omega
    have hz : 0 ≤ z := by grind
    have room : 2*x ≤ 2*z+(n:Rat) := by
      have := e.room hz h
      have := Rat.natCast_le_natCast.mpr sz
      grind
    intro no
    have bad := List.findSome?_eq_none_iff.mp no g m
    simp only [t,az,u,room,and_self,ite_true] at bad
    exact ih (P:=g::P) hz u c sz bad

/-- Iterative deepening starts only when every proved lower bound fits. -/
def trySize (x : Rat) (n : Nat) : Option Code :=
  if x.den.log2 ≤ n ∧ 2*x ≤ (n:Rat) ∧ 6*x+(x.den.log2:Rat) ≤ 3*(n:Rat)+2
  then seek x [] [0] 0 n else none

theorem trySize_iff :
    trySize x n ≠ none ↔ ∃ P V, Exec P V ∧ x ∈ V ∧ P.length ≤ n := by
  constructor
  · unfold trySize
    split
    · intro u
      cases eq : seek x [] [0] 0 n with
      | none => contradiction
      | some Q =>
        obtain ⟨⟨V,e,v⟩,b⟩ := seek_sound .start (.head _) eq
        exact ⟨_,_,e,v,by simpa using b⟩
    simp
  rintro ⟨P,V,e,v,q⟩
  obtain ⟨f,b,c⟩ := e.bounds v
  have d := Nat.le_trans (precision_le b) q
  have t := e.tradeoff v
  have l := Rat.natCast_le_natCast.mpr q
  have pos := nonneg ((model_tree _).mpr f)
  unfold trySize
  rw [ite_eq_left (by exact ⟨d,by grind,by grind⟩)]
  apply seek_complete e v Rat.le_refl pos
  · intro y w hy
    have := nonneg ((model_tree _).mpr (e.bounds w).1)
    simp; grind
  have sub : (rest V 0).Sublist V := List.filter_sublist
  have lt := sub.length_le
  have := e.size
  by_cases eq : (rest V 0).length = V.length
  · have h := e.zero
    rw [← sub.eq_of_length eq,mem_rest] at h
    exact False.elim (Rat.lt_irrefl h.2)
  omega

def deepen (x : Rat) (n : Nat) : Nat → Option Code
  | 0 => trySize x n
  | m+1 => match trySize x n with
    | some P => some P
    | none => deepen x (n+1) m

theorem deepen_ok (lo : ∀ Q W, Exec Q W → x ∈ W → n ≤ Q.length)
    (hi : ∃ Q W, Exec Q W ∧ x ∈ W ∧ Q.length ≤ n+m) :
    ∃ P, deepen x n m = some P ∧ (∃ V, Exec P V ∧ x ∈ V) ∧ Optimal x P.length := by
  induction m generalizing n with
  | _ =>
    cases eq : trySize x n with
    | some P =>
      have u := eq
      unfold trySize at u
      split at u
      · obtain ⟨⟨V,e,v⟩,s⟩ := seek_sound .start (.head _) u
        simp at s
        refine ⟨P,by simp [deepen,eq],⟨_,e,v⟩,⟨_,_,e,v,rfl⟩,?_⟩
        exact fun Q W h w => Nat.le_trans s (lo Q W h w)
      cases u
    | none =>
      first
      | exact False.elim ((trySize_iff.mpr hi) eq)
      | rename_i m ih
        rw [deepen,eq]
        apply ih
        · intro Q W e v
          have u : ¬ Q.length ≤ n := fun h => trySize_iff.mpr ⟨_,_,e,v,h⟩ eq
          omega
        rwa [show n+1+m=n+(m+1) by omega]

def shortest (x : Rat) : Option Code :=
  if member x then deepen x 0 (2*x.floor.toNat+allowance x.den.log2) else none

theorem shortest_correct (x : Rat) :
    (shortest x = none ↔ ¬ F x) ∧
    ∀ P, shortest x = some P → (∃ V, Exec P V ∧ x ∈ V) ∧ Optimal x P.length := by
  unfold shortest
  split
  next h =>
    have f := (member_iff _).mp h
    obtain ⟨Q,W,e,v,_,_,s⟩ := small_program f
    obtain ⟨P,a,u⟩ := deepen_ok (n:=0) (m:=2*x.floor.toNat+allowance x.den.log2)
      (fun _ _ _ _ => Nat.zero_le _) ⟨Q,W,e,v,by omega⟩
    rw [a]
    exact ⟨by simp [f],by intro R eq; cases eq; exact u⟩
  next h =>
    simp [← member_iff,h]

end ENX.Sharing
