import Results.Construct

/-! Backward sweep over an evaluated program. Keep the earliest
producer of each required value. Reindex every surviving instruction.
The initial zero is retained even for an empty set of requests. -/
namespace ENX.Sharing.Emit
open Pilot Pilot.Digit ENX.Scan
variable {P : Code} {V : List Rat} {x : Rat} {p : Program}

abbrev Registers := Code × List Rat

def emit (T : Registers) (a b : Rat) : Registers :=
  ((T.2.idxOf a,T.2.idxOf b)::T.1, ((a+b+1)/2)::T.2)

def trim : Code → List Rat → List Rat → Registers
  | (i,j)::P, z::V, need =>
    if z ∈ need ∧ z ∉ V then
      let a := V[i]?.getD 0
      let b := V[j]?.getD 0
      emit (trim P V (a::b::need)) a b
    else trim P V need
  | _,_,_ => ([],[0])

/-- Check the code backwards. A kept gate must supply a currently
requested value. In the prefix we request its two inputs as well.
Together with Nodup this forces every gate to feed the final answer. -/
inductive Useful : Code → List Rat → List Rat → Prop where
  | start : Useful [] [0] need
  | gate {Q : Code} {L need : List Rat} {a b z : Rat} {i j : Nat} :
      z ∈ need → L[i]? = some a → L[j]? = some b →
      Useful Q L (a::b::need) → Useful ((i,j)::Q) (z::L) need

structure Kept (P : Code) (V need : List Rat) (T : Registers) : Prop where
  legal : Exec T.1 T.2
  used : Useful T.1 T.2 need
  cost : T.1.length ≤ P.length
  keep : ∀ x ∈ V, x ∈ need → x ∈ T.2
  sub : ∀ x ∈ T.2, x ∈ V
  unique : T.2.Nodup
  bound : ∀ b : Rat, 0 ≤ b → (∀ t ∈ need, t ≤ b) → ∀ t ∈ T.2, t ≤ b

theorem trim_ok (e : Exec P V) (need : List Rat) :
    Kept P V need (trim P V need) := by
  induction e generalizing need with
  | start =>
    change Kept [] [0] need ([],[0])
    exact ⟨.start,.start,Nat.le_refl _,fun _ m _ => m,fun _ m => m,by simp,by simp; grind⟩
  | @gate P V i a j b e u v l r ih =>
    let z := (a+b+1)/2
    rw [trim]
    split
    next h =>
      simp only [u,v,Option.getD_some]
      let T := trim P V (a::b::need)
      have w : Kept P V (a::b::need) T := ih _
      have ha := w.keep a (List.mem_iff_getElem?.mpr ⟨_,u⟩) (.head _)
      have hb := w.keep b (List.mem_iff_getElem?.mpr ⟨_,v⟩) (.tail _ (.head _))
      refine ⟨w.legal.gate (address ha) (address hb) l r,
        .gate h.1 (address ha) (address hb) w.used,Nat.succ_le_succ w.cost,?_,?_,?_,?_⟩
      · intro t m n
        rcases List.mem_cons.mp m with rfl|old
        · exact .head _
        exact .tail _ (w.keep _ old (.tail _ (.tail _ n)))
      · intro t m
        rcases List.mem_cons.mp m with rfl|old
        · exact .head _
        exact .tail _ (w.sub _ old)
      · exact List.nodup_cons.mpr ⟨fun m => h.2 (w.sub _ m),w.unique⟩
      intro d pd hi t ht
      have le := hi _ h.1
      rcases List.mem_cons.mp ht with rfl|old
      · exact le
      apply w.bound d pd _ t old
      intro x hx
      rcases List.mem_cons.mp hx with rfl|m
      · grind
      rcases List.mem_cons.mp m with rfl|o
      · grind
      exact hi _ o
    next h =>
      have w := ih need
      refine ⟨w.legal,w.used,Nat.le.step w.cost,?_,fun t m => .tail _ (w.sub _ m),w.unique,w.bound⟩
      intro t m n
      apply w.keep t _ n
      rcases List.mem_cons.mp m with rfl|old
      · exact Classical.byContradiction fun no => h ⟨n,no⟩
      exact old

def shrink (p : Program) : Program :=
  let V := (replay p.1).getD []
  let x := V[p.2]?.getD 0
  let T := trim p.1 V [x]
  (T.1,T.2.idxOf x)

def Compact (p : Program) (x : Rat) :=
  ∃ V, Exec p.1 V ∧ V[p.2]? = some x ∧ V.Nodup ∧ Useful p.1 V [x] ∧ ∀ y ∈ V, y ≤ x

theorem shrink_ok (h : Gives p x) :
    Compact (shrink p) x ∧ (shrink p).1.length ≤ p.1.length := by
  obtain ⟨V,e,u⟩ := h
  have v := List.mem_iff_getElem?.mpr (show ∃ i, V[i]? = some x from ⟨_,u⟩)
  have g := trim_ok e [x]
  have l := nonneg ((model_tree _).mpr (e.bounds v).1)
  simp only [shrink,replay_exact.mpr e,Option.getD_some,u]
  exact ⟨⟨_,g.legal,address (g.keep _ v (.head _)),g.unique,g.used,
    g.bound x l (by simp)⟩,g.cost⟩

def build (x : Rat) : Option Program := (generate x).map shrink

theorem build_ok (x : Rat) :
    (build x = none ↔ ¬ F x) ∧
    ∀ p, build x = some p →
      (∃ V, Exec p.1 V ∧ V[p.2]? = some x ∧ V.Nodup ∧ Useful p.1 V [x] ∧ ∀ y ∈ V, y ≤ x) ∧
      evaluate p = some x ∧ p.1.length ≤ 2*x.floor.toNat+allowance x.den.log2 := by
  refine ⟨by simp [build,(generate_ok x).1],?_⟩
  intro p eq
  unfold build at eq
  obtain ⟨q,h,rfl⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨g,c⟩ := (generate_ok x).2 q h
  obtain ⟨w,b⟩ := shrink_ok (p:=q) (x:=x) g
  refine ⟨w,?_,Nat.le_trans b c⟩
  obtain ⟨V,e,u,_⟩ := w
  simp only [evaluate,replay_exact.mpr e]; exact u
theorem Compact.head (c : Compact p x) :
    ∃ V, Exec p.1 (x::V) ∧ (x::V).Nodup ∧ Useful p.1 (x::V) [x] := by
  obtain ⟨P,i⟩ := p
  simp only [Compact] at c ⊢
  obtain ⟨L,e,w,d,u,_⟩ := c
  cases u with
  | start =>
    have f := List.mem_iff_getElem?.mpr ⟨_,w⟩
    rw [List.mem_singleton.mp f]
    exact ⟨[],e,d,.start⟩
  | gate v a b r =>
    have vz := List.mem_singleton.mp v
    subst x
    exact ⟨_,e,d,.gate (.head _) a b r⟩

/-- Return only the pairs. The last computed value is the output.
The empty program outputs the initial zero. -/
def code (x : Rat) : Option Code := (build x).map Prod.fst

theorem code_ok (x : Rat) :
    (code x = none ↔ ¬ F x) ∧
    ∀ P, code x = some P →
      (∃ V, Exec P (x::V) ∧ (x::V).Nodup ∧ Useful P (x::V) [x]) ∧
      P.length ≤ 2*x.floor.toNat+2*x.den.log2*(x.den.log2+1)^2+2 := by
  refine ⟨by simp [code,(build_ok x).1],?_⟩
  intro P eq
  obtain ⟨p,e,rfl⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨c,_,l⟩ := (build_ok x).2 p e
  refine ⟨Compact.head (p:=p) (x:=x) c,?_⟩
  rw [allowance_eq] at l
  grind

end ENX.Sharing.Emit
