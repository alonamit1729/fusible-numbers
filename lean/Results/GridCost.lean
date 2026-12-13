import Results.GridFinal

/-! Sequential verification on arbitrary bit lists. Include the cost of
failed fields and failed instructions. A field reserves w bit visits and
one control event. A register lookup charges every cons cell and the
final end test if absent. -/
namespace ENX.Sharing.Grid
open ENX.Scan ENX.Binary
variable {m j w b q i : Nat} {P : Code} {V : List Nat} {a : Int}

def lookup : List Nat → Nat → Option Nat × Nat
  | [],_ => (none,1)
  | x::_,0 => (some x,1)
  | _::V,i+1 => let r := lookup V i; (r.1,r.2+1)

theorem lookup_spec (V : List Nat) (i : Nat) :
    (lookup V i).1 = V[i]? ∧ (lookup V i).2 = min i V.length + 1 := by
  induction V generalizing i with
  | nil => simp [lookup]
  | cons x V ih =>
    cases i <;> simp [lookup,(ih _).1,(ih _).2]

/-- Both addresses are read even if the first is bad. -/
def execute (m : Nat) : Code → Option (List Nat) × Nat
  | [] => (some [0],0)
  | g::P =>
    let (r,c) := execute m P
    match r with
    | none => (none,c)
    | some V =>
      let (s,u) := lookup V g.1
      let (t,v) := lookup V g.2
      let result := do
        let x ← s
        let y ← t
        if x < y+2^m ∧ y < x+2^m then some (((x+y+2^m)/2)::V) else none
      (result,c+u+v)

theorem execute_ok (l : P.length ≤ m) :
    (execute m P).1 = run m P ∧ (execute m P).2 ≤ P.length*(P.length+3) := by
  induction P with
  | nil => simp [execute,run]
  | cons g P ih =>
    rw [List.length_cons] at l ⊢
    obtain ⟨ok,c⟩ := ih (by omega)
    have recu : (P.length+1)*(P.length+1+3) =
        P.length*(P.length+3)+2*(P.length+2) := by grind
    rw [execute,run,recu]
    simp only [ok]
    cases r : run m P with
    | none => exact ⟨rfl,by dsimp; omega⟩
    | some V =>
      have sz := (safe (by omega) r).1
      simp only [(lookup_spec V g.1).1,(lookup_spec V g.2).1,
        (lookup_spec V g.1).2,(lookup_spec V g.2).2,sz]
      refine ⟨?_,by omega⟩
      unfold gate
      cases i : V[g.1]? <;> cases j : V[g.2]? <;> simp [i,j]
      split <;> rfl

/-- Parsing with charges, including one isEmpty test for each gate
and one final end test. Does not compute the length of its input. -/
def unpack (w : Nat) : Nat → List Bool → Option Code × Nat
  | 0,L => (if L.isEmpty then some [] else none,1)
  | m+1,L => if L.isEmpty then (some [],1) else
    match take w L with
    | none => (none,w+2)
    | some (i,S) =>
      match take w S with
      | none => (none,2*w+3)
      | some (j,T) =>
        let (r,c) := unpack w m T
        (r.map (fun P => (i,j)::P),c+2*w+3)

theorem unpack_ok (w m : Nat) (L : List Bool) :
    (unpack w m L).1 = load w m L ∧ (unpack w m L).2 ≤ m*(2*w+3)+1 := by
  induction m generalizing L with
  | zero => simp [unpack,load]
  | succ m ih =>
    rw [unpack,load,Nat.succ_mul m]
    split
    · exact ⟨rfl,by dsimp; omega⟩
    cases t : take w L with
    | none => exact ⟨rfl,by dsimp; omega⟩
    | some p =>
      obtain ⟨i,S⟩ := p
      cases u : take w S with
      | none => simp [u]; omega
      | some p =>
        obtain ⟨j,T⟩ := p
        obtain ⟨e,c⟩ := ih T
        simp only [bind,Option.bind,u,e]
        constructor
        · cases load w m T <;> rfl
        omega

structure Bill where
  answer : Bool
  reads : Nat
  probes : Nat
  cells : Nat
  length : Nat

def work (a : Int) (q b : Nat) (P : Code) (d : Nat) (n : Nat) : Bill :=
  let f := reduce (Flat.lengthIn a q) a.natAbs q
  if fits P (4*allowance f.bottom.log2) && decide (P.length + d ≤ b) then
    let (r,c) := execute P.length P
    let ok := finish a q P.length b d r
    ⟨ok,n,c,f.cells,P.length⟩
  else ⟨false,n,0,f.cells,P.length⟩

def meter (a : Int) (q b : Nat) (L : List Bool) : Bill :=
  if q = 0 then ⟨false,0,0,0,0⟩ else
    match take (bits b) L with
    | none => ⟨false,bits b+1,0,0,0⟩
    | some (d,T) =>
      let M := capIn a q
      let (r,c) := unpack (bits M) M T
      match r with
      | none => ⟨false,bits b+1+c,0,0,0⟩
      | some P => work a q b P d (bits b+1+c)

def readCap (a : Int) (q b : Nat) :=
  bits b + 2 + capIn a q * (2*bits (capIn a q)+3)

def Costs (a : Int) (q b : Nat) (t : Bill) :=
  t.reads ≤ readCap a q b ∧ t.probes ≤ t.length*(t.length+3) ∧
  t.cells ≤ redBound (Flat.lengthIn a q) ∧ t.length ≤ capIn a q

theorem work_ok (h : 0 < q) (l : P.length ≤ capIn a q) (d : Nat)
    (le : i ≤ readCap a q b) :
    (work a q b P d i).answer = verify a q b (P,d) ∧ Costs a q b (work a q b P d i) := by
  have z := Flat.signed_ok a h
  have r := z.2.1
  rw [Rat.den_mkRat,ite_eq_right (Nat.ne_of_gt h)] at r
  have u : (q != 0) = true := by simp; omega
  simp only [work,verify,u,Bool.true_and,r,(execute_ok (Nat.le_refl P.length)).1]
  split
  next t =>
    simp only [t,Bool.true_and]
    have hd := of_decide_eq_true (Bool.and_eq_true_iff.mp t).2
    exact ⟨finish_ok a q (by omega : d ≤ b) P,le,(execute_ok (Nat.le_refl P.length)).2,z.2.2.2.2,l⟩
  next t =>
    simp only [Bool.not_eq_true] at t
    simp only [t,Bool.false_and,true_and]
    exact ⟨le,Nat.zero_le _,z.2.2.2.2,l⟩

theorem meter_ok (a : Int) (h : 0 < q) (b : Nat) (L : List Bool) :
    (meter a q b L).answer = accept a q b L ∧ Costs a q b (meter a q b L) := by
  simp only [meter,ite_eq_right (Nat.ne_of_gt h),accept,parse]
  cases t : take (bits b) L with
  | none => simp [Costs,readCap]; omega
  | some p =>
    obtain ⟨d,T⟩ := p
    obtain ⟨e,c⟩ := unpack_ok (bits (capIn a q)) (capIn a q) T
    have le : bits b+1+(unpack (bits (capIn a q)) (capIn a q) T).2 ≤ readCap a q b :=
      by unfold readCap; omega
    simp only [e,bind,Option.bind]
    cases g : load (bits (capIn a q)) (capIn a q) T with
    | none => simp [Costs,le]
    | some Q => exact work_ok h (load_ok g).1 d le
end ENX.Sharing.Grid
