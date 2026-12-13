import Results.Grid

/-! Binary witnesses. First the unsigned repetition count, then pairs of
relative addresses, in program order. Each field is low bit first.
No gate count is needed. Reject truncated fields or excess gates. -/
namespace ENX.Sharing.Grid
open ENX.Scan
variable {w n j i m q b : Nat} {P : Code} {L R : List Bool}

def put : Nat → Nat → List Bool
  | 0,_ => []
  | w+1,n => decide (n%2=1)::put w (n/2)

def take : Nat → List Bool → Option (Nat × List Bool)
  | 0,L => some (0,L)
  | _+1,[] => none
  | w+1,d::L => do
    let (x,R) ← take w L
    return (2*x+d.toNat,R)

theorem take_put (h : n < 2^w) (L : List Bool) :
    take w (put w n ++ L) = some (n,L) := by
  induction w generalizing n with
  | zero => have : n=0 := by simp at h; omega
            simp [this,take,put]
  | succ w ih =>
    rw [Nat.pow_succ] at h
    have e := ih (n:=n/2) (by omega)
    by_cases d : n%2=1
    · simp [put,take,e,d]; omega
    · simp [put,take,e,d]; omega

theorem take_ok (h : take w L = some (n,R)) :
    n < 2^w ∧ L = put w n ++ R ∧ L.length = w+R.length := by
  induction w generalizing n L with
  | zero =>
    simp [take] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [put]
  | succ w ih =>
    cases L with
    | nil => simp [take] at h
    | cons d L =>
      cases t : take w L with
      | none => simp [take,t] at h
      | some p =>
        obtain ⟨x,U⟩ := p
        simp [take,t] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨a,g,z⟩ := ih t
        rw [Nat.pow_succ,List.length_cons]
        cases d <;> simp [put,show (2*x+1)/2=x by omega] <;> exact ⟨by omega,g,by omega⟩

def serialize (w : Nat) : Code → List Bool
  | [] => []
  | (i,j)::P => put w i ++ (put w j ++ serialize w P)

def load (w : Nat) : Nat → List Bool → Option Code
  | 0,L => if L.isEmpty then some [] else none
  | m+1,L => if L.isEmpty then some [] else do
    let (i,S) ← take w L
    let (j,T) ← take w S
    let P ← load w m T
    return (i,j)::P

def Bounded (w : Nat) (P : Code) := ∀ g ∈ P, g.1 < 2^w ∧ g.2 < 2^w

theorem load_serialize (pos : 0 < w) (s : P.length ≤ m) (a : Bounded w P) :
    load w m (serialize w P) = some P := by
  induction P generalizing m with
  | nil => cases m <;> simp [load,serialize]
  | cons g P ih =>
    obtain ⟨i,j⟩ := g
    cases m with
    | zero => simp at s
    | succ m =>
      obtain ⟨u,v⟩ := a (i,j) (.head _)
      have e := ih (m:=m) (by simpa using s) (fun g h => a _ (.tail _ h))
      have ne : (serialize w ((i,j)::P)).isEmpty = false := by
        cases w with
        | zero => omega
        | succ w => simp [serialize,put]
      rw [load,ne,serialize]
      simp only [Bool.false_eq_true,ite_false,take_put u,take_put v,bind,Option.bind,e]
      rfl

theorem load_ok (h : load w m L = some P) :
    P.length ≤ m ∧ Bounded w P ∧ L = serialize w P ∧ L.length = 2*w*P.length := by
  induction m generalizing P L with
  | zero =>
    simp [load] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [Bounded,serialize]
  | succ m ih =>
    rw [load] at h
    split at h
    next e =>
      simp at e; subst L
      cases h
      simp [Bounded,serialize]
    cases f : take w L with
    | none => simp [f] at h
    | some r =>
      obtain ⟨i,S⟩ := r
      cases g : take w S with
      | none => simp [f,g] at h
      | some t =>
        obtain ⟨j,T⟩ := t
        cases c : load w m T with
        | none => simp [f,g,c] at h
        | some Q =>
          simp [f,g,c] at h
          subst P
          obtain ⟨u,p,l⟩ := take_ok f
          obtain ⟨v,r,k⟩ := take_ok g
          obtain ⟨a,d,b,y⟩ := ih c
          refine ⟨Nat.succ_le_succ a,?_,by rw [serialize,p,r,b],?_⟩
          · intro z hz
            rcases List.mem_cons.mp hz with rfl|old
            · exact ⟨u,v⟩
            exact d _ old
          rw [List.length_cons,Nat.mul_add]; omega

def capIn (a : Int) (q : Nat) := 4*allowance (Flat.lengthIn a q)
def bits (b : Nat) := b.log2+1
def wire (a : Int) (q b : Nat) (p : Code × Nat) : List Bool :=
  put (bits b) p.2 ++ serialize (bits (capIn a q)) p.1

def parse (a : Int) (q b : Nat) (L : List Bool) : Option (Code × Nat) := do
  let (d,T) ← take (bits b) L
  let P ← load (bits (capIn a q)) (capIn a q) T
  return (P,d)

def accept (a : Int) (q b : Nat) (L : List Bool) : Bool :=
  match parse a q b L with
  | none => false
  | some p => verify a q b p

theorem parse_ok {a : Int} {p : Code × Nat} (e : parse a q b L = some p) :
    p.1.length ≤ capIn a q ∧ Bounded (bits (capIn a q)) p.1 ∧ p.2 < 2^bits b ∧
    L = wire a q b p ∧ L.length = bits b+2*bits (capIn a q)*p.1.length := by
  cases f : take (bits b) L with
  | none => simp [parse,f] at e
  | some z =>
    obtain ⟨d,T⟩ := z
    cases g : load (bits (capIn a q)) (capIn a q) T with
    | none => simp [parse,f,g] at e
    | some P =>
      simp [parse,f,g] at e
      subst p
      obtain ⟨u,l,v⟩ := take_ok f
      obtain ⟨s,h,r,k⟩ := load_ok g
      exact ⟨s,h,u,by simp only [wire,l,r],by rw [v,k]⟩

theorem wire_ok {a : Int} {p : Code × Nat} (h : 0 < q)
    (v : check (mkRat a q) b p = true) :
    parse a q b (wire a q b p) = some p ∧ accept a q b (wire a q b p) = true := by
  obtain ⟨l,d,t,_⟩ := certificate_bounds a h b v
  have lim (n : Nat) : n < 2^bits n := Nat.lt_log2_self
  have s : Bounded (bits (capIn a q)) p.1 := by
    intro g m
    obtain ⟨i,j⟩ := t g m
    exact ⟨Nat.lt_trans i (lim _),Nat.lt_trans j (lim _)⟩
  have u := load_serialize (m:=capIn a q) (by unfold bits; omega) l s
  have e : parse a q b (wire a q b p) = some p := by
    simp only [parse,wire,take_put (Nat.lt_of_le_of_lt d (lim b)),bind,Option.bind,u]
    rfl
  exact ⟨e,by simp [accept,e,verify_eq a h,v]⟩

def limit (a : Int) (q b : Nat) := bits b+2*bits (capIn a q)*capIn a q

theorem language (a : Int) (h : 0 < q) (b : Nat) :
    Within (mkRat a q) b ↔ ∃ L, L.length ≤ limit a q b ∧ accept a q b L = true := by
  constructor
  · intro v
    obtain ⟨p,u⟩ := (certificate_iff _ _).mp v
    obtain ⟨e,l⟩ := wire_ok h u
    obtain ⟨w,_,_,_,z⟩ := parse_ok e
    exact ⟨_,by rw [z]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ w) _,l⟩
  rintro ⟨L,_,ok⟩
  unfold accept at ok
  split at ok
  · cases ok
  rw [verify_eq a h] at ok
  exact check_sound ok

end ENX.Sharing.Grid
