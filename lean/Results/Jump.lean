import Results.Fast
/-! Store the answer to the full carry on each immutable row.
A partial carry tests the position once and may reuse this answer. -/
namespace ENX.Scan.Flat.Jump

def lookup (M : List Job) : Nat → Job
  | 0 => .done 0
  | i+1 => M[i]?.getD (.done 0)

structure Store where
  rows : Heap
  memo : List Job
  len : memo.length = rows.length
  back : ∀ i, i ≤ rows.length → (read rows i).parent ≤ rows.length
  ok : ∀ i, i ≤ rows.length → lookup memo i = chase rows i (read rows i).last

variable {A : Store} {i j f : Nat}

def blank : Store :=
  ⟨[],[],rfl,fun i h => by (have : i = 0 := by simpa using h); subst i; exact Nat.le_refl _,
    fun i h => by (have : i = 0 := by simpa using h); subst i; rfl⟩
theorem frozen (A : Store) (D : Heap) (l : i ≤ A.rows.length) (j : Nat) :
    chase (A.rows ++ D) i j = chase A.rows i j := by
  induction j generalizing i with
  | zero => rw [chase,chase,read_old l]
  | succ j ih =>
    rw [chase,chase,read_old l]
    split
    · exact ih (A.back _ l)
    · rfl

def hop (A : Store) (i : Nat) : Nat → Job
  | 0 => .done (read A.rows i).parent
  | j+1 => if (read A.rows i).last = j+1 then lookup A.memo i else .ask i (j+1)

theorem hop_eq (A : Store) (i j : Nat) : hop A i j = chase A.rows i j := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [hop,chase]
    split
    next e =>
      have l : i ≤ A.rows.length := by
        cases i with
        | zero => omega
        | succ i =>
          by_cases h : i < A.rows.length
          · omega
          · simp [read,List.getElem?_eq_none (by omega : A.rows.length ≤ i)] at e
      rw [A.ok _ l,e,chase,ite_eq_left e]
    · rfl

def cache (A : Store) (r : Row) : Job :=
  match r.last with
  | 0 => .done r.parent
  | j+1 => hop A r.parent j

theorem cache_eq (A : Store) (r : Row) (l : r.parent ≤ A.rows.length) :
    cache A r = chase (A.rows ++ [r]) (A.rows.length+1) r.last := by
  unfold cache
  cases e : r.last with
  | zero => rw [chase,read_new]
  | succ j =>
    simp only [hop_eq]
    rw [chase,read_new,e,ite_eq_left rfl,frozen A [r] l]

def save (A : Store) (r : Row) (l : r.parent ≤ A.rows.length) : Store where
  rows := A.rows ++ [r]
  memo := A.memo ++ [cache A r]
  len := by simp [A.len]
  back := by
    intro i h
    simp only [List.length_append,List.length_cons,List.length_nil] at h ⊢
    by_cases g : i ≤ A.rows.length
    · rw [read_old g]; exact Nat.le.step (A.back i g)
    · rw [show i=A.rows.length+1 by omega,read_new]; omega
  ok := by
    intro i h
    simp only [List.length_append,List.length_cons,List.length_nil] at h
    by_cases g : i ≤ A.rows.length
    · rw [read_old g,frozen A [r] g,← A.ok _ g]
      cases i with
      | zero => rfl
      | succ i => rw [lookup,lookup,List.getElem?_append_left (by rw [A.len]; omega)]
    · rw [show i=A.rows.length+1 by omega,read_new,← cache_eq A r l]
      simp [lookup,← A.len]

theorem live_addr {H : Heap} {a : Nat} (h : (read H i).state = some a) : i ≤ H.length := by
  cases i with
  | zero => omega
  | succ i =>
    by_cases g : i < H.length
    · omega
    · simp [read,List.getElem?_eq_none (by omega : H.length ≤ i)] at h

def plan (A : Store) (i j c : Nat) : Nat × Job :=
  match (read A.rows i).state with
  | none => (c+1,hop A i (read A.rows i).last)
  | some _ => (c,.ask i (j-c))

theorem plan_eq (A : Store) (i j c : Nat) : plan A i j c = order A.rows i j c := by
  simp only [plan,order,hop_eq]
  cases (read A.rows i).state <;> rfl

structure Out (A : Store) where
  db : Store
  ptr : Nat
  grows : A.rows.length ≤ db.rows.length

def view (z : Out A) := (z.db.rows,z.ptr)

def push (z : Out A) (i j c : Nat) (l : i ≤ A.rows.length) (s : Option Nat) : Out A :=
  ⟨save z.db ⟨(read A.rows i).top,j,c,i,s⟩ (Nat.le_trans l z.grows),
    z.db.rows.length+1,by simpa [save] using Nat.le.step z.grows⟩

def insert (A : Store) : Nat → Nat → Nat → Option (Out A)
  | 0,_,_ => none
  | f+1,i,j =>
    let d := read A.rows i
    match h : d.state with
    | none => none
    | some a =>
      if (read A.rows a).top = 0 then
        some (push ⟨A,i,Nat.le_refl _⟩ i j d.shift (live_addr h) none)
      else
        let (c,p) := plan A a j d.shift
        let z : Option (Out A) := match p with
          | .done b => some ⟨A,b,Nat.le_refl _⟩
          | .ask b u => insert A f b u
        z.map fun r => push r i j c (live_addr h) (some r.ptr)

theorem insert_eq (A : Store) (f i j : Nat) :
    (insert A f i j).map view = add f A.rows i j := by
  induction f generalizing i j with
  | zero => rfl
  | succ f ih =>
    rw [insert,add]
    dsimp only
    split
    next e => rw [e]; rfl
    next a e =>
      simp only [e,plan_eq]
      split
      · rfl
      · cases p : order A.rows a j (read A.rows i).shift with
        | mk c b =>
          cases b with
          | done => rfl
          | ask b u =>
            simp only [Job.run,← ih]
            cases insert A f b u <;> rfl
end ENX.Scan.Flat.Jump
