import Results.Flat

/-! Sequential list access in the Section 15 implementation.
The zero address is a sentinel and consumes a single probe.
The other addresses are one-based. The counter includes an end test. -/
namespace ENX.Scan.Flat

def seek : Heap → Nat → Option Row × Nat
  | [], _ => (none,1)
  | d::_, 0 => (some d,1)
  | _::ds, i+1 => let (r,n) := seek ds i; (r,n+1)

def fetch (H : Heap) : Nat → Row × Nat
  | 0 => (⟨0,0,0,0,none⟩,1)
  | i+1 => let (r,n) := seek H i; (r.getD ⟨0,0,0,0,none⟩,n)

theorem seek_ok (H : Heap) (i : Nat) :
    (seek H i).1 = H[i]? ∧ (seek H i).2 = min H.length i + 1 := by
  induction H generalizing i with
  | nil => simp [seek]
  | cons d ds ih =>
    cases i with
    | zero => simp [seek]
    | succ i => simp only [seek,List.getElem?_cons_succ,List.length_cons,(ih i).1,(ih i).2,true_and]
                simp

theorem fetch_ok (H : Heap) (i : Nat) :
    (fetch H i).1 = read H i ∧ (fetch H i).2 ≤ H.length+1 := by
  cases i with
  | zero => exact ⟨rfl,by simp [fetch]⟩
  | succ i =>
    simp only [fetch,read,(seek_ok H i).1,(seek_ok H i).2]
    simp; omega

/-- One scan of the old list constructs the longer list and obtains
the new address. All new rows persist until the end of the scan. -/
def write (d : Row) : Heap → Heap × Nat
  | [] => ([d],1)
  | a::H => let (G,i) := write d H; (a::G,i+1)

theorem write_ok (H : Heap) (d : Row) :
    write d H = (H ++ [d],H.length+1) := by
  induction H with
  | nil => rfl
  | cons a H ih => simp [write,ih]

/-- Copy and allocation charges for a list built from the empty list.
We allow a second traversal for measuring the length. -/
def writes : Nat → Nat
  | 0 => 0
  | n+1 => writes n + 2*(n+1)

theorem writes_eq (n : Nat) : writes n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [writes,ih]; grind

/-- Failure never discards a successful inner allocation. On the way
back up a successful branch exactly one row is added per level. -/
def allocated : Nat → Heap → Nat → Nat → Nat
  | 0,_,_,_ => 0
  | f+1,H,i,j =>
    let d := read H i
    match d.state with
    | none => 0
    | some a =>
      if (read H a).top = 0 then 1 else
      match (order H a j d.shift).2 with
      | .done _ => 1
      | .ask p u =>
        let n := allocated f H p u
        if n = 0 then 0 else n+1

theorem allocation (H : Heap) (f i j : Nat) :
    match add f H i j with
    | none => allocated f H i j = 0
    | some (G,b) => G.length = H.length + allocated f H i j ∧
        0 < allocated f H i j ∧ b = G.length := by
  induction f generalizing i j with
  | zero => simp [add,allocated]
  | succ f ih =>
    rw [add,allocated]
    dsimp only
    cases e : (read H i).state with
    | none => rfl
    | some a =>
      simp only
      by_cases a0 : (read H a).top = 0
      · simp [put,a0]
      · simp only [ite_eq_right a0]
        cases h : order H a j (read H i).shift with
        | mk c p =>
          cases p with
          | done b => simp [Job.run,put]
          | ask b u =>
            have h' := ih b u
            cases l : add f H b u with
            | none => simp [Job.run,l] at h' ⊢; exact h'
            | some pair =>
              obtain ⟨G,v⟩ := pair
              simp [Job.run,l,put] at h' ⊢
              split <;> omega

def probes (H : Heap) (i : Nat) := (fetch H i).2

def chaseReads (H : Heap) (i : Nat) : Nat → Nat
  | 0 => probes H i
  | j+1 => probes H i + if (read H i).last = j+1 then chaseReads H (read H i).parent j else 0

theorem chase_le (H : Heap) (i j : Nat) :
    chaseReads H i j ≤ (H.length+1) * hops H i j := by
  have l : probes H i ≤ H.length+1 := (fetch_ok H i).2
  induction j generalizing i with
  | zero => simpa [chaseReads,hops] using l
  | succ j ih =>
    rw [chaseReads,hops]
    split
    · have := ih (read H i).parent (fetch_ok _ _).2
      rw [Nat.mul_succ]
      omega
    · simpa using l


/-- The state row is read once to check zero and once by order.
Within chase a row is retained across the comparison and parent access. -/
def addReads : Nat → Heap → Nat → Nat → Nat
  | 0,_,_,_ => 0
  | f+1,H,i,j =>
    let d := read H i
    probes H i + match d.state with
    | none => 0
    | some b =>
      probes H b + if (read H b).top = 0 then 0 else
      let extra := if (read H b).state.isSome then 0 else chaseReads H b (read H b).last
      probes H b + extra + match (order H b j d.shift).2 with
        | .done _ => 0
        | .ask p u => addReads f H p u

theorem probes_le (H : Heap) (i : Nat) : probes H i ≤ H.length+1 := (fetch_ok H i).2

theorem addReads_le (H : Heap) (f i j : Nat) :
    addReads f H i j ≤ 3*((H.length+1)*meter f H i j) := by
  induction f generalizing i j with
  | zero => simp [addReads,meter]
  | succ f ih =>
    have := probes_le H i
    rw [addReads,meter]
    dsimp only
    cases e : (read H i).state with
    | none => simp; omega
    | some b =>
      have := probes_le H b
      simp only
      split
      · simp; omega
      · have := chase_le H b (read H b).last
        cases h : (order H b j (read H i).shift).2 with
        | done p =>
          split <;> simp only [Nat.mul_add,Nat.mul_one,Nat.mul_zero] <;> omega
        | ask p u =>
          have := ih p u
          split <;> simp only [Nat.mul_add,Nat.mul_one,Nat.mul_zero] <;> omega

/-- Allow an exhaustion test before every decision even for weak mode. -/
def stepReads (s : Bool) (q : Nat) (a : Cursor) (j : Nat) :=
  probes a.rows a.ptr + if takeBit s q a.rem then
    probes a.rows a.ptr + addReads (read a.rows a.ptr).top a.rows a.ptr j else 0

theorem stepReads_le (s : Bool) (q : Nat) (a : Cursor) (j : Nat) :
    stepReads s q a j ≤ 3*((a.rows.length+1)*charge s q a j) := by
  have := probes_le a.rows a.ptr
  have := addReads_le a.rows (read a.rows a.ptr).top a.ptr j
  unfold stepReads charge
  split <;> rw [Nat.mul_add,Nat.mul_one] <;> omega

def reads (s : Bool) (q n d : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => reads s q n d j + stepReads s q (run s q n d j) (j+1)

variable {t : Rat} {n k i : Nat} {s : Bool}

def rows (k : Nat) := (k+1)*k

theorem reads_le (lo : ¬ meets s t (n:Rat)) (hi : meets s t ((n:Rat)+1))
    (nk : n < k) (le : i ≤ k) :
    reads s t.den n (seed t n) i ≤
      3*((rows k+1)*cost s t.den n (seed t n) i) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h := (resources lo hi nk (show j ≤ k by omega)).2.1
    rw [reads,cost,Nat.mul_add,Nat.mul_add 3]
    exact Nat.add_le_add (ih (by omega)) (Nat.le_trans (stepReads_le ..)
      (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ (Nat.succ_le_succ h))))

def visits (s : Bool) (q n d j : Nat) :=
  let a := run s q n d j
  reads s q n d j + probes a.rows a.ptr + writes a.rows.length

def listBound (k : Nat) := 3*((rows k+1)*cubic k) + (rows k+1) + rows k*(rows k+1)

theorem visits_le (lo : ¬ meets s t (n:Rat)) (hi : meets s t ((n:Rat)+1))
    (nk : n < k) (le : i ≤ k) :
    visits s t.den n (seed t n) i ≤ listBound k := by
  obtain ⟨_,l,_,_,_,c⟩ := resources lo hi nk le
  have h := Nat.le_trans (reads_le lo hi nk le) (Nat.mul_le_mul_left 3
    (Nat.mul_le_mul_left _ c))
  simp only [visits,writes_eq,listBound]
  exact Nat.add_le_add (Nat.add_le_add h (Nat.le_trans (probes_le ..) (Nat.succ_le_succ l)))
    (Nat.mul_le_mul l (Nat.succ_le_succ l))
end ENX.Scan.Flat
