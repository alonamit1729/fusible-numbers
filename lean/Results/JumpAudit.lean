import Results.Cached
/-! Check addresses, list growth and the fuel tariff for jump records. -/
namespace ENX.Scan.Flat.Jump
variable {A : Store} {f i j n k w : Nat} {s : Bool} {t : Rat}

def FitsJob (k n : Nat) : Job → Prop
  | .done p => p ≤ n
  | .ask p d => p ≤ n ∧ d ≤ k

theorem chase_fits {H : Heap} (h : Safe k H) (u : i ≤ H.length) (l : j ≤ k) :
    FitsJob k H.length (chase H i j) := by
  induction j generalizing i with
  | zero => exact (safe_fields h u).2.2.2.1
  | succ j ih =>
    rw [chase]
    split
    · exact ih (safe_fields h u).2.2.2.1 (by omega)
    · exact ⟨u,l⟩

theorem memo_fits (h : Safe k A.rows) (u : i ≤ A.rows.length) :
    FitsJob k A.rows.length (lookup A.memo i) := by
  rw [A.ok _ u]
  exact chase_fits h u (safe_fields h u).2.1

theorem walk_fits (h : Input t w) (p : 0 ≤ t) (lo : ¬ meets s t (t.floor.toNat:Rat))
    (hi : meets s t ((t.floor.toNat:Rat)+1)) (lt : t.floor.toNat < k)
    (l : t.floor.toNat < (k+1).log2) (le : j ≤ k) :
    let a := walk s w t.num.toNat t.den j
    a.db.memo.length = a.db.rows.length ∧ a.db.rows.length ≤ cap k ∧
    ∀ i, i ≤ a.db.rows.length → FitsJob k a.db.rows.length (lookup a.db.memo i) := by
  intro a
  have e : a.db.rows = (currentRow s t j).rows := congrArg Cursor.rows (cursor_eq h p lo hi j)
  have u : Safe k a.db.rows := by rw [e]; exact (run_ok lo hi lt le).1.safe
  exact ⟨a.db.len,by rw [e]; exact short_rows lo hi lt l le,fun _ b => memo_fits u b⟩

/-- Count positive fuel frames on the actual branch, including a rejecting one. -/
def calls (A : Store) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | f+1,i,j =>
    let r := read A.rows i
    match r.state with
    | none => 1
    | some a =>
      if (read A.rows a).top = 0 then 1 else
      match (plan A a j r.shift).2 with
      | .done _ => 1
      | .ask p d => calls A f p d + 1

theorem calls_le (A : Store) (f i j : Nat) :
    allocated f A.rows i j ≤ calls A f i j ∧ calls A f i j ≤ f := by
  induction f generalizing i j with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ f ih =>
    rw [allocated,calls]
    dsimp only
    cases e : (read A.rows i).state with
    | none => simp
    | some a =>
      simp only [plan_eq]
      split
      · omega
      · cases v : (order A.rows a j (read A.rows i).shift).2 with
        | done => simp
        | ask p d =>
          have := ih p d
          simp only
          split <;> omega

theorem insert_growth {z : Out A} (e : insert A f i j = some z) :
    z.db.rows.length = A.rows.length + allocated f A.rows i j ∧
    z.db.rows.length ≤ A.rows.length + calls A f i j ∧ z.ptr = z.db.rows.length := by
  have h := allocation A.rows f i j
  rw [← insert_eq,e] at h
  simp only [Option.map_some,view] at h
  exact ⟨h.1,h.1 ▸ Nat.add_le_add_left (calls_le A f i j).1 _,h.2.2⟩

/-- Reserve twelve accesses per call and six per frame for list lengths,
stop and fuel lookups. Count a list extension as two visits per slot. -/
def allowance (A : Store) (f i j : Nat) :=
  let c := calls A f i j
  let a := allocated f A.rows i j
  (6+12*c+4*a)*(A.rows.length+a+1)

theorem allowance_le (A : Store) (f i j : Nat) :
    allowance A f i j ≤ tariff A.rows.length f := by
  have := calls_le A f i j
  unfold allowance tariff
  exact Nat.mul_le_mul (by omega) (by omega)
end ENX.Scan.Flat.Jump
