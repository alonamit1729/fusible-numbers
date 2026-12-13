import Results.Heap

namespace ENX.Scan.Flat

/-- Count one for each chase visit, including the terminal lookup. -/
def hops (H : Heap) (i : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => if (read H i).last = j+1 then hops H (read H i).parent j + 1 else 1

/-- One charge per positive-fuel invocation of add, plus the chase visits.
Each such invocation reads a bounded number of rows besides the chase. -/
def meter : Nat → Heap → Nat → Nat → Nat
  | 0,_,_,_ => 0
  | fuel+1,H,i,j =>
    let d := read H i
    match d.state with
    | none => 1
    | some b =>
      if (read H b).top = 0 then 1 else
      let extra := if (read H b).state.isSome then 0 else hops H b (read H b).last
      1 + extra + match (order H b j d.shift).2 with
        | .done _ => 0
        | .ask p u => meter fuel H p u

variable {H : Heap} {r : R} {i k n : Nat} {s : Bool} {t : Rat}

theorem hops_eq (e : Ref H i r) (j : Nat) : hops H i j = visits r j := by
  induction j generalizing i r with
  | zero => rfl
  | succ j ih =>
    rw [hops,visits,e.fields.2.1]
    split
    · rw [ih e.par]
    · rfl

theorem meter_eq (e : Ref H i r) (fuel j : Nat) : meter fuel H i j = work fuel r j := by
  induction fuel generalizing i r j with
  | zero => rfl
  | succ fuel ih =>
    cases h : r.state with
    | none => simp [meter,e.dead h,work,h]
    | some a =>
      obtain ⟨b,l,f⟩ := e.live h
      have rel := (order_ok f j r.shift).2
      simp only [meter,l,work,h,e.fields.2.2.1,f.fields.1,f.fields.2.2.2,
        f.fields.2.1,hops_eq f]
      generalize (order H b j r.shift).2 = x at rel ⊢
      generalize (request a j r.shift).2 = y at rel ⊢
      cases rel with
      | done => rfl
      | ask w => simp only [ih w]

def charge (s : Bool) (q : Nat) (a : Cursor) (j : Nat) :=
  1 + if takeBit s q a.rem then meter (read a.rows a.ptr).top a.rows a.ptr j else 0

def cost (s : Bool) (q n d : Nat) : Nat → Nat
  | 0 => n+1
  | i+1 => cost s q n d i + charge s q (run s q n d i) (i+1)

/-- Simultaneous bounds for every prefix through k. All pointers
refer strictly backwards. Remainders and output numerators are separate
registers and never occur as fields of a row. -/
theorem resources (lo : ¬ meets s t (n:Rat)) (hi : meets s t ((n:Rat)+1))
    (nk : n < k) (le : i ≤ k) :
    let a := run s t.den n (seed t n) i
    Safe k a.rows ∧ a.rows.length ≤ (k+1)*k ∧ a.ptr ≤ a.rows.length ∧
    a.rem ≤ t.den ∧ a.num < 2^(2*k) ∧
    cost s t.den n (seed t n) i ≤ cubic k := by
  intro a
  obtain ⟨h,l⟩ := run_ok lo hi nk le
  obtain ⟨rm,nm,_,_⟩ := registers s t n k lo hi nk i le
  have bound : ∀ j, j ≤ k →
      cost s t.den n (seed t n) j ≤ k + j*(1+k*(k+1)) := by
    intro j lj
    induction j with
    | zero => simp [cost]; omega
    | succ j ih =>
      have prev := ih (by omega)
      have tr := (run_ok lo hi nk (show j ≤ k by omega)).1
      have e := (divide_ok lo hi j).eq
      have ref := tr.ref
      rw [e] at ref
      obtain ⟨w,u⟩ := scan_ok lo hi j
      have c := work_le (k:=j+1) (scan s t n j).top w.good w.pos (Nat.lt_succ_of_le w.last)
      have d := Nat.le_trans c (Nat.mul_le_mul (Nat.le_trans u nk) (Nat.succ_le_succ lj))
      rw [cost,Nat.succ_mul j,← Nat.add_assoc]
      apply Nat.add_le_add prev
      rw [charge,ref.fields.1,meter_eq ref]
      split
      · exact Nat.add_le_add_left d _
      · exact Nat.add_le_add_left (Nat.zero_le _) _
  refine ⟨h.safe,Nat.le_trans l (Nat.mul_le_mul (Nat.succ_le_succ le) nk),h.ref.le,
    h.rem.symm ▸ rm,h.num.symm ▸ nm,?_⟩
  exact Nat.le_trans (bound _ le) (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) k)
end ENX.Scan.Flat
