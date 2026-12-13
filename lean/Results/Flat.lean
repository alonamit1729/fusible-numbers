import Results.FlatCost
namespace ENX.Scan.Flat

def currentRow (s : Bool) (t : Rat) (j : Nat) :=
  run s t.den t.floor.toNat (seed t t.floor.toNat) j

def done (a : Cursor) : Bool := (read a.rows a.ptr).state.isNone
def answer (a : Cursor) (j : Nat) := mkRat a.num (2^j)

variable {t : Rat} {a : Cursor} {b : Pack} {k j : Nat}

theorem Tracks.answer_eq (h : Tracks k a b) (j : Nat) : answer a j = output b j := by
  rw [answer,output,h.num]

theorem Tracks.done_iff (h : Tracks k a b) : done a = true ↔ b.recd.state = none := by
  have e := h.ref.fields.2.2.2
  unfold done
  cases x : (read a.rows a.ptr).state <;> cases y : b.recd.state <;>
    simp [x,y] at e ⊢

theorem tracks_strict (p : 0 ≤ t) (j : Nat) :
    Tracks (max j (t.floor.toNat+1)) (currentRow true t j) (current true t j) :=
  (run_ok (s:=true) (t:=t) (n:=t.floor.toNat) (Rat.not_lt.mpr (unit_floor p).1)
    (unit_floor p).2 (Nat.le_max_right _ _) (Nat.le_max_left _ _)).1

theorem halt (p : 0 ≤ t) (j : Nat) :
    done (currentRow true t j) = true ↔ (strict t).den.log2 ≤ j :=
  (tracks_strict p j).done_iff.trans (strict_stop p j)

def loop (t : Rat) (p : 0 ≤ t) (j : Nat) (a : Cursor) (e : a = currentRow true t j) :
    {z : Rat // z = strict t} :=
  if l : done a then
    ⟨answer a j, by
      subst a
      rw [(tracks_strict p j).answer_eq]
      exact strict_out p j ((tracks_strict p j).done_iff.mp l)⟩
  else loop t p (j+1) (advance true t.den a (j+1)) (by subst a; rfl)
termination_by depth t p - j
decreasing_by
  rw [depth_eq p (strict_ok _)]
  rw [e,halt p] at l
  omega

def next (t : Rat) : Rat :=
  if p : 0 ≤ t then (loop t p 0 (currentRow true t 0) rfl).val else 0

theorem next_eq (t : Rat) : next t = strict t := by
  unfold next
  split
  next p => exact (loop t p 0 (currentRow true t 0) rfl).property
  next p => rw [strict,dite_eq_right p]

def grid (t : Rat) (k : Nat) : Rat :=
  if t < 0 then 0 else
    let n := t.floor.toNat
    if t = (n:Rat) ∨ k ≤ n then t else answer (currentRow false t k) k

theorem grid_eq (t : Rat) (k : Nat) : grid t k = weakGrid t k := by
  rw [← binaryGrid_eq]
  unfold grid binaryGrid
  split
  · rfl
  next h =>
    dsimp only
    split
    · rfl
    next g =>
      obtain ⟨l,u⟩ := unit_floor (Rat.not_lt.mp h)
      have w := (run_ok (s:=false) (t:=t) (n:=t.floor.toNat) (k:=k)
        (show ¬ t ≤ _ by grind only) (Rat.le_of_lt u) (by omega) (Nat.le_refl _)).1
      exact w.answer_eq k

def test (t : Rat) : Bool :=
  decide (t.den = 2^t.den.log2) && decide (grid t t.den.log2 = t)

def ceiling (t : Rat) : Rat :=
  if t.den = 2^t.den.log2 then grid t t.den.log2 else next t

theorem flat_algorithms (t : Rat) :
    (test t = true ↔ ENX.F t) ∧
    (ENX.F (ceiling t) ∧ t ≤ ceiling t ∧ ∀ z, ENX.F z → t ≤ z → ceiling t ≤ z) ∧
    (ENX.F (next t) ∧ t < next t ∧ ∀ z, ENX.F z → t < z → next t ≤ z) := by
  have w : ceiling t = weak t := by rw [ceiling,weak,grid_eq,next_eq]
  have e : test t = member t := by rw [test,member,grid_eq]
  rw [w,e,next_eq]
  exact ⟨member_iff _,successors _⟩

theorem output_bounds (p : 0 ≤ t) :
    let k := (next t).den.log2
    let n := t.floor.toNat
    n < k ∧ ∀ j, j ≤ k →
      let a := currentRow true t j
      (done a = true ↔ k = j) ∧
      Safe k a.rows ∧ a.rows.length ≤ (k+1)*k ∧ a.ptr ≤ a.rows.length ∧
      a.rem ≤ t.den ∧ a.num < 2^(2*k) ∧
      cost true t.den n (seed t n) j ≤ cubic k := by
  rw [next_eq]
  intro k n
  refine ⟨top_le_output p,?_⟩
  intro j le a
  exact ⟨(halt p j).trans (by change k ≤ j ↔ _; omega),
    resources (s:=true) (t:=t) (n:=n) (Rat.not_lt.mpr (unit_floor p).1)
      (unit_floor p).2 (top_le_output p) le⟩
end ENX.Scan.Flat
