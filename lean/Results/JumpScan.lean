import Results.Jump
/-! One lookup of a cached job replaces the whole carry chain. Charge
16 full list passes per positive fuel slot plus a framing slot, using
the pre-step length plus fuel plus one as the pass length. -/
namespace ENX.Scan.Flat.Jump

def base : (n : Nat) → {A : Store // A.rows.length = n}
  | 0 => ⟨blank,rfl⟩
  | n+1 =>
    let a := base n
    ⟨save a.val ⟨n+1,0,0,n,some n⟩ (Nat.le_of_eq a.property.symm),
      by simp [save,a.property]⟩

theorem base_eq (n : Nat) : (base n).val.rows = init n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (base n).val.rows ++ [_] = _
    rw [ih,init]

structure Frame where
  db : Store
  ptr : Nat
  rem : Nat
  num : Nat
  cells : Nat
  ticks : Nat

def data (a : Frame) : Cursor × Nat :=
  (⟨a.db.rows,a.ptr,a.rem,a.num⟩,a.cells)

def tariff (L f : Nat) := 16*(f+1)*(L+f+1)

def first (w x y : Nat) : Frame :=
  let b := setup w x y
  let h := b.quot+1
  ⟨(base h).val,h,b.rem,h,b.cells,tariff 0 h⟩

def tick (s : Bool) (w y j : Nat) (a : Frame) : Frame :=
  let (l,r,c) := emit s w y a.rem
  let f := (read a.db.rows a.ptr).top
  let v := a.ticks + tariff a.db.rows.length f
  let stay := {a with rem := r, num := 2*a.num, cells := a.cells+c, ticks := v}
  if l then
    match insert a.db f a.ptr j with
    | none => stay
    | some z =>
      let b := dec (w+j+1) (2*a.num)
      ⟨z.db,z.ptr,r,b.1,a.cells+(c+b.2),v⟩
  else stay

theorem tick_data (s : Bool) (w y j : Nat) (a : Frame) :
    data (tick s w y j a) =
      let b := update s w y (data a).1 j
      (b.1,a.cells+b.2) := by
  simp only [tick,update,data,← insert_eq]
  split
  · cases insert a.db (read a.db.rows a.ptr).top a.ptr j <;> rfl
  · rfl

theorem tick_cost (s : Bool) (w y j : Nat) (a : Frame) :
    (tick s w y j a).ticks = a.ticks +
      tariff a.db.rows.length (read a.db.rows a.ptr).top := by
  simp only [tick]
  split
  · split <;> rfl
  · rfl

def walk (s : Bool) (w x y : Nat) : Nat → Frame
  | 0 => first w x y
  | j+1 => tick s w y (j+1) (walk s w x y j)

theorem walk_eq (s : Bool) (w x y j : Nat) : data (walk s w x y j) = drive s w x y j := by
  induction j with
  | zero => simp only [walk,first,drive,data,base_eq]
  | succ j ih =>
    have e := congrArg Prod.snd ih
    change (walk s w x y j).cells = _ at e
    simp only [walk,tick_data,ih,e,drive]

variable {s : Bool} {w j N : Nat} {t : Rat}

theorem cursor_eq (h : Input t w) (p : 0 ≤ t) (lo : ¬ meets s t (t.floor.toNat:Rat))
    (hi : meets s t ((t.floor.toNat:Rat)+1)) (j : Nat) :
    (data (walk s w t.num.toNat t.den j)).1 = currentRow s t j := by
  rw [walk_eq]; exact (drive_ok p h.x h.y lo hi j).1

def volume (N : Nat) := (N+1)*tariff (cap N) (N+1).log2

theorem tariff_mono {L f B k : Nat} (l : L ≤ B) (d : f ≤ k) :
    tariff L f ≤ tariff B k := by
  unfold tariff
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

theorem walk_cost (h : Input t w) (p : 0 ≤ t) (lo : ¬ meets s t (t.floor.toNat:Rat))
    (hi : meets s t ((t.floor.toNat:Rat)+1)) (lt : t.floor.toNat < N)
    (l : t.floor.toNat < (N+1).log2) (le : j ≤ N) :
    (walk s w t.num.toNat t.den j).ticks ≤ (j+1)*tariff (cap N) (N+1).log2 := by
  induction j with
  | zero =>
    simp only [walk,first,h.start p,Nat.zero_add,Nat.one_mul]
    exact tariff_mono (Nat.zero_le _) l
  | succ j ih =>
    have lj : j ≤ N := by omega
    have ref := (run_ok lo hi lt lj).1.ref
    rw [(divide_ok lo hi j).eq] at ref
    have b := (scan_ok lo hi j).2
    rw [walk,tick_cost,Nat.succ_mul (j+1)]
    refine Nat.add_le_add (ih lj) ?_
    let a := walk s w t.num.toNat t.den j
    change tariff (data a).1.rows.length (read (data a).1.rows (data a).1.ptr).top ≤ _
    unfold a
    rw [cursor_eq h p lo hi j,currentRow,ref.fields.1]
    exact tariff_mono (short_rows lo hi lt l lj) (Nat.le_trans b l)
end ENX.Scan.Flat.Jump
