import Results.Traversal
import Results.Bits

namespace ENX.Scan.Flat
open ENX.Binary

variable {x y w k i j d n : Nat} {t : Rat} {H : Heap} {s : Bool}

def setup (w x y : Nat) : QR :=
  let a := Binary.divide w y w x
  let b := sub w y a.rem 0
  ⟨a.quot,b.num,a.cells+b.cells⟩

theorem setup_ok (p : 0 ≤ t) (hx : t.num.toNat < 2^w) (hy : t.den < 2^w) :
    let a := setup w t.num.toNat t.den
    a.quot = t.floor.toNat ∧ a.rem = seed t t.floor.toNat ∧
    a.cells = w*(w+1)+w := by
  obtain ⟨q,r,c⟩ := Binary.divide_ok hx hy t.den_pos
  have m := Nat.mod_lt t.num.toNat t.den_pos
  obtain ⟨cnt,_,diff⟩ := compare_sub hy (Nat.lt_trans m hy)
  have e : t.floor.toNat = t.num.toNat / t.den := by
    rw [Rat.floor_def,← Int.toNat_of_nonneg (Rat.num_nonneg.mpr p),← Int.natCast_ediv,
      Int.toNat_natCast,Int.toNat_natCast]
  simp only [setup,q,r,c,cnt,diff (Nat.le_of_lt m),e,seed,Nat.succ_mul]
  have := Nat.mod_add_div t.num.toNat t.den
  rw [Nat.mul_comm _ t.den]
  refine ⟨trivial,?_,trivial⟩
  generalize t.num.toNat = u at this ⊢
  omega

/-- On an exact half strict mode emits zero and retains the full divisor. -/
def emit (s : Bool) (w y d : Nat) : Bool × Nat × Nat :=
  let a := sub (w+1) (2*d) y 0
  let l := (a.borrow == 0) && (!s || a.num != 0)
  (l,if l then a.num else 2*d,a.cells)

theorem emit_ok (s : Bool) (hy : y < 2^w) (l : d ≤ y) :
    emit s w y d = (takeBit s y d,residue s y d,w+1) := by
  obtain ⟨c,r,sd⟩ := compare_sub (w:=w+1) (x:=2*d) (y:=y)
    (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega)
  unfold emit residue
  dsimp only
  by_cases h : y ≤ 2*d
  · rw [r.mpr h,sd h,c]
    by_cases u : y < 2*d
    · cases s <;> simp [takeBit,h,u,show 2*d-y ≠ 0 by omega]
    · cases s <;> simp [takeBit,h,u,show 2*d-y = 0 by omega]
  · have u := mt r.mp h
    cases s <;> simp [takeBit,u,c,h,show ¬ y < 2*d by omega]

def idxWidth (k : Nat) := 2*((k+1).log2+1)

theorem addr_lt (k : Nat) : rows k + 1 < 2^(idxWidth k) := by
  have h : k+1 < 2^((k+1).log2+1) := Nat.lt_log2_self
  have hh := Nat.mul_lt_mul_of_lt_of_lt h h
  rw [← Nat.pow_add,Nat.mul_succ] at hh
  rw [idxWidth,Nat.two_mul,rows]
  omega

theorem safe_fields (h : Safe k H) (l : i ≤ H.length) :
    Fits k H.length (read H i) := by
  induction h with
  | nil =>
    have : i = 0 := by simpa using l
    simp [this,Fits,read]
  | @add A a h f ih =>
    simp only [List.length_append,List.length_cons,List.length_nil] at l ⊢
    by_cases z : i ≤ A.length
    · rw [read_old z]
      obtain ⟨p,q,r,b,c⟩ := ih z
      exact ⟨p,q,r,by omega,fun v e => Nat.le.step (c v e)⟩
    · rw [show i=A.length+1 by omega,read_new]
      obtain ⟨p,q,r,b,c⟩ := f
      exact ⟨p,q,r,by omega,fun v e => Nat.le.step (c v e)⟩


theorem row_bits (h : Safe k H) (u : H.length ≤ rows k) (l : i ≤ H.length) :
    let a := read H i
    let v := 2^idxWidth k
    a.top+1 < v ∧ a.last+1 < v ∧ a.shift+1 < v ∧
      a.parent+1 < v ∧ ∀ b, a.state = some b → b+1 < v := by
  obtain ⟨p,q,r,b,c⟩ := safe_fields h l
  have := addr_lt k
  have g : k ≤ rows k := by rw [rows,Nat.succ_mul]; omega
  intro a v
  unfold a v
  exact ⟨by omega,by omega,by omega,by omega,fun z e => by have := c z e; omega⟩

def dec (w x : Nat) :=
  let a := sub w x 1 0
  (if a.borrow = 0 then a.num else 0,a.cells)

theorem dec_ok (hx : x < 2^w) (l : 0 < w) : dec w x = (x-1,w) := by
  have p : 1 < 2^w := Nat.lt_of_le_of_lt l Nat.lt_two_pow_self
  obtain ⟨c,r,e⟩ := compare_sub hx p
  unfold dec
  dsimp only
  rw [c]
  split
  next h => rw [e (r.mp h)]
  next h => have := mt r.mpr h; rw [show x-1=0 by omega]

def update (s : Bool) (w y : Nat) (a : Cursor) (j : Nat) : Cursor × Nat :=
  let (l,r,c) := emit s w y a.rem
  let stay : Cursor := ⟨a.rows,a.ptr,r,2*a.num⟩
  if l then
    match add (read a.rows a.ptr).top a.rows a.ptr j with
    | none => (stay,c)
    | some (G,p) =>
      let z := dec (w+j+1) (2*a.num)
      (⟨G,p,r,z.1⟩,c+z.2)
  else (stay,c)

theorem update_ok {a : Cursor} (s : Bool) (hy : y < 2^w) (l : a.rem ≤ y)
    (u : 2*a.num < 2^(w+j+1)) :
    (update s w y a j).1 = advance s y a j ∧ (update s w y a j).2 ≤ w+1+(w+j+1) := by
  simp only [update,emit_ok s hy l,dec_ok u (Nat.succ_pos _),advance]
  split
  · split <;> simp_all
  · simp

def drive (s : Bool) (w x y : Nat) : Nat → Cursor × Nat
  | 0 =>
    let a := setup w x y
    (⟨init (a.quot+1),a.quot+1,a.rem,a.quot+1⟩,a.cells)
  | j+1 =>
    let a := drive s w x y j
    let b := update s w y a.1 (j+1)
    (b.1,a.2+b.2)

theorem drive_ok (p : 0 ≤ t) (hx : t.num.toNat < 2^w) (hy : t.den < 2^w)
    (lo : ¬ meets s t (t.floor.toNat:Rat))
    (hi : meets s t ((t.floor.toNat:Rat)+1)) (j : Nat) :
    let z := drive s w t.num.toNat t.den j
    z.1 = currentRow s t j ∧ z.2 ≤ w*(w+1)+w+j*(w+1+(w+j+1)) := by
  have f : t.floor.toNat < 2^w := by
    have e : t.floor.toNat = t.num.toNat/t.den := by
      rw [Rat.floor_def,← Int.toNat_of_nonneg (Rat.num_nonneg.mpr p),← Int.natCast_ediv,
        Int.toNat_natCast,Int.toNat_natCast]
    rw [e]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) hx
  induction j with
  | zero =>
    obtain ⟨q,r,c⟩ := setup_ok p hx hy
    simp [drive,currentRow,run,q,r,c]
  | succ j ih =>
    have h := (run_ok lo hi (Nat.le_max_right j (t.floor.toNat+1)) (Nat.le_max_left ..)).1
    have r : (currentRow s t j).rem ≤ t.den := by
      rw [currentRow,h.rem]
      exact (Scan.divide_ok lo hi j).size
    have u : 2*(currentRow s t j).num < 2^(w+(j+1)+1) := by
      rw [currentRow,h.num,Nat.pow_succ,Nat.add_succ,Nat.pow_succ,Nat.pow_add]
      have le := Nat.le_trans (num_le s t.den t.floor.toNat (seed t t.floor.toNat) j)
        (Nat.mul_le_mul_right (2^j) f)
      have := Nat.two_pow_pos (w+j)
      rw [Nat.pow_add] at this
      omega
    obtain ⟨eq,lt⟩ := update_ok s hy r u
    simp only [drive,ih.1,eq]
    refine ⟨rfl,Nat.le_trans (Nat.add_le_add ih.2 lt) ?_⟩
    rw [Nat.succ_mul j,Nat.add_assoc]
    have := Nat.mul_le_mul_left j (show w+1+(w+j+1) ≤ w+1+(w+(j+1)+1) by omega)
    omega
end ENX.Scan.Flat

