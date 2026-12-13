import Results.BitCost

/-! A single execution of the Section 15 scanner. The second component
counts control events and list visits. Each successful write charges
two passes of its returned address, as in Traversal. -/
namespace ENX.Scan.Flat.Counted

def follow (H : Heap) (i : Nat) : Nat → Job × Nat
  | 0 =>
    let d := fetch H i
    (.done d.1.parent,d.2+1)
  | j+1 =>
    let d := fetch H i
    if d.1.last = j+1 then
      let p := follow H d.1.parent j
      (p.1,d.2+1+p.2)
    else (.ask i (j+1),d.2+1)

theorem fetch_eq (H : Heap) (i : Nat) : fetch H i = (read H i,probes H i) :=
  Prod.ext (fetch_ok H i).1 rfl

theorem follow_eq (H : Heap) (i j : Nat) :
    follow H i j = (chase H i j,chaseReads H i j + hops H i j) := by
  induction j generalizing i with
  | zero => simp only [follow,fetch_eq,chase,chaseReads,hops]
  | succ j ih =>
    simp only [follow,fetch_eq,chase,chaseReads,hops]
    split <;> simp [ih] <;> omega

def plan (H : Heap) (i j c : Nat) : (Nat × Job) × Nat :=
  let d := fetch H i
  match d.1.state with
  | none =>
    let p := follow H i d.1.last
    ((c+1,p.1),d.2+p.2)
  | some _ => ((c,.ask i (j-c)),d.2)

theorem plan_eq (H : Heap) (i j c : Nat) :
    plan H i j c = (order H i j c,probes H i +
      (if (read H i).state.isSome then 0 else chaseReads H i (read H i).last) +
      (if (read H i).state.isSome then 0 else hops H i (read H i).last)) := by
  simp only [plan,fetch_eq,order]
  cases (read H i).state <;> simp [follow_eq,Nat.add_assoc]

abbrev Out := Option (Heap × Nat)

def push (t j c i : Nat) (a : Out × Nat) : Out × Nat :=
  match a.1 with
  | none => (none,a.2)
  | some (G,p) =>
    let r := write ⟨t,j,c,i,some p⟩ G
    (some r,a.2+2*r.2)

def append : Nat → Heap → Nat → Nat → Nat → Out × Nat
  | 0,_,_,_,u => (none,u)
  | f+1,H,i,j,u =>
    let d := fetch H i
    let v := u+d.2+1
    match d.1.state with
    | none => (none,v)
    | some b =>
      let e := fetch H b
      if e.1.top = 0 then
        let r := write ⟨d.1.top,j,d.1.shift,i,none⟩ H
        (some r,v+e.2+2*r.2)
      else
        let z := plan H b j d.1.shift
        let w := v+e.2+z.2
        let a := match z.1.2 with
          | .done p => (some (H,p),w)
          | .ask p l => append f H p l w
        push d.1.top j z.1.1 i a

def total (H : Heap) (u : Nat) (a : Out) :=
  (a,u+writes (match a with | none => H.length | some g => g.1.length))

theorem push_eq (H : Heap) (t j c i u : Nat) (a : Out) :
    push t j c i (total H u a) =
      total H u (a.map fun b => put b.1 t j c i (some b.2)) := by
  cases a with
  | none => rfl
  | some g => simp [total,push,write_ok,put,writes,Nat.add_assoc]

theorem append_eq (H : Heap) (f i j u : Nat) :
    append f H i j (u+writes H.length) =
      total H (u+addReads f H i j+meter f H i j) (add f H i j) := by
  induction f generalizing i j u with
  | zero => simp [append,total,addReads,meter,add]
  | succ f ih =>
    rw [append,addReads,meter,add]
    simp only [fetch_eq]
    cases e : (read H i).state with
    | none => simp [total]; omega
    | some b =>
      simp only
      split
      · simp [total,write_ok,put,writes]; omega
      · simp only [plan_eq]
        cases h : order H b j (read H i).shift with
        | mk c job =>
          cases job with
          | done p =>
            simp only [Job.run]
            rw [← push_eq]
            congr 2
            simp; omega
          | ask p l =>
            simp only [Job.run]
            rw [← push_eq]
            have a := ih p l (u+probes H i+1+probes H b+
              (probes H b +
                (if (read H b).state.isSome then 0 else chaseReads H b (read H b).last) +
                (if (read H b).state.isSome then 0 else hops H b (read H b).last)))
            congr 1
            refine Eq.trans ?_ (Eq.trans a ?_)
            · congr 1; omega
            · congr 1; omega


def start : Nat → Heap × Nat
  | 0 => ([],0)
  | n+1 =>
    let a := start n
    let g := write ⟨n+1,0,0,n,some n⟩ a.1
    (g.1,a.2+1+2*g.2)

theorem start_eq (n : Nat) : start n = (init n,n+writes (init n).length) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [start,ih,write_ok,init,writes]; omega

structure Frame where
  data : Cursor × Nat
  ticks : Nat
  stop : Bool

def pack (a : Cursor × Nat) (u : Nat) : Frame :=
  let d := fetch a.1.rows a.1.ptr
  ⟨a,u+d.2,d.1.state.isNone⟩

def record (a : Cursor × Nat) (u : Nat) : Frame :=
  ⟨a,u+probes a.1.rows a.1.ptr+writes a.1.rows.length,done a.1⟩

theorem pack_eq (a : Cursor × Nat) (u : Nat) :
    pack a (u+writes a.1.rows.length) = record a u := by
  simp only [pack,record,fetch_eq,done]
  congr 1; omega

def first (w x y : Nat) : Frame :=
  let b := setup w x y
  let a := start (b.quot+1)
  pack (⟨a.1,b.quot+1,b.rem,b.quot+1⟩,b.cells) a.2

def tick (s : Bool) (w y j : Nat) (z : Frame) : Frame :=
  let a := z.data.1
  let (l,r,c) := emit s w y a.rem
  let stay : Cursor := ⟨a.rows,a.ptr,r,2*a.num⟩
  let v := z.ticks+1
  if l then
    let d := fetch a.rows a.ptr
    let b := append d.1.top a.rows a.ptr j (v+d.2)
    match b.1 with
    | none => pack (stay,z.data.2+c) b.2
    | some (G,p) =>
      let h := dec (w+j+1) (2*a.num)
      pack (⟨G,p,r,h.1⟩,z.data.2+(c+h.2)) b.2
  else pack (stay,z.data.2+c) v

theorem tick_eq (s : Bool) (w y j : Nat) (a : Cursor) (u v : Nat)
    (hy : y < 2^w) (hr : a.rem ≤ y) :
    tick s w y j (record (a,v) u) =
      let b := update s w y a j
      record (b.1,v+b.2) (u+stepReads s y a j+charge s y a j) := by
  simp only [tick,update,record,stepReads,charge,emit_ok s hy hr,fetch_eq]
  split
  · rw [show u+probes a.rows a.ptr+writes a.rows.length+1+probes a.rows a.ptr =
        u+probes a.rows a.ptr+1+probes a.rows a.ptr+writes a.rows.length by omega,append_eq]
    cases h : add (read a.rows a.ptr).top a.rows a.ptr j with
    | none => simp only [total,pack,fetch_eq,done]; congr 1; omega
    | some pair =>
      obtain ⟨G,p⟩ := pair
      simp only [total,pack,fetch_eq,done]; congr 1; omega
  · simp only [pack,fetch_eq,done]; congr 1; omega

def scanTo (s : Bool) (w x y : Nat) : Nat → Frame
  | 0 => first w x y
  | j+1 => tick s w y (j+1) (scanTo s w x y j)

variable {w j : Nat} {t : Rat} {s : Bool}

theorem scan_eq (h : Input t w) (p : 0 ≤ t) (lo : ¬ meets s t (t.floor.toNat:Rat))
    (hi : meets s t ((t.floor.toNat:Rat)+1)) (j : Nat) :
    let n := t.floor.toNat
    let d := seed t n
    scanTo s w t.num.toNat t.den j =
      record (drive s w t.num.toNat t.den j) (reads s t.den n d j + cost s t.den n d j) := by
  induction j with
  | zero =>
    simp only [scanTo,first,start_eq,drive,reads,cost,Nat.zero_add,h.start p]
    exact pack_eq _ _
  | succ j ih =>
    have a := (drive_ok p h.x h.y lo hi j).1
    have b := (run_ok lo hi (Nat.le_max_right j (t.floor.toNat+1)) (Nat.le_max_left ..)).1
    have r : (drive s w t.num.toNat t.den j).1.rem ≤ t.den := by
      rw [a,currentRow,b.rem]
      exact (Scan.divide_ok lo hi j).size
    dsimp only at ih ⊢
    rw [scanTo,ih]
    generalize e : drive s w t.num.toNat t.den j = pair at *
    obtain ⟨z,v⟩ := pair
    dsimp only at a r
    rw [tick_eq _ _ _ _ _ _ _ h.y r,drive,e,reads,cost]
    simp only [a,currentRow]
    congr 1
    omega

theorem scan_spec (h : Input t w) (p : 0 ≤ t) (lo : ¬ meets s t (t.floor.toNat:Rat))
    (hi : meets s t ((t.floor.toNat:Rat)+1)) (j : Nat) :
    scanTo s w t.num.toNat t.den j =
      ⟨drive s w t.num.toNat t.den j,passes t (some (s,j)),done (currentRow s t j)⟩ := by
  rw [scan_eq h p lo hi]
  simp only [record,(drive_ok p h.x h.y lo hi j).1,passes,visits,currentRow]
  congr 1; omega

end ENX.Scan.Flat.Counted
