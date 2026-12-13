import Results.Division

/-! A flat implementation. Address zero is the zero record, positive
addresses point into an append-only list of five-field rows. -/
namespace ENX.Scan.Flat

structure Row where
  top : Nat
  last : Nat
  shift : Nat
  parent : Nat
  state : Option Nat

abbrev Heap := List Row
def read (H : Heap) : Nat → Row
  | 0 => ⟨0,0,0,0,none⟩
  | i+1 => H[i]?.getD ⟨0,0,0,0,none⟩

def Fits (k i : Nat) (d : Row) :=
  d.top ≤ k ∧ d.last ≤ k ∧ d.shift ≤ d.last ∧ d.parent ≤ i ∧
    ∀ b, d.state = some b → b ≤ i

inductive Safe (k : Nat) : Heap → Prop where
  | nil : Safe k []
  | add : Safe k H → Fits k H.length d → Safe k (H ++ [d])

inductive Ref (H : Heap) : Nat → R → Prop where
  | zero : Ref H 0 .zero
  | node {s : Option R} : i ≤ H.length → (read H i).top = n+1 → (read H i).last = j →
      (read H i).shift = c → Ref H (read H i).parent p →
      (read H i).state.isSome = s.isSome →
      (∀ a, s = some a → ∀ b, (read H i).state = some b → Ref H b a) →
      Ref H i (.node n j c p s)

variable {H G : Heap} {i j k v : Nat} {r a : R}

theorem read_old (l : i ≤ H.length) (G : Heap) : read (H ++ G) i = read H i := by
  cases i with
  | zero => rfl
  | succ i => rw [read,read,List.getElem?_append_left (by omega)]

theorem read_new (H : Heap) (d : Row) : read (H ++ [d]) (H.length+1) = d := by
  simp [read]

theorem Ref.le (e : Ref H i r) : i ≤ H.length := by
  cases e with
  | zero => exact Nat.zero_le _
  | node l _ _ _ _ _ _ => exact l

theorem Ref.fields (e : Ref H i r) :
    (read H i).top = r.top ∧ (read H i).last = r.last ∧
    (read H i).shift = r.shift ∧ (read H i).state.isSome = r.state.isSome := by
  cases e with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | node _ t l c _ m _ => exact ⟨t,l,c,m⟩

theorem Ref.par (e : Ref H i r) : Ref H (read H i).parent r.parent := by
  cases e with
  | zero => exact .zero
  | node _ _ _ _ p _ _ => exact p

theorem Ref.live (e : Ref H i r) (l : r.state = some a) :
    ∃ b, (read H i).state = some b ∧ Ref H b a := by
  cases e with
  | zero => cases l
  | node _ _ _ _ _ m f =>
    rw [R.state] at l; rw [l] at m
    cases q : (read H i).state with
    | none => rw [q] at m; cases m
    | some b => exact ⟨b,rfl,f _ l b q⟩

theorem Ref.dead (e : Ref H i r) (l : r.state = none) : (read H i).state = none := by
  have x := e.fields.2.2.2
  rw [l] at x
  cases q : (read H i).state <;> simp_all only [Option.isSome_none,Option.isSome_some,Bool.true_eq_false]

theorem Ref.extend (e : Ref H i r) (G : Heap) : Ref (H ++ G) i r := by
  induction e with
  | zero => exact .zero
  | node l t j c p m f ip ih =>
    have eq := read_old l G
    refine .node (by simp; omega) (eq.symm ▸ t) (eq.symm ▸ j) (eq.symm ▸ c)
      (by rw [eq]; exact ip) (by rw [eq]; exact m) ?_
    intro a h b be
    exact ih a h b (by rwa [← eq])

inductive Job where
  | done (p : Nat)
  | ask (p d : Nat)

def chase (H : Heap) (i : Nat) : Nat → Job
  | 0 => .done (read H i).parent
  | j+1 => if (read H i).last = j+1 then chase H (read H i).parent j else .ask i (j+1)

def order (H : Heap) (i j c : Nat) : Nat × Job :=
  match (read H i).state with
  | none => (c+1, chase H i (read H i).last)
  | some _ => (c,.ask i (j-c))

inductive Same (H : Heap) : Job → Plan → Prop where
  | done : Ref H i' p → Same H (.done i') (.done p)
  | ask : Ref H i' p → Same H (.ask i' d) (.ask p d)

theorem chase_ok (e : Ref H i r) (j : Nat) : Same H (chase H i j) (carry r j) := by
  induction j generalizing i r with
  | zero => exact .done e.par
  | succ j ih =>
    rw [chase,carry,e.fields.2.1]
    split
    · exact ih e.par
    · exact .ask e

theorem order_ok (e : Ref H i a) (j c : Nat) :
    (order H i j c).1 = (request a j c).1 ∧ Same H (order H i j c).2 (request a j c).2 := by
  cases h : a.state with
  | none => simp only [order,request,h,e.dead h,e.fields.2.1]; exact ⟨True.intro,chase_ok e _⟩
  | some b =>
    obtain ⟨u,l,_⟩ := e.live h
    simp only [order,request,h,l]
    exact ⟨True.intro,.ask e⟩


def put (H : Heap) (t j c i : Nat) (s : Option Nat) : Heap × Nat :=
  (H ++ [⟨t,j,c,i,s⟩],H.length+1)

def Job.run (f : Nat → Nat → Option (Heap × Nat)) (H : Heap) : Job → Option (Heap × Nat)
  | .done p => some (H,p)
  | .ask p d => f p d

def add : Nat → Heap → Nat → Nat → Option (Heap × Nat)
  | 0,_,_,_ => none
  | fuel+1,H,i,j =>
    let d := read H i
    match d.state with
    | none => none
    | some a =>
      if (read H a).top = 0 then some (put H d.top j d.shift i none)
      else
        let (c,p) := order H a j d.shift
        (p.run (add fuel H) H).map (fun b => put b.1 d.top j c i (some b.2))

def Made (k fuel : Nat) (H : Heap) (r : R) (out : Option (Heap × Nat)) :=
  ∃ G b, out = some (H ++ G,b) ∧ Safe k (H ++ G) ∧ G.length ≤ fuel ∧ Ref (H ++ G) b r

inductive Link (A : Heap) : Option Nat → Option R → Prop where
  | none : Link A none none
  | some : Ref A b' z → Link A (some b') (some z)

theorem put_ok {u : Option Nat} {s : Option R} {c fuel : Nat}
    (e : Ref H i r) (p : 0 < r.top) (b : r.top ≤ k)
    (l : c ≤ j) (m : j ≤ k) (sh : Safe k (H ++ G)) (size : G.length ≤ fuel)
    (st : Link (H ++ G) u s) :
    Made k (fuel+1) H (r.push j c s) (some (put (H ++ G) r.top j c i u)) := by
  let d : Row := ⟨r.top,j,c,i,u⟩
  refine ⟨G ++ [d],(H ++ G).length+1,?_,?_,by simp; omega,?_⟩
  · simp only [put,List.append_assoc,d]
  · rw [← List.append_assoc]
    refine .add sh ⟨b,m,l,(e.extend G).le,?_⟩
    intro w ew
    change u = _ at ew
    cases st with
    | none => cases ew
    | some f => cases ew; exact f.le
  · rw [← List.append_assoc]
    refine .node (by simp; omega) ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [read_new]
    · change r.top = r.top-1+1; omega
    · exact (e.extend G).extend [d]
    · cases st <;> rfl
    · intro a ea w ew
      change u = _ at ew
      cases st with
      | none => cases ew
      | some f => cases ea; cases ew; exact f.extend [d]

theorem add_ok (fuel : Nat) (fk : fuel ≤ k) (sh : Safe k H)
    (e : Ref H i r) (g : Good r) (p : 0 < r.top) (f : r.top ≤ fuel)
    (l : r.last < j) (m : j ≤ k) (eq : append fuel r j = some a) :
    Made k fuel H a (add fuel H i j) := by
  induction fuel generalizing r i j a with
  | zero => omega
  | succ fuel ih =>
    rw [append] at eq
    rw [add]
    dsimp only
    cases h : r.state with
    | none => simp [h] at eq
    | some t =>
      obtain ⟨b,hb,et⟩ := e.live h
      obtain ⟨tt,cl,atg⟩ := (g.info p).live _ h
      rw [h] at eq
      simp only [hb,e.fields.1,e.fields.2.2.1,et.fields.1]
      by_cases tz : t.top = 0
      · simp only [tz,ite_true,Option.some.injEq] at eq ⊢
        subst a
        simpa only [List.append_nil] using put_ok (fuel:=fuel) (k:=k) (G:=[]) (c:=r.shift) (j:=j) e p (by omega) (by omega) m (by simpa) (by simp) .none
      · have gt := g.state h
        obtain ⟨y,_,spec,qj,_⟩ := request_ok gt (by omega) cl l atg
        obtain ⟨qc,rel⟩ := order_ok et j r.shift
        simp only [ite_eq_right tz,qc] at eq ⊢
        cases ep : request t j r.shift with
        | mk c plan =>
          cases ej : order H b j r.shift with
          | mk d job =>
            simp only [ep,ej] at eq rel spec qj qc ⊢
            subst d
            obtain ⟨z,ez,rfl⟩ := Option.map_eq_some_iff.mp eq
            have ex : Made k fuel H z (job.run (add fuel H) H) := by
              cases rel with
              | @done addr pt w =>
                simp only [Plan.exec,Option.some.injEq] at ez
                subst z
                exact ⟨[],addr,by simp [Job.run],by simpa,by simp,by simpa⟩
              | ask w =>
                obtain ⟨gp,hp,ht,pd,dj,_⟩ := spec
                exact ih (by omega) w gp hp (by omega) pd (by omega) ez
            obtain ⟨G,v,ev,sg,lg,ref⟩ := ex
            rw [ev,Option.map_some]
            exact put_ok e p (by omega) qj m sg lg (.some ref)


def init : Nat → Heap
  | 0 => []
  | n+1 => init n ++ [⟨n+1,0,0,n,some n⟩]

theorem init_ok (n : Nat) (l : n ≤ k) :
    (init n).length = n ∧ Safe k (init n) ∧ Ref (init n) n (R.whole n) := by
  induction n with
  | zero => exact ⟨rfl,.nil,.zero⟩
  | succ n ih =>
    obtain ⟨len,sh,ref⟩ := ih (by omega)
    let d : Row := ⟨n+1,0,0,n,some n⟩
    have rd : read (init n ++ [d]) (n+1) = d := by
      simpa only [len] using read_new (init n) d
    rw [init,R.whole]
    refine ⟨by simp [len],.add sh ?_,?_⟩
    · simp [Fits,len,l]
    · change Ref (init n ++ [d]) _ _
      refine .node (by simp [len]) ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [rd]
      · exact ref.extend [d]
      · rfl
      · intro a e b f
        change some n = some b at f
        cases e; cases f
        exact ref.extend [d]

structure Cursor where
  rows : Heap
  ptr : Nat
  rem : Nat
  num : Nat

def advance (s : Bool) (q : Nat) (a : Cursor) (j : Nat) : Cursor :=
  let d := residue s q a.rem
  let stay : Cursor := ⟨a.rows,a.ptr,d,2*a.num⟩
  if takeBit s q a.rem then
    match add (read a.rows a.ptr).top a.rows a.ptr j with
    | none => stay
    | some (G,p) => ⟨G,p,d,2*a.num-1⟩
  else stay

def run (s : Bool) (q n d : Nat) : Nat → Cursor
  | 0 => ⟨init (n+1),n+1,d,n+1⟩
  | j+1 => advance s q (run s q n d j) (j+1)

structure Tracks (k : Nat) (a : Cursor) (b : Pack) : Prop where
  safe : Safe k a.rows
  ref : Ref a.rows a.ptr b.recd
  rem : a.rem = b.rem
  num : a.num = b.num

variable {A : Cursor} {B : Pack} {s : Bool} {q n : Nat} {t : Rat}

theorem Tracks.next (h : Tracks k A B) (j : Nat) (m : j ≤ k) (g : Good B.recd)
    (p : 0 < B.recd.top) (l : B.recd.last < j) (top : B.recd.top ≤ k) :
    let U := advance s q A j
    Tracks k U (tick s q B j) ∧ U.rows.length ≤ A.rows.length+B.recd.top := by
  simp only [advance,tick,h.rem,h.num,h.ref.fields.1]
  split
  next =>
    by_cases ex : B.recd.state = none
    · have aa : append B.recd.top B.recd j = none := by cases B.recd.top <;> simp [append,ex]
      have ab : add B.recd.top A.rows A.ptr j = none := by
        cases B.recd.top <;> simp [add,h.ref.dead ex]
      simp only [aa,ab]
      exact ⟨⟨h.safe,h.ref,rfl,rfl⟩,Nat.le_add_right _ _⟩
    · obtain ⟨a,e,_⟩ := append_ok _ _ _ g p (Nat.le_refl _) l ex
      obtain ⟨G,b,eq,sg,len,rg⟩ := add_ok _ top h.safe h.ref g p (Nat.le_refl _) l m e
      simp only [e,eq]
      exact ⟨⟨sg,rg,rfl,rfl⟩,by simp; omega⟩
  next => exact ⟨⟨h.safe,h.ref,rfl,rfl⟩,Nat.le_add_right _ _⟩

theorem run_ok (lo : ¬ meets s t (n:Rat)) (hi : meets s t ((n:Rat)+1))
    (nk : n < k) (le : j ≤ k) :
    let A := run s t.den n (seed t n) j
    Tracks k A (divide s t.den n (seed t n) j) ∧ A.rows.length ≤ (j+1)*(n+1) := by
  induction j with
  | zero =>
    obtain ⟨e,g,f⟩ := init_ok (n+1) nk
    exact ⟨⟨g,f,rfl,rfl⟩,by simp [run,e]⟩
  | succ j ih =>
    obtain ⟨h,z⟩ := ih (by omega)
    obtain ⟨w,u⟩ := scan_ok lo hi j
    have e := (divide_ok lo hi j).eq
    obtain ⟨tr,len⟩ := h.next (s:=s) (q:=t.den) (j+1) le
      (by rw [e]; exact w.good) (by rw [e]; exact w.pos)
      (by rw [e]; exact Nat.lt_succ_of_le w.last) (by rw [e]; omega)
    refine ⟨tr,?_⟩
    rw [e] at len
    simp only [run,Nat.succ_mul (j+1)]
    omega
end ENX.Scan.Flat
