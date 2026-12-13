import Results.Statement

/-! Persistent records for Section 15. Only natural numbers and links occur
in the executable code. The rational interpretation is for proofs. -/
namespace ENX.Scan
open Pilot Pilot.Digit

inductive R where
  | zero
  | node (unitIndex last shift : Nat) (parent : R) (state : Option R)

namespace R
def top : R → Nat
  | zero => 0
  | node n _ _ _ _ => n+1
def last : R → Nat
  | zero => 0
  | node _ k _ _ _ => k
def shift : R → Nat
  | zero => 0
  | node _ _ c _ _ => c
def parent : R → R
  | zero => zero
  | node _ _ _ p _ => p
def state : R → Option R
  | zero => none
  | node _ _ _ _ s => s

def x : R → Rat
  | zero => 0
  | node n k _ p _ => if k = 0 then (n:Rat)+1 else p.x - bit k

def whole : Nat → R
  | 0 => zero
  | n+1 => let p := whole n; node n 0 0 p (some p)

def push (r : R) (j c : Nat) (s : Option R) := node (r.top-1) j c r s
end R

def remaining (s : Option R) (c : Nat) (v : List Nat) : Prop :=
  match s with
  | none => v = []
  | some a => Run Model a.x c v

structure Info (r : R) : Prop where
  mem : Model r.x
  pos : 0 < r.x
  height : 0 < r.top
  mesh : ∀ i, OnMesh r.x i ↔ r.last ≤ i
  link : if r.last = 0 then r.parent.x = r.x-1 ∧ r.parent.top < r.top else
    r.parent.top = r.top ∧ r.parent.last < r.last ∧ r.x = r.parent.x-bit r.last
  live : ∀ a, r.state = some a → a.top < r.top ∧ r.shift ≤ r.last ∧
    OnMesh a.x (r.last-r.shift)
  test : ∀ v, Valid (r.last+1) v →
    (Model (r.x - Pilot.Digit.value v) ↔ remaining r.state r.shift v)

inductive Good : R → Prop
  | zero : Good .zero
  | node {r : R} (info : Info r) (par : Good r.parent)
      (st : ∀ a, r.state = some a → Good a) : Good r

variable {r a : R} {j k : Nat}

theorem Good.info (g : Good r) (h : 0 < r.top) : Info r := by
  cases g with
  | zero => exact False.elim (Nat.lt_irrefl _ h)
  | node i _ _ => exact i

theorem Good.par (g : Good r) : Good r.parent := by
  cases g with
  | zero => exact .zero
  | node _ p _ => exact p

theorem Good.state (g : Good r) (h : r.state = some a) : Good a := by
  cases g with
  | zero => cases h
  | node _ _ s => exact s a h

theorem Good.mem (g : Good r) : Model r.x := by
  cases g with
  | zero => exact zero_model
  | node i _ _ => exact i.mem

theorem whole_ok (n : Nat) : Good (R.whole n) ∧ (R.whole n).x = (n:Rat) ∧
    (R.whole n).top = n ∧ (R.whole n).last = 0 := by
  induction n with
  | zero => exact ⟨.zero,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨g,x,t,_⟩ := ih
    have m : Model ((n:Rat)+1) := by simpa using integer_model (n+1)
    refine ⟨.node ?_ g ?_,?_,rfl,rfl⟩
    · constructor <;> simp only [R.whole,R.x,ite_true,R.last,R.top,R.shift,R.state,R.parent,
        x,Nat.sub_zero]
      · exact m
      · have := nonneg g.mem
        grind
      · omega
      · intro i
        exact ⟨fun _ => Nat.zero_le _,fun _ => (nat_mesh n i).add (OnMesh.one i)⟩
      · exact ⟨by grind,show (R.whole n).top < n+1 by omega⟩
      · intro b h; cases h
        exact ⟨show (R.whole n).top < n+1 by omega,Nat.le_refl _,by rw [x]; exact nat_mesh n 0⟩
      · intro w v; rw [remaining,x]; exact integer_test n v
    · intro a h
      exact (Option.some.inj h : R.whole n = a) ▸ g
    · simp [R.whole,R.x]

theorem Info.status (i : Info r) : r.state = none ↔ ¬ Limit Model r.x := by
  constructor
  · intro e lim
    have m := limit_sub_bit lim ((i.mesh (r.last+1)).mpr (by omega))
    have t := i.test [r.last+1] ⟨Nat.le_refl _,True.intro⟩
    simp only [e,remaining,Pilot.Digit.value,Rat.add_zero] at t
    cases t.mp m
  · intro h
    cases e : r.state with
    | none => rfl
    | some a =>
      exfalso
      apply h
      intro y hy
      obtain ⟨d,le,lt⟩ := fine_bit (ε := r.x-y) (by grind) (r.last+1)
      have t := i.test [d] ⟨le,True.intro⟩
      rw [e,Pilot.Digit.value,Pilot.Digit.value,Rat.add_zero] at t
      have := bit_pos d
      exact ⟨_,t.mpr (Or.inl rfl),by grind only,by grind only⟩

theorem Info.pred (i : Info r) (e : r.state = none) :
    Pred Model r.x (r.x - bit r.last) := by
  obtain ⟨_,m,p,_⟩ := isolated_mesh ⟨i.mem,i.status.mp e⟩ i.pos
  have eq := Nat.le_antisymm ((i.mesh _).mp ((m _).mpr (Nat.le_refl _)))
    ((m _).mp ((i.mesh _).mpr (Nat.le_refl _)))
  rw [eq]
  exact p

/-- Either follow an existing pointer or request one append. -/
inductive Plan where
  | done (p : R)
  | ask (p : R) (d : Nat)

def carry (r : R) : Nat → Plan
  | 0 => .done r.parent
  | d+1 => if r.last = d+1 then carry r.parent d else .ask r (d+1)

def Plan.OK (x : Rat) (h k : Nat) : Plan → Prop
  | .done p => Good p ∧ p.top ≤ h ∧ p.x = x
  | .ask p d => Good p ∧ 0 < p.top ∧ p.top ≤ h ∧ p.last < d ∧ d ≤ k ∧ p.x-bit d = x

theorem carry_ok (g : Good r) (h : 0 < r.top) (le : r.last ≤ j) :
    Plan.OK (r.x-bit j) r.top j (carry r j) := by
  induction j generalizing r with
  | zero =>
    have l := (g.info h).link
    rw [ite_eq_left (show r.last = 0 by omega)] at l
    exact ⟨g.par,Nat.le_of_lt l.2,l.1⟩
  | succ j ih =>
    rw [carry]
    split
    next eq =>
      have l := (g.info h).link
      rw [ite_eq_right (show r.last ≠ 0 by omega),eq] at l
      obtain ⟨t,k,e⟩ := l
      have p := ih g.par (by omega) (by omega)
      rw [t] at p
      rw [e,show r.parent.x-bit (j+1)-bit (j+1) = r.parent.x-bit j by
        have := bit_twice j; grind only]
      cases u : carry r.parent j <;> rw [u] at p <;> simp only [Plan.OK] at p ⊢
      · exact p
      · exact ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,Nat.le_succ_of_le p.2.2.2.2.1,p.2.2.2.2.2⟩
    next ne => exact ⟨g,h,Nat.le_refl _,by omega,Nat.le_refl _,rfl⟩

theorem push_mesh (i : Info r) (lt : r.last < j) (d : Nat) :
    OnMesh (r.x - bit j) d ↔ j ≤ d := by
  have m := (i.mesh _).mpr (Nat.le_of_lt lt)
  refine ⟨fun z => ?_, fun h => (m.sub (OnMesh.bit_self j)).finer h⟩
  by_cases e : j ≤ d
  · exact e
  have b := Nat.max_lt.mpr (show r.last < j ∧ d < j by omega)
  have u := ((i.mesh _).mpr (Nat.le_max_left r.last d)).sub (z.finer (Nat.le_max_right r.last d))
  rw [show r.x-(r.x-bit j) = bit j by grind only] at u
  exact False.elim (Rat.not_lt.mpr (u.minimal (bit_pos _)) (bit_lt b))

def Built (x : Rat) (h : Nat) (b : R) := Good b ∧ b.top ≤ h ∧ b.x = x

theorem push_ok {s : Option R} {c : Nat} (g : Good r) (h : 0 < r.top)
    (lt : r.last < j) (e : r.state = some a)
    (l : ∀ b, s = some b → Good b ∧ b.top < r.top ∧ c ≤ j ∧ OnMesh b.x (j-c))
    (t : ∀ v, Run Model a.x r.shift (j::v) ↔ remaining s c v) :
    Built (r.x-bit j) r.top (r.push j c s) ∧ (r.push j c s).last = j := by
  have i := g.info h
  have eq : (r.push j c s).x = r.x-bit j := by simp [R.push,R.x,show j ≠ 0 by omega]
  have top : (r.push j c s).top = r.top := by change r.top-1+1 = r.top; omega
  have test (v) (hv : Valid (j+1) v) :
      Model (r.x-bit j-Pilot.Digit.value v) ↔ remaining s c v := by
    have f := i.test (j::v) ⟨lt,hv⟩
    rw [e,remaining,Pilot.Digit.value,show r.x-(bit j+Pilot.Digit.value v) =
      r.x-bit j-Pilot.Digit.value v by grind only] at f
    exact f.trans (t v)
  refine ⟨⟨.node ?_ g (fun b b' => (l b b').1),Nat.le_of_eq top,eq⟩,rfl⟩
  constructor
  · rw [eq]
    have m := i.test [j] ⟨lt,True.intro⟩
    rw [e,remaining,Pilot.Digit.value,Pilot.Digit.value,Rat.add_zero] at m
    exact m.mpr (Or.inl rfl)
  · rw [eq]
    have := ((i.mesh _).mpr (Nat.le_refl _)).minimal i.pos
    have := bit_lt lt
    grind only
  · rwa [top]
  · rw [eq]; exact push_mesh i lt
  · rw [ite_eq_right (show (r.push j c s).last ≠ 0 from show j ≠ 0 by omega)]
    exact ⟨top.symm,lt,eq⟩
  · rw [top]; exact fun b b' => (l b b').2
  · rw [eq]; exact test


def Plan.exec (f : R → Nat → Option R) : Plan → Option R
  | .done p => some p
  | .ask p d => f p d

def request (a : R) (j c : Nat) : Nat × Plan :=
  match a.state with
  | none => (c+1, carry a a.last)
  | some _ => (c, .ask a (j-c))

/-- Fuel counts permitted calls, including the current one. -/
def append : Nat → R → Nat → Option R
  | 0, _, _ => none
  | fuel+1, r, j =>
    match r.state with
    | none => none
    | some a =>
      if a.top = 0 then some (r.push j r.shift none)
      else
        let (q,p) := request a j r.shift
        (p.exec (append fuel)).map (fun b => r.push j q (some b))

theorem request_ok (ga : Good a) (h : 0 < a.top) {c : Nat} (ck : c ≤ k)
    (lt : k < j) (m : OnMesh a.x (k-c)) :
    ∃ y, Model y ∧ (request a j c).2.OK y a.top j ∧
      (request a j c).1 ≤ j ∧ OnMesh y (j-(request a j c).1) ∧
      ∀ v, Run Model a.x c (j::v) ↔ Run Model y (request a j c).1 v := by
  have i := ga.info h
  have d := (i.mesh _).mp m
  obtain ⟨b,q,mb,_,qj,bm,st,t⟩ := safeStep ga.mem i.pos ck lt m
  rcases st with ⟨lim,be,qe⟩ | ⟨p,qe⟩
  · cases e : a.state with
    | none => exact False.elim (i.status.mp e lim)
    | some z =>
      simp only [request,e]
      subst q
      exact ⟨b,mb,⟨ga,h,Nat.le_refl _,by omega,by omega,be.symm⟩,qj,bm,t⟩
  · have e := i.status.mpr (pred_not_limit p)
    have be := pred_unique p (i.pred e)
    simp only [request,e]
    subst q b
    refine ⟨_,mb,?_,qj,bm,t⟩
    have co := carry_ok ga h (Nat.le_refl _)
    cases u : carry a a.last <;> rw [u] at co <;> simp only [Plan.OK] at co ⊢
    · exact co
    · exact ⟨co.1,co.2.1,co.2.2.1,co.2.2.2.1,by have := co.2.2.2.2.1; omega,co.2.2.2.2.2⟩

def Works (fuel : Nat) := ∀ (r : R) (j : Nat), Good r → 0 < r.top → r.top ≤ fuel →
    r.last < j → r.state ≠ none →
    ∃ b, append fuel r j = some b ∧ Built (r.x-bit j) r.top b ∧ b.last = j

theorem exec_ok {fuel : Nat} {p : Plan} {y : Rat} {h : Nat} (ih : Works fuel)
    (hf : h ≤ fuel) (spec : p.OK y h j) (my : Model y) :
    ∃ b, p.exec (append fuel) = some b ∧ Built y h b := by
  cases p with
  | done b => exact ⟨b,rfl,spec⟩
  | ask b d =>
    obtain ⟨g,hb,bh,lt,_,eq⟩ := spec
    have live : b.state ≠ none := by
      intro u
      have f := (g.info hb).test [d] ⟨lt,True.intro⟩
      rw [u,remaining,Pilot.Digit.value,Pilot.Digit.value,Rat.add_zero,eq] at f
      cases f.mp my
    obtain ⟨z,e,gz,_⟩ := ih b d g hb (by omega) lt live
    exact ⟨z,e,gz.1,Nat.le_trans gz.2.1 bh,gz.2.2.trans eq⟩

theorem append_ok (fuel : Nat) : Works fuel := by
  induction fuel with
  | zero => intro r j g h le; omega
  | succ fuel ih =>
    intro r j g h le lt live
    obtain ⟨a,e⟩ := Option.ne_none_iff_exists'.mp live
    obtain ⟨ht,ck,m⟩ := (g.info h).live a e
    have ga := g.state e
    rw [append,e]
    simp only
    split
    next z =>
      refine ⟨_,rfl,push_ok g h lt e (fun b u => by cases u) ?_⟩
      have x : a.x = 0 := by cases a <;> simp_all only [R.top,R.x,Nat.succ_ne_zero]
      intro v
      rw [x,Run,remaining]
      simp [Rat.lt_irrefl]
    next nz =>
      obtain ⟨y,my,spec,qj,align,t⟩ := request_ok ga (by omega) ck lt m
      obtain ⟨b,eb,gb,bt,bx⟩ := exec_ok ih (by omega) spec my
      rw [eb,Option.map_some]
      refine ⟨_,rfl,push_ok g h lt e ?_ ?_⟩
      · intro u eq
        cases eq
        exact ⟨gb,by omega,qj,bx.symm ▸ align⟩
      · intro v
        rw [remaining,bx]
        exact t v

end ENX.Scan
