import Results.Operands
import Results.Cursor
namespace ENX.Sharing.Emit
open Pilot Pilot.Digit Pilot.Exchange ENX.Scan

inductive Ready (H : Gates) (k : Nat) : R → Prop where
  | zero : Ready H k .zero
  | mk : Holds H r.x → Ready H k r.parent →
      (∀ a, r.state = some a → Ready H k a) →
      (∀ a, r.state = some a → Back H (spine r) r.x a.x r.shift r.last) →
      Ready H k r

variable {H : Gates} {k j f n : Nat} {r a b : R}

theorem Ready.keep (h : Ready H k r) (G : Gates) : Ready (G++H) k r := by
  induction h with
  | zero => exact .zero
  | mk u _ _ w ip is' =>
    exact .mk (u.keep G) ip is' (fun a e => (w a e).extend G)

theorem Ready.holds (h : Ready H k r) : Holds H r.x := by
  cases h with
  | zero => exact ⟨_,.zero⟩
  | mk u _ _ _ => exact u

theorem Ready.par (h : Ready H k r) : Ready H k r.parent := by
  cases h with
  | zero => exact .zero
  | mk _ p _ _ => exact p

theorem Ready.live (h : Ready H k r) (e : r.state = some a) :
    Ready H k a ∧ Back H (spine r) r.x a.x r.shift r.last := by
  cases h with
  | zero => cases e
  | mk _ _ l m => exact ⟨l _ e,m _ e⟩

def whole : Nat → Gates
  | 0 => []
  | n+1 => wall (n:Rat) ++ whole n

theorem whole_ready (k n : Nat) :
    (whole n).length ≤ 2*n ∧ Ready (whole n) k (R.whole n) := by
  induction n with
  | zero => exact ⟨by simp [whole],.zero⟩
  | succ n ih =>
    obtain ⟨l,h⟩ := ih
    have e := (whole_ok n).2.1
    have p := h.holds
    rw [e] at p
    obtain ⟨u,v⟩ := wall_ok p
    rw [whole]
    refine ⟨by rw [List.length_append]; omega,.mk (r:=R.whole (n+1)) v (h.keep _) ?_ ?_⟩
    all_goals
      intro a t
      change some (R.whole n) = some a at t
      cases t
    · exact h.keep _
    change Back _ [] ((n:Rat)+1) (R.whole n).x 0 0
    rw [e]
    exact Back.initial _ _

def parts (fn : R → Nat → Gates) : Plan → Gates
  | .done _ => []
  | .ask r d => fn r d

def joinRow (H G : Gates) (r a b : R) (j q : Nat) : Gates :=
  let Q := if q = r.shift then [] else prepare (G++H) a.x (j-q)
  finish (spine (r.push j q (some b))) b.x ++ (Q++G)

/-- Replay a successful append. If the lower unit uses a carry, replay
only the replacement bit, retaining all earlier symbolic registers. -/
def stamp (H : Gates) : Nat → R → Nat → Gates
  | 0,_,_ => []
  | f+1,r,j =>
    match r.state with
    | none => []
    | some a =>
      if a.top = 0 then last (spine r) (j-r.shift) else
        let (q,p) := request a j r.shift
        match p.exec (Scan.append f) with
        | none => []
        | some b => joinRow H (parts (stamp H f) p) r a b j q

def HasPlan (H : Gates) (k : Nat) : Plan → Prop
  | .done a => Ready H k a
  | .ask a _ => Ready H k a

theorem carry_ready (u : Ready H k a) (j : Nat) : HasPlan H k (carry a j) := by
  induction j generalizing a with
  | zero => exact u.par
  | succ j ih =>
    rw [carry]
    split
    · exact ih u.par
    · exact u

def More (H G : Gates) (k f : Nat) (r : R) :=
  G.length ≤ f*rowCost k ∧ Ready (G++H) k r

def WorksAt (H : Gates) (k f : Nat) :=
  ∀ {r b : R} {j : Nat}, Ready H k r → Good r → 0 < r.top → r.top ≤ f →
    r.last < j → j ≤ k → Scan.append f r j = some b → More H (stamp H f r j) k f b

theorem doPlan {p : Plan} {z : Rat} {t : Nat} (ih : WorksAt H k f)
    (u : HasPlan H k p) (g : p.OK z t j) (l : t ≤ f) (jk : j ≤ k)
    (e : p.exec (Scan.append f) = some b) : More H (parts (stamp H f) p) k f b ∧ b.x = z := by
  cases p with
  | done a =>
    change some a = some b at e
    cases e
    exact ⟨⟨Nat.zero_le _,u⟩,g.2.2⟩
  | ask a d =>
    obtain ⟨ga,pa,lt,v,w,y⟩ := g
    have h : Scan.append f a d = some b := e
    have ln : a.state ≠ none := by
      intro ne
      cases f <;> simp [Scan.append,ne] at h
    obtain ⟨b',e',⟨_,_,eq⟩,_⟩ := append_ok f a d ga pa (by omega) v ln
    rw [h] at e'
    cases e'
    exact ⟨ih u ga pa (by omega) v (by omega) h,eq.trans y⟩

theorem complete {q : Nat} {G : Gates} (u : Ready H k r) (m : More H G k f b)
    (lj : r.last < j) (jk : j ≤ k)
    (v : let Q := if q = r.shift then [] else prepare (G++H) a.x (j-q)
         Q.length ≤ k ∧ Back (Q++(G++H)) (spine (r.push j q (some b))) (r.x-bit j) b.x q j) :
    More H (joinRow H G r a b j q) k (f+1) (r.push j q (some b)) := by
  let Q := if q = r.shift then [] else prepare (G++H) a.x (j-q)
  let P := finish (spine (r.push j q (some b))) b.x
  obtain ⟨g,w⟩ := m
  have bq : Q.length ≤ k := v.1
  have bk : Back (Q++(G++H)) (spine (r.push j q (some b))) (r.x-bit j) b.x q j := v.2
  have t : Made (Q++(G++H)) P (r.x-bit j) (2+j) := bk.endAt (w.keep Q).holds
  obtain ⟨l,o⟩ := t
  have e : (r.push j q (some b)).x = r.x-bit j := by simp [R.push,R.x,show j ≠ 0 by omega]
  change More H (P++(Q++G)) _ _ _
  refine ⟨?_,?_⟩
  · rw [List.length_append,List.length_append,Nat.succ_mul]
    unfold rowCost unitCost at *
    omega
  rw [← e] at o
  have before := u.keep (P++(Q++G))
  simp only [List.append_assoc] at before ⊢
  refine .mk o before ?_ ?_
  all_goals
    intro y eq
    change some b = some y at eq
    cases eq
  · exact (w.keep Q).keep P
  · rw [e]; exact bk.extend P

theorem works (H : Gates) (k f : Nat) : WorksAt H k f := by
  induction f with
  | zero => intro r b j _ _ _ _ _ _ e; cases e
  | succ f ih =>
    intro r b j u g p l lj jk e
    rw [Scan.append] at e
    cases eq : r.state with
    | none => simp [eq] at e
    | some a =>
      obtain ⟨v,h⟩ := u.live eq
      obtain ⟨lt,cl,m⟩ := (g.info p).live a eq
      have ga := g.state eq
      simp only [eq] at e
      rw [stamp]; simp only [eq]
      split at e
      next z =>
        rw [ite_eq_left z]
        cases e
        have az : a.x = 0 := by cases a <;> simp_all only [R.top,R.x,Nat.succ_ne_zero]
        rw [az] at h
        obtain ⟨w,o⟩ := h.lastStep cl lj
        have out : (r.push j r.shift none).x = r.x-bit j := by
          simp [R.push,R.x,show j ≠ 0 by omega]
        rw [← out] at o
        refine ⟨?_,.mk o (u.keep _) (by intro y t; cases t) (by intro y t; cases t)⟩
        have := Nat.mul_le_mul_right (unitCost k) (show r.last ≤ k by omega)
        rw [Nat.succ_mul]; unfold rowCost unitCost at *; omega
      next z =>
        rw [ite_eq_right z]
        have pa : 0 < a.top := by omega
        have i := ga.info pa
        have d := (i.mesh _).mp m
        cases s : a.state with
        | none =>
          simp only [request,s] at e
          cases t : (carry a a.last).exec (Scan.append f) with
          | none => simp [t] at e
          | some y =>
            rw [t,Option.map_some] at e
            cases e
            obtain ⟨q,w⟩ := doPlan ih (carry_ready v a.last) (carry_ok ga pa (Nat.le_refl _))
              (by omega) (by omega) t
            simp only [request,s,t]
            apply complete u q lj jk
            simp only [Nat.add_one_ne_self,ite_false,R.push,spine,show j ≠ 0 by omega,
              eq]
            rw [w]
            have iso : Isolated Model a.x := ⟨i.mem,i.status.mp s⟩
            have le := (isolated_mesh iso i.pos).2.1
            have al : a.last = exponent a.x := Nat.le_antisymm
              ((i.mesh _).mp ((le _).mpr (Nat.le_refl _)))
              ((le _).mp ((i.mesh _).mpr (Nat.le_refl _)))
            rw [al]
            exact (h.extend _).isolatedStep cl lj jk (v.holds.keep _) iso i.pos m
        | some y =>
          simp only [request,s,Plan.exec] at e
          cases t : Scan.append f a (j-r.shift) with
          | none => simp [t] at e
          | some w =>
            rw [t,Option.map_some] at e
            cases e
            have spec : Plan.OK (a.x-bit (j-r.shift)) a.top j (.ask a (j-r.shift)) :=
              ⟨ga,pa,Nat.le_refl _,by omega,by omega,rfl⟩
            obtain ⟨q,bx⟩ := doPlan ih (p:=.ask a (j-r.shift)) v spec (by omega) jk t
            simp only [request,s,Plan.exec,t]
            apply complete u q lj jk
            simp only [ite_true,R.push,spine,show j ≠ 0 by omega,ite_false,List.nil_append]
            rw [bx]
            exact ⟨Nat.zero_le _,(h.extend _).limitStep cl lj⟩

end ENX.Sharing.Emit
