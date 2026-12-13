import Results.Transport
import Results.Cursor
namespace ENX.Sharing
open Pilot Pilot.Digit Pilot.Exchange ENX.Scan

inductive Ready (H : Gates) (k : Nat) : R → Prop where
  | zero : Ready H k .zero
  | mk : Holds H r.x → Ready H k r.parent →
      (∀ a, r.state = some a → Ready H k a) →
      (∀ a, r.state = some a → Back H k r.x a.x r.shift r.last) →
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
    Ready H k a ∧ Back H k r.x a.x r.shift r.last := by
  cases h with
  | zero => cases e
  | mk _ _ l m => exact ⟨l _ e,m _ e⟩

theorem whole_ready (k n : Nat) :
    ∃ H : Gates, H.length ≤ 2*n ∧ Ready H k (R.whole n) := by
  induction n with
  | zero => exact ⟨[],by simp,.zero⟩
  | succ n ih =>
    obtain ⟨H,l,h⟩ := ih
    obtain ⟨G,u,v⟩ := h.holds.wall
    have e := (whole_ok n).2.1
    rw [e] at v
    refine ⟨G++H,by rw [List.length_append]; omega,.mk (r:=R.whole (n+1)) v (h.keep G) ?_ ?_⟩
    all_goals
      intro a t
      change some (R.whole n) = some a at t
      cases t
    · exact h.keep G
    change Back _ k ((n:Rat)+1) (R.whole n).x 0 0
    rw [e]
    exact Back.initial _ _ _

def rowCost (k : Nat) := 2+k+k*unitCost k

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

def More (H : Gates) (k f : Nat) (r : R) :=
  ∃ G : Gates, G.length ≤ f*rowCost k ∧ Ready (G++H) k r

def WorksAt (H : Gates) (k f : Nat) :=
  ∀ {r b : R} {j : Nat}, Ready H k r → Good r → 0 < r.top → r.top ≤ f →
    r.last < j → j ≤ k → Scan.append f r j = some b → More H k f b

theorem doPlan {p : Plan} {z : Rat} {t : Nat} (ih : WorksAt H k f)
    (u : HasPlan H k p) (g : p.OK z t j) (l : t ≤ f) (jk : j ≤ k)
    (e : p.exec (Scan.append f) = some b) : More H k f b ∧ b.x = z := by
  cases p with
  | done a =>
    change some a = some b at e
    cases e
    exact ⟨⟨[],Nat.zero_le _,u⟩,g.2.2⟩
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

theorem complete {q : Nat} (u : Ready H k r) (m : More H k f b)
    (lj : r.last < j) (jk : j ≤ k) (v : ∀ G : Gates,
      ∃ Q : Gates, Q.length ≤ k ∧ Back (Q++(G++H)) k (r.x-bit j) b.x q j) :
    More H k (f+1) (r.push j q (some b)) := by
  obtain ⟨G,g,w⟩ := m
  obtain ⟨Q,bq,bk⟩ := v G
  obtain ⟨P,l,a⟩ := bk.finish (w.keep Q).holds
  have e : (r.push j q (some b)).x = r.x-bit j := by simp [R.push,R.x,show j ≠ 0 by omega]
  refine ⟨P++(Q++G),?_,?_⟩
  · have := Nat.mul_le_mul_right (unitCost k) jk
    rw [List.length_append,List.length_append,Nat.succ_mul]
    unfold rowCost at *
    omega
  rw [← e] at a
  have before := u.keep (P++(Q++G))
  simp only [List.append_assoc] at before ⊢
  refine .mk a before ?_ ?_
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
      split at e
      next z =>
        cases e
        have az : a.x = 0 := by cases a <;> simp_all only [R.top,R.x,Nat.succ_ne_zero]
        rw [az] at h
        obtain ⟨G,w,o⟩ := h.lastStep cl lj jk
        have out : (r.push j r.shift none).x = r.x-bit j := by
          simp [R.push,R.x,show j ≠ 0 by omega]
        rw [← out] at o
        refine ⟨G,?_,.mk o (u.keep _) (by intro y t; cases t) (by intro y t; cases t)⟩
        have := Nat.mul_le_mul_right (unitCost k) (show r.last ≤ k by omega)
        rw [Nat.succ_mul]; unfold rowCost at *; omega
      next z =>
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
            apply complete u q lj jk
            rw [w]
            have iso : Isolated Model a.x := ⟨i.mem,i.status.mp s⟩
            have le := (isolated_mesh iso i.pos).2.1
            have al : a.last = exponent a.x := Nat.le_antisymm
              ((i.mesh _).mp ((le _).mpr (Nat.le_refl _)))
              ((le _).mp ((i.mesh _).mpr (Nat.le_refl _)))
            rw [al]
            intro G
            exact (h.extend G).isolatedStep cl lj jk (v.holds.keep G) iso i.pos m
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
            apply complete u q lj jk
            rw [bx]
            intro G
            exact ⟨[],Nat.zero_le _,(h.extend G).limitStep cl lj⟩

theorem shared_prefix {s : Bool} {t : Rat}
    (lo : ¬ meets s t (n:Rat)) (hi : meets s t ((n:Rat)+1)) (l : j ≤ k) :
    ∃ H : Gates, H.length ≤ 2*(n+1)+j*((n+1)*rowCost k) ∧ Ready H k (scan s t n j) := by
  induction j with
  | zero => simpa only [scan,Nat.zero_mul,Nat.add_zero] using whole_ready k (n+1)
  | succ j ih =>
    obtain ⟨H,d,u⟩ := ih (by omega)
    obtain ⟨w,e⟩ := scan_ok lo hi j
    rw [scan,step,Nat.succ_mul j]
    split
    · cases eq : Scan.append (scan s t n j).top (scan s t n j) (j+1) with
      | none => exact ⟨H,by omega,u⟩
      | some b =>
        obtain ⟨G,z,a⟩ := works H k _ u w.good w.pos (Nat.le_refl _) (Nat.succ_le_succ w.last) l eq
        have := Nat.mul_le_mul_right (rowCost k) e
        exact ⟨G++H,by rw [List.length_append]; omega,a⟩
    · exact ⟨H,by omega,u⟩

theorem shared_representation {x : Rat} (m : Model x) (msh : OnMesh x k)
    (l : (n:Rat) ≤ x) (hi : x < (n:Rat)+1) :
    ∃ H : Gates, H.length ≤ 2*(n+1)+k*((n+1)*rowCost k) ∧ Holds H x := by
  by_cases eq : x = (n:Rat)
  · obtain ⟨H,b,g⟩ := whole_ready k n
    have w := g.holds
    rw [(whole_ok n).2.1,← eq] at w
    exact ⟨H,by omega,w⟩
  have lo : ¬ meets false x (n:Rat) := show ¬ x ≤ _ by grind only
  have up : meets false x ((n:Rat)+1) := Rat.le_of_lt hi
  obtain ⟨H,b,g⟩ := shared_prefix lo up (Nat.le_refl k)
  have best := (scan_ok lo up k).1.weak msh
  have a := g.holds
  have low : x ≤ (scan false x n k).x := best.2.1
  have high := best.2.2 _ m (show meets false x x from Rat.le_refl)
  rw [show x = (scan false x n k).x by grind only] <;> exact ⟨H,b,a⟩

end ENX.Sharing
