import Results.Construct

/-! The change in the number of live state links pays for nested carries.
In particular this potential does not require distinct terminal records. -/
namespace ENX.Sharing.Emit
open Pilot Pilot.Digit Pilot.Exchange ENX.Scan
variable {H : Gates} {k f j : Nat} {r a b : R}

def links : R → Nat
  | .zero => 0
  | .node _ _ _ _ none => 0
  | .node _ _ _ _ (some a) => links a + 1

theorem links_live (h : r.state = some a) : links r = links a + 1 := by
  cases r with
  | zero => cases h
  | node _ _ _ _ s => change s = some a at h; subst s; rfl

theorem links_dead (h : r.state = none) : links r = 0 := by
  cases r with
  | zero => rfl
  | node _ _ _ _ s => change s = none at h; subst s; rfl

theorem links_top (g : Good r) : links r ≤ r.top := by
  induction g with
  | zero => exact Nat.le_refl _
  | @node r i _ _ _ ih =>
    cases e : r.state with
    | none => rw [links_dead e]; omega
    | some a =>
      rw [links_live e]
      have := ih _ e
      have := (i.live a e).1
      omega

/-- In records made by the scanner, the saved operand count is bounded
by the shift. Include old prefixes to allow for arbitrary rollback. -/
inductive Balanced : R → Prop where
  | zero : Balanced .zero
  | mk {r : R} : (spine r).length ≤ r.shift → Balanced r.parent →
      (∀ a, r.state = some a → Balanced a) → Balanced r

theorem Balanced.size (s : Balanced r) : (spine r).length ≤ r.shift := by
  cases s with
  | zero => exact Nat.le_refl _
  | mk h _ _ => exact h

theorem Balanced.par (s : Balanced r) : Balanced r.parent := by
  cases s with
  | zero => exact .zero
  | mk _ h _ => exact h

theorem Balanced.live (s : Balanced r) (h : r.state = some a) : Balanced a := by
  cases s with
  | zero => cases h
  | mk _ _ t => exact t _ h

theorem balanced_whole (n : Nat) : Balanced (R.whole n) ∧ links (R.whole n) = n := by
  induction n with
  | zero => exact ⟨.zero,rfl⟩
  | succ n ih =>
    refine ⟨.mk (by simp [R.whole,spine,R.shift]) ih.1 ?_,?_⟩
    · intro a h; cases h; exact ih.1
    · change links (R.whole n)+1=n+1; rw [ih.2]

theorem Balanced.carry (s : Balanced r) (j : Nat) :
    match Scan.carry r j with
    | .ask a _ | .done a => Balanced a := by
  induction j generalizing r with
  | zero => exact s.par
  | succ j ih =>
    rw [Scan.carry]
    by_cases e : r.last=j+1
    · rw [ite_eq_left e]; exact ih s.par
    · rw [ite_eq_right e]; exact s

theorem line_len (L : List Rat) (x : Rat) : (line L x).length = L.length := by
  induction L generalizing x with
  | nil => rfl
  | cons y ys ih => simp [line,ih]

theorem last_len (L : List Rat) (i : Nat) : (last L i).length = L.length+i := by
  have ld : (ladder i).length = i := by
    induction i with
    | zero => rfl
    | succ n ih => simp [ladder,ih]
  simp [last,line_len,ld]

def Charge (H : Gates) (k f : Nat) :=
  ∀ {r b : R} {j : Nat}, Balanced r → Ready H k r → Good r → 0 < r.top → r.top ≤ f →
    r.last < j → j ≤ k → Scan.append f r j = some b →
    Balanced b ∧ (stamp H f r j).length + k*links r ≤ 2*f+j+k+k*links b

theorem carry_charge (ih : Charge H k f) (s : Balanced a) (u : Ready H k a)
    (g : Good a) (h : 0 < a.top) (l : a.top ≤ f) (jk : a.last ≤ k)
    (e : (carry a a.last).exec (Scan.append f) = some b) :
    Balanced b ∧ (parts (stamp H f) (carry a a.last)).length ≤ 2*f+k+k*links b := by
  have t := s.carry a.last
  have v := carry_ready u a.last
  have c := carry_ok g h (Nat.le_refl _)
  cases p : carry a a.last with
  | done z =>
    rw [p] at e t
    change some z = some b at e
    cases e
    exact ⟨t,Nat.zero_le _⟩
  | ask z d =>
    rw [p] at e t v c
    obtain ⟨gz,pz,le,lt,q,_⟩ := c
    obtain ⟨w,a'⟩ := ih t v gz pz (by omega) lt (by omega) e
    have nz : 1 ≤ links z := by
      cases eq : z.state with
      | none => cases f <;> simp [Plan.exec,Scan.append,eq] at e
      | some y => rw [links_live eq]; omega
    have := Nat.mul_le_mul_left k nz
    rw [Nat.mul_one] at this
    exact ⟨w,by rw [parts]; omega⟩

theorem charge (H : Gates) (k f : Nat) : Charge H k f := by
  induction f with
  | zero => intro r b j _ _ _ _ _ _ _ e; cases e
  | succ f ih =>
    intro r b j s u g p l lj jk e
    rw [Scan.append] at e
    cases eq : r.state with
    | none => simp [eq] at e
    | some a =>
      obtain ⟨v,h⟩ := u.live eq
      obtain ⟨lt,cl,m⟩ := (g.info p).live a eq
      have ga := g.state eq
      have sa := s.live eq
      have sl := s.size
      have la := links_live eq
      have jn : j ≠ 0 := by omega
      simp only [eq] at e
      rw [stamp]; simp only [eq]
      split at e
      next z =>
        rw [ite_eq_left z]
        cases e
        have := links_top ga
        refine ⟨.mk ?_ s (by intro y t; cases t),?_⟩
        · change (spine _).length ≤ r.shift; simp [R.push,spine,jn,sl]
        rw [last_len,la,show links a=0 by omega]
        simp only [R.push,links,Nat.mul_zero]; omega
      next z =>
        rw [ite_eq_right z]
        have pa : 0 < a.top := by omega
        have i := ga.info pa
        have d := (i.mesh _).mp m
        cases st : a.state with
        | none =>
          simp only [request,st] at e
          cases t : (carry a a.last).exec (Scan.append f) with
          | none => simp [t] at e
          | some y =>
            rw [t,Option.map_some] at e
            cases e
            obtain ⟨by',cost⟩ := carry_charge ih sa v ga pa (by omega) (by omega) t
            have iso : Isolated Model a.x := ⟨i.mem,i.status.mp st⟩
            have al := ((isolated_mesh iso i.pos).2.1 _).mp m
            let G := parts (stamp H f) (carry a a.last)
            have prep := (prepare_ok (v.holds.keep G) iso i.pos
              (show exponent a.x ≤ j-(r.shift+1) by omega)).1
            have sp : (spine (r.push j (r.shift+1) (some y))).length ≤ r.shift+1 := by
              simp only [R.push,spine,jn,ite_false,Nat.add_one_ne_self,eq,List.length_cons]
              omega
            refine ⟨.mk sp s (by intro a' t'; cases t'; exact by'),?_⟩
            simp only [request,st,t,joinRow,Nat.add_one_ne_self,ite_false,List.length_append,
              finish,line_len,show ∀ x, (wall x).length=2 from fun _ => rfl]
            rw [la,links_dead st,show links (r.push j (r.shift+1) (some y)) = links y+1 by rfl]
            simp only [Nat.mul_add,Nat.mul_one,Nat.mul_zero]
            unfold G at prep
            omega
        | some y =>
          simp only [request,st,Plan.exec] at e
          cases t : Scan.append f a (j-r.shift) with
          | none => simp [t] at e
          | some w =>
            rw [t,Option.map_some] at e
            cases e
            obtain ⟨bw,cost⟩ := ih sa v ga pa (by omega) (by omega) (by omega) t
            have sp : (spine (r.push j r.shift (some w))).length ≤ r.shift := by
              simp [R.push,spine,jn,sl]
            refine ⟨.mk sp s (by intro a' t'; cases t'; exact bw),?_⟩
            simp only [request,st,Plan.exec,t,parts,joinRow,ite_true,List.length_append,
              List.length_nil,finish,line_len,show ∀ x, (wall x).length=2 from fun _ => rfl]
            rw [la,show links (r.push j r.shift (some w)) = links w+1 by rfl]
            simp only [Nat.mul_add,Nat.mul_one]
            omega
end ENX.Sharing.Emit
