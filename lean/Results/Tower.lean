import Results.Ordinal
import Results.CNF

/-! Transport the cut isomorphism through the hereditary CNF hierarchy. -/
namespace ENX.Cuts
open ENX.Ord Code

structure Table (n : Nat) (f : Option Rat → ENX.Ord) : Prop where
  bottom : f none = z
  image : ∀ x, InCut (n:Rat) x → OK (f x) ∧ f x < tower n
  onto : ∀ a, OK a → a < tower n → ∃ x, InCut (n:Rat) x ∧ f x = a
  cmp : ∀ x y, InCut (n:Rat) x → InCut (n:Rat) y → (f x < f y ↔ Before x y)

variable {f : Option Rat → ENX.Ord} {n i : Nat} {x y : Rat} {a u : ENX.Ord}

theorem Table.pos (h : Table n f) (m : F x) (l : x < n) : z < f (some x) := by
  rw [← h.bottom]
  exact (h.cmp none (some x) True.intro ⟨m,l⟩).mpr True.intro

theorem Table.inj (h : Table n f) (m : F x) (l : x < n) (p : F y) (e : y < n)
    (eq : f (some x) = f (some y)) : x = y := by
  have g := h.cmp (some x) (some y) ⟨m,l⟩ ⟨p,e⟩
  have b := h.cmp (some y) (some x) ⟨p,e⟩ ⟨m,l⟩
  simp [Before,eq] at g b
  grind only

def pack (f : Option Rat → ENX.Ord) : Code → ENX.Ord
  | fin m => nat m
  | term x i c => node (f (some x)) i (pack f c)

def Slice (f : Option Rat → ENX.Ord) (n : Nat) (x : Rat) (a : ENX.Ord) : Prop :=
  z < a ∧ (∀ y, F y → y < n → (f (some y) < a ↔ y < x))

theorem Table.full (h : Table n f) : Slice f n n (tower n) := by
  refine ⟨?_,fun y m l => iff_of_true (h.image (some y) ⟨m,l⟩).2 l⟩
  have q := (h.image none True.intro).2
  rwa [h.bottom] at q

theorem Table.part (h : Table n f) (m : F x) (l : x < n) : Slice f n x (f (some x)) :=
  ⟨h.pos m l,fun y p e => h.cmp (some y) (some x) ⟨p,e⟩ ⟨m,l⟩⟩

theorem Table.valid (h : Table n f) {c : Code} (hc : Valid x c)
    (l : x ≤ n) (s : Slice f n x a) : OK (pack f c) ∧ Below a (pack f c) := by
  induction c generalizing x a with
  | fin m =>
    cases m with
    | zero => exact ⟨True.intro,True.intro⟩
    | succ => exact ⟨⟨True.intro,True.intro,True.intro⟩,s.1⟩
  | term y j c ih =>
    obtain ⟨m,lt,v⟩ := hc
    have e : y < n := by grind only
    have q := ih v (Rat.le_of_lt e) (h.part m e)
    exact ⟨⟨(h.image (some y) ⟨m,e⟩).1,q.1,q.2⟩,(s.2 y m e).mpr lt⟩

theorem Table.unpack (h : Table n f) (o : OK u) (b : Below a u)
    (s : Slice f n x a) (e : a = tower n ∨ a < tower n) :
    ∃ c, Valid x c ∧ pack f c = u := by
  induction u generalizing x a with
  | z => exact ⟨fin 0,True.intro,rfl⟩
  | node y j v _ ih =>
    have ya : y < a := b
    have l : y < tower n := e.elim (fun q => q ▸ ya) (trans ya)
    obtain ⟨p,mp,eq⟩ := h.onto y o.1 l
    cases p with
    | none =>
      rw [h.bottom] at eq
      subst y
      have ev := below_zero o.2.2
      subst v
      exact ⟨fin (j+1),True.intro,rfl⟩
    | some t =>
      obtain ⟨m,tn⟩ := mp
      subst y
      obtain ⟨c,hc,ec⟩ := ih o.2.1 o.2.2 (h.part m tn) (.inr l)
      exact ⟨term t j c,⟨m,(s.2 t m tn).mp ya,hc⟩,by rw [pack,ec]⟩

theorem Table.compare (h : Table n f) {c d : Code} (hc : Valid x c) (hd : Valid y d)
    (lx : x ≤ n) (ly : y ≤ n) : pack f c < pack f d ↔ Less c d := by
  induction c generalizing x y d with
  | fin i =>
    cases d with
    | fin j => cases i <;> cases j <;> simp [pack,nat,lex,Less]
    | term b j v =>
      have pos := h.pos hd.1 (by have := hd.2.1; grind only)
      cases i with
      | zero => exact iff_of_true zero_lt True.intro
      | succ => exact iff_of_true (lex.mpr (.inl pos)) True.intro
  | term a i u ih =>
    obtain ⟨ma,ax,hu⟩ := hc
    have an : a < n := by grind only
    cases d with
    | fin j =>
      have pos := h.pos ma an
      cases j with
      | zero => exact iff_of_false (not_lt_zero _) id
      | succ =>
        apply iff_of_false _ id
        intro l
        rcases lex.mp l with q|⟨q,_⟩
        · exact not_lt_zero _ q
        · rw [q] at pos; exact irrefl _ pos
    | term b j v =>
      obtain ⟨mb,by',hv⟩ := hd
      have bn : b < n := by grind only
      have cmp : f (some a) < f (some b) ↔ a < b :=
        h.cmp (some a) (some b) ⟨ma,an⟩ ⟨mb,bn⟩
      have eq : f (some a) = f (some b) ↔ a = b :=
        ⟨h.inj ma an mb bn,fun q => by rw [q]⟩
      rw [pack,pack,lex,cmp,eq,ih hu hv (Rat.le_of_lt an) (Rat.le_of_lt bn),Less]


theorem Table.transport (h : Table n f) {A : Type} (P : A → Prop) (L : A → A → Prop)
    (g : Code → A) (o : ∀ c, Valid n c → P (g c))
    (sur : ∀ x, P x → ∃ c, Valid n c ∧ g c = x)
    (inj : ∀ c d, Valid n c → Valid n d → g c = g d → c = d)
    (cmp : ∀ c d, Valid n c → Valid n d → (L (g c) (g d) ↔ Less c d)) :
    ∃ u : A → ENX.Ord,
      (∀ x, P x → OK (u x) ∧ u x < tower (n+1)) ∧
      (∀ a, OK a → a < tower (n+1) → ∃ x, P x ∧ u x = a) ∧
      (∀ x y, P x → P y → (u x < u y ↔ L x y)) := by
  letI : Nonempty Code := ⟨fin 0⟩
  let inv := fun x => Classical.epsilon (fun c => Valid n c ∧ g c = x)
  have test (x) (hx : P x) : Valid n (inv x) ∧ g (inv x) = x :=
    Classical.epsilon_spec (sur x hx)
  refine ⟨fun x => pack f (inv x),?_,?_,?_⟩
  · intro x hx
    have r := h.valid (test x hx).1 Rat.le_refl h.full
    exact ⟨r.1,lt_pow_iff.mpr r.2⟩
  · intro a oa lt
    obtain ⟨c,v,e⟩ := h.unpack oa (lt_pow_iff.mp lt) h.full (.inl rfl)
    have q := test _ (o c v)
    exact ⟨g c,o c v,show pack f (inv (g c)) = a by rw [inj _ _ q.1 v q.2,e]⟩
  · intro x y hx hy
    obtain ⟨u,ux⟩ := test x hx
    obtain ⟨v,vy⟩ := test y hy
    have b := cmp _ _ u v
    rw [ux,vy] at b
    exact (h.compare u v Rat.le_refl Rat.le_refl).trans b.symm

theorem tables (n : Nat) : ∃ f, Table n f := by
  induction n with
  | zero =>
    have empty (x) (h : InCut ((0:Nat):Rat) x) : x = none := by
      cases x with
      | none => rfl
      | some a =>
        have := Pilot.Digit.nonneg ((Scan.model_tree _).mpr h.1)
        have lt : a < 0 := h.2
        grind only
    refine ⟨fun _ => z,rfl,fun _ _ => ⟨True.intro,zero_lt⟩,?_,?_⟩
    · intro a _ lt
      exact ⟨none,True.intro,(below_zero (lt_pow_iff.mp lt)).symm⟩
    · intro x y hx hy
      rw [empty x hx,empty y hy]
      exact Iff.rfl
  | succ n ih =>
    obtain ⟨f,h⟩ := ih
    obtain ⟨g,o,s,i,c⟩ := exact_cut n ((Scan.model_tree _).mp (Pilot.Digit.integer_model n))
    obtain ⟨u,im,sur,cmp⟩ := h.transport (InCut ((n:Rat)+1)) Before g o s i c
    have e : ((n+1:Nat):Rat) = (n:Rat)+1 := by simp
    have b : u none = z := by
      obtain ⟨x,hx,ex⟩ := sur z True.intro zero_lt
      cases x with
      | none => exact ex
      | some a =>
        have l := (cmp none (some a) True.intro hx).mpr True.intro
        rw [ex] at l
        exact False.elim (not_lt_zero _ l)
    exact ⟨u,b,by rwa [e],by rwa [e],by rwa [e]⟩

/-- The cut on ordinary finite-tree values at every positive integer
is the full initial segment of CNFs strictly below the corresponding tower. -/
theorem integer_cut (n : Nat) :
    ∃ f : Rat → ENX.Ord,
      (∀ x, F x → x < ((n+1:Nat):Rat) → OK (f x) ∧ f x < tower (n+1)) ∧
      (∀ a, OK a → a < tower (n+1) → ∃ x, F x ∧ x < ((n+1:Nat):Rat) ∧ f x = a) ∧
      (∀ x y, F x → F y → x < ((n+1:Nat):Rat) → y < ((n+1:Nat):Rat) →
        (f x < f y ↔ x < y)) := by
  obtain ⟨f,h⟩ := tables n
  have l : (0:Rat) < (n:Rat)+1 := by
    have := Pilot.Digit.nonneg (Pilot.Digit.integer_model n)
    grind only
  have zero : F 0 := (Scan.model_tree _).mp Pilot.Digit.zero_model
  obtain ⟨g,o,s,i,c⟩ := final_segment n 0 ((Scan.model_tree _).mp (Pilot.Digit.integer_model n)) zero l
  have pos (x) (m : F x) := Pilot.Digit.nonneg ((Scan.model_tree _).mpr m)
  obtain ⟨u,im,sur,cmp⟩ := h.transport (fun x => F x ∧ x < (n:Rat)+1) (· < ·) g
    (fun t ht => ⟨(o t ht).1,(o t ht).2.2⟩)
    (fun x hx => s x hx.1 (pos x hx.1) hx.2) i c
  rw [show ((n+1:Nat):Rat) = (n:Rat)+1 by simp]
  refine ⟨u,fun x m a => im x ⟨m,a⟩,?_,fun x y m p a b => cmp x y ⟨m,a⟩ ⟨p,b⟩⟩
  intro a ha lt
  obtain ⟨x,⟨m,b⟩,e⟩ := sur a ha lt
  exact ⟨x,m,b,e⟩

end ENX.Cuts

