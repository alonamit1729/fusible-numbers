import Std

/-! Finite hereditary Cantor normal forms below epsilon zero, without
external ordinal libraries. A node stores one less than its coefficient. -/
namespace ENX
inductive Ord where
  | z
  | node (exp : Ord) (extra : Nat) (tail : Ord)
  deriving DecidableEq

namespace Ord

def lt : Ord → Ord → Prop
  | z,z => False
  | z,node .. => True
  | node ..,z => False
  | node a i u,node b j v =>
    lt a b ∨ a = b ∧ (i < j ∨ i = j ∧ lt u v)

instance : LT Ord := ⟨lt⟩

def Below (a : Ord) : Ord → Prop
  | z => True
  | node b _ _ => b < a

def OK : Ord → Prop
  | z => True
  | node a _ u => OK a ∧ OK u ∧ Below a u

def norm : Ord → Nat
  | z => 0
  | node a n u => max (max a.norm (n+1)) u.norm

def pow (a : Ord) := node a 0 z
def nat : Nat → Ord
  | 0 => z
  | n+1 => node z n z
def tower : Nat → Ord
  | 0 => pow z
  | n+1 => pow (tower n)

variable {a b c u v w : Ord} {i j k n t : Nat}

@[simp] theorem zero_lt : z < node a i u := True.intro
@[simp] theorem not_lt_zero (a : Ord) : ¬ a < z := by cases a <;> exact id
theorem lex : node a i u < node b j v ↔
    a < b ∨ a = b ∧ (i < j ∨ i = j ∧ u < v) := Iff.rfl

@[simp] theorem irrefl (a : Ord) : ¬ a < a := by
  induction a with
  | z => exact id
  | node a n u ha hu => simp [lex,ha,hu]

theorem tri (a b : Ord) : a < b ∨ a = b ∨ b < a := by
  induction a generalizing b with
  | z => cases b <;> simp
  | node a i u ha hu =>
    cases b with
    | z => simp
    | node b j v =>
      have := ha b
      have := hu v
      simp only [lex]
      grind only

theorem trans (h : a < b) (g : b < c) : a < c := by
  induction a generalizing b c with
  | z => cases c with
         | z => exact False.elim (not_lt_zero _ g)
         | node => exact zero_lt
  | node a i u ha hu =>
    cases b with
    | z => exact False.elim (not_lt_zero _ h)
    | node b j v =>
      cases c with
      | z => exact False.elim (not_lt_zero _ g)
      | node c k w =>
        simp only [lex] at *
        grind

theorem asym (h : a < b) : ¬ b < a := fun g => irrefl _ (trans h g)

theorem Below.mono (h : Below a u) (e : a < b) : Below b u := by
  cases u with
  | z => trivial
  | node => exact trans h e

theorem Below.lt (h : Below a u) : u < node a n v := by
  cases u with
  | z => exact zero_lt
  | node => exact lex.mpr (.inl h)

theorem Below.smaller (h : Below a u) (e : v < u) : Below a v := by
  cases v with
  | z => trivial
  | node b j r =>
    cases u with
    | z => exact False.elim (not_lt_zero _ e)
    | node c k s =>
      rcases lex.mp e with l|⟨rfl,_⟩
      · exact trans l h
      · exact h

theorem lt_pow_iff : u < pow a ↔ Below a u := by
  cases u <;> simp [pow,lex,Below]

theorem pow_ok (h : OK a) : OK (pow a) := ⟨h,True.intro,True.intro⟩
theorem tower_ok (n : Nat) : OK (tower n) := by
  induction n with
  | zero => exact pow_ok True.intro
  | succ n ih => exact pow_ok ih

/-- Only normal smaller terms may appear as descendants. -/
def sub (a b : Ord) := OK a ∧ a < b

theorem node_acc (ha : Acc sub a) (n : Nat) (hu : Acc sub u) :
    Acc sub (node a n u) := by
  induction ha generalizing n u with
  | intro a _ ia =>
    have aux : ∀ q, OK q → Below a q → Acc sub q := by
      intro q
      induction q with
      | z => exact fun _ _ => Acc.intro _ (fun _ h => False.elim (not_lt_zero _ h.2))
      | node c i r _ ir =>
        rintro ⟨oc,orr,bc⟩ ca
        exact ia c ⟨oc,ca⟩ i (ir orr (bc.mono ca))
    induction n using Nat.strongRecOn generalizing u with
    | ind n inn =>
      induction hu with
      | intro u _ iu =>
        constructor
        intro v h
        cases v with
        | z => exact Acc.intro _ (fun _ h => False.elim (not_lt_zero _ h.2))
        | node b m w =>
          obtain ⟨⟨ob,ow,below⟩,e⟩ := h
          rcases lex.mp e with l | ⟨rfl,l|⟨rfl,l⟩⟩
          · exact ia b ⟨ob,l⟩ m (aux w ow (below.mono l))
          · exact inn m l (aux w ow below)
          · exact iu w ⟨ow,l⟩

theorem accessible (a : Ord) : Acc sub a := by
  induction a with
  | z => exact Acc.intro _ (fun _ h => False.elim (not_lt_zero _ h.2))
  | node _ n _ ih it => exact node_acc ih n it

theorem wf : WellFounded sub := ⟨accessible⟩


def inc : Ord → Bool
  | z => false
  | node a _ z => decide (a = z)
  | node _ _ (node b j v) => inc (node b j v)

/-- Keep c copies of ω^a, then concatenate v. -/
def keep (a : Ord) : Nat → Ord → Ord
  | 0,v => v
  | n+1,v => node a n v

def expand (a : Ord) (s : Bool) (b : Ord) (t : Nat) :=
  if a = z then z else node b (if s then t-1 else 0) z

/-- One ENX descent step on the ordinal. Intended for t positive. -/
def down (t : Nat) : Ord → Ord
  | z => z
  | node a n z => keep a n (expand a a.inc (down t a) t)
  | node a n (node b m v) => node a n (down t (node b m v))

theorem expand_ok (a : Ord) (s : Bool) (t : Nat)
    (h : a ≠ z → OK b ∧ b < a) :
    OK (expand a s b t) ∧ Below a (expand a s b t) := by
  unfold expand
  split
  next => exact ⟨True.intro,True.intro⟩
  next ne => exact ⟨⟨(h ne).1,True.intro,True.intro⟩,(h ne).2⟩

theorem keep_ok (ha : OK a) (hu : OK u) (lo : Below a u) (n : Nat) :
    OK (keep a n u) ∧ keep a n u < node a n z := by
  cases n with
  | zero => exact ⟨hu,lo.lt⟩
  | succ n => exact ⟨⟨ha,hu,lo⟩,lex.mpr (.inr ⟨rfl,.inl (Nat.lt_succ_self _)⟩)⟩

theorem down_sub (t : Nat) (h : OK a) (ne : a ≠ z) : sub (down t a) a := by
  induction a with
  | z => contradiction
  | node a n u ha hu =>
    obtain ⟨oa,ou,l⟩ := h
    cases u with
    | z =>
      obtain ⟨v,w⟩ := expand_ok a a.inc t (fun e => ha oa e)
      exact keep_ok oa v w n
    | node b j v =>
      obtain ⟨p,q⟩ := hu ou (by simp)
      exact ⟨⟨oa,p,l.smaller q⟩,lex.mpr (.inr ⟨rfl,.inr ⟨rfl,q⟩⟩)⟩

/-- The successor operation on a final constant term. -/
def succ : Ord → Ord
  | z => nat 1
  | node a n u => if a = z then node z (n+1) z else node a n (succ u)

theorem below_zero (h : Below z u) : u = z := by
  cases u with
  | z => rfl
  | node b _ _ => exact False.elim (not_lt_zero b h)

theorem inc_pred (o : OK a) (s : a.inc = true) (t : Nat) : succ (down t a) = a := by
  induction a with
  | z => cases s
  | node a n u _ ih =>
    obtain ⟨_,ou,l⟩ := o
    cases u with
    | z =>
      simp [inc] at s
      subst a
      cases n <;> simp [down,keep,expand,succ,nat]
    | node b j v =>
      have ne : a ≠ z := by intro e; subst a; cases below_zero l
      rw [down,succ,ite_eq_right ne,ih ou s]

theorem lt_succ (h : OK a) (vok : OK v) (l : v < succ a) : v < a ∨ v = a := by
  induction a generalizing v with
  | z =>
    cases v with
    | z => exact .inr rfl
    | node b j w =>
      simp [succ,nat,lex] at l
  | node a n u _ ih =>
    obtain ⟨_,ou,lo⟩ := h
    cases v with
    | z => exact .inl zero_lt
    | node b j w =>
      rw [succ] at l
      split at l
      next e =>
        subst a
        have := below_zero lo
        rcases lex.mp l with lt | ⟨rfl,k⟩
        · exact False.elim (not_lt_zero _ lt)
        · have := below_zero vok.2.2
          simp only [lex]
          grind
      next ne =>
        rcases lex.mp l with lt|⟨rfl,k|⟨rfl,q⟩⟩
        · exact .inl (lex.mpr (.inl lt))
        · exact .inl (lex.mpr (.inr ⟨rfl,.inl k⟩))
        · rcases ih ou vok.2.1 q with l|rfl
          · exact .inl (lex.mpr (.inr ⟨rfl,.inr ⟨rfl,l⟩⟩))
          · exact .inr rfl


theorem skip (o : OK a) (lim : a.inc = false) (p : OK v)
    (l : v < a) (small : norm v < t) : v < down t a := by
  induction a generalizing v with
  | z => exact False.elim (not_lt_zero _ l)
  | node a n u ha hu =>
    obtain ⟨oa,ou,low⟩ := o
    cases u with
    | node c i r =>
      rw [down]
      cases v with
      | z => exact zero_lt
      | node b j w =>
        rcases lex.mp l with e|⟨rfl,g|⟨rfl,q⟩⟩
        · exact lex.mpr (.inl e)
        · exact lex.mpr (.inr ⟨rfl,.inl g⟩)
        · rw [norm] at small
          exact lex.mpr (.inr ⟨rfl,.inr ⟨rfl,hu ou lim p.2.1 q (by omega)⟩⟩)
    | z =>
      have ne : a ≠ z := by simpa [inc] using lim
      have exp : ∀ w, OK w → Below a w → norm w < t →
          w < expand a a.inc (down t a) t := by
        intro w pw lw sw
        rw [expand,ite_eq_right ne]
        cases w with
        | z => exact zero_lt
        | node c j r =>
          rw [norm] at sw
          have co := pw.1
          have ca : c < a := lw
          cases s : a.inc with
          | false => exact lex.mpr (.inl (ha oa s co ca (by omega)))
          | true =>
            have e := inc_pred oa s t
            have h := lt_succ (down_sub t oa ne).1 co (show c < succ (down t a) by rwa [e])
            rcases h with h | eq
            · exact lex.mpr (.inl h)
            · exact lex.mpr (.inr ⟨eq,.inl (by simp; omega)⟩)
      rw [down]
      cases n with
      | zero => exact exp _ p (lt_pow_iff.mp l) small
      | succ n =>
        rw [keep]
        cases v with
        | z => exact zero_lt
        | node b j w =>
          rcases lex.mp l with e|⟨rfl,g|⟨rfl,q⟩⟩
          · exact lex.mpr (.inl e)
          · by_cases eq : j = n
            · rw [norm] at small
              exact lex.mpr (.inr ⟨rfl,.inr ⟨eq,exp w p.2.1 p.2.2 (by omega)⟩⟩)
            · exact lex.mpr (.inr ⟨rfl,.inl (by omega)⟩)
          · exact False.elim (not_lt_zero _ q)

theorem no_skip (o : OK a) (p : OK v) (l : v < a) (small : norm v < t) :
    v < down t a ∨ v = down t a := by
  cases s : a.inc with
  | false => exact .inl (skip o s p l small)
  | true =>
    have ne : a ≠ z := by intro e; subst a; cases s
    exact lt_succ (down_sub t o ne).1 p (by rwa [inc_pred o s t])

end Ord
end ENX

