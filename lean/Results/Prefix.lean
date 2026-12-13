import Results.Rich
namespace ENX.Stretch
open ENX.Ord

/-- A prefix already in place to the left of a suffix of size at
most ω^a. Its action commutes with a step on any nonempty suffix. -/
structure Rule (P : ENX.Ord → ENX.Ord) (v : ENX.Ord) : Prop where
  valid : OK (P v)
  ne : P v ≠ z
  kind : (P v).inc = v.inc
  lower : ∀ n, down n (P v) = P (down n v)

def Context (P : ENX.Ord → ENX.Ord) (a : ENX.Ord) : Prop :=
  ∀ v, OK v → (v < pow a ∨ v = pow a) → v ≠ z → Rule P v

variable {a b v : ENX.Ord} {P Q : ENX.Ord → ENX.Ord}

theorem Rule.comp (h : Rule P (Q v)) (g : Rule Q v) : Rule (P ∘ Q) v :=
  ⟨h.valid,h.ne,h.kind.trans g.kind,fun n => by simp only [Function.comp_apply,h.lower,g.lower]⟩

theorem Context.id (a : ENX.Ord) : Context _root_.id a :=
  fun _ h _ ne => ⟨h,ne,rfl,fun _ => rfl⟩

theorem Context.top (h : Context P a) (o : OK a) : Rule P (pow a) :=
  h _ (pow_ok o) (.inr rfl) (by simp [pow])

theorem Context.restrict (h : Context P a) (l : b < a) : Context P b := by
  intro v o e ne
  have lt : pow b < pow a := lex.mpr (.inl l)
  exact h _ o (.inl (e.elim (fun g => trans g lt) (fun g => g.symm ▸ lt))) ne

def put (b : ENX.Ord) (i : Nat) (v : ENX.Ord) :=
  if v = pow b then node b i z else keep b i v

theorem put_top (b : ENX.Ord) (i : Nat) : put b i (pow b) = node b i z :=
  ite_eq_left rfl

theorem put_zero (b : ENX.Ord) (i : Nat) : put b i z = keep b i z :=
  ite_eq_right (by simp [pow])

theorem put_small (lt : v < pow b) (i : Nat) : put b i v = keep b i v :=
  ite_eq_right (by intro e; rw [e] at lt; exact irrefl _ lt)

theorem put_rule (o : OK b) (g : OK v) (lt : v < pow b ∨ v = pow b) (ne : v ≠ z)
    (i : Nat) : Rule (put b i) v := by
  rcases lt with lt|rfl
  · have e := put_small lt i
    have m := (keep_ok o g (lt_pow_iff.mp lt) i).1
    have d (n : Nat) := put_small (trans (down_sub n g ne).2 lt) i
    cases i with
    | zero => exact ⟨by rwa [e],by rwa [e],by rw [e]; rfl,fun n => by rw [e,d]; rfl⟩
    | succ i =>
      cases v with
      | z => contradiction
      | node c j u =>
        constructor
        · rwa [e]
        · rw [e]; simp [keep]
        · rw [e]; rfl
        · intro n; rw [e,d]; rfl
  · constructor
    · rw [put_top]; exact ⟨o,True.intro,True.intro⟩
    · rw [put_top]; simp
    · rw [put_top]; rfl
    · intro n
      have l := (down_sub n g ne).2
      rw [put_top,put_small l,down]
      rfl

theorem Context.prepend (h : Context P a) (l : b < a) (o : OK b) (i : Nat) :
    Context (P ∘ put b i) b := by
  intro v g t ne
  have d := put_rule o g t ne i
  apply Rule.comp _ d
  apply h _ d.valid _ d.ne
  left
  rcases t with lt|rfl
  · rw [put_small lt]
    cases i with
    | zero => exact trans lt (lex.mpr (.inl l))
    | succ => exact lex.mpr (.inl l)
  · rw [put_top]; exact lex.mpr (.inl l)
end ENX.Stretch

