import Results.Rank

/-! Accounting for sequential recursive calls without constructing a
global stack. A Hardy computation can first pay for a smaller child,
then the suspended continuation. -/
namespace ENX.Pay
open ENX.Ord

def Pays (a : ENX.Ord) (t c : Nat) := t+c ≤ Ord.F a t

variable {a b e : ENX.Ord} {t i j : Nat}

theorem lower (oe : OK e) (oa : OK a) (lt : a < e) (sm : norm a < t)
    (ht : 1 < t) (h : Pays a t i) : Pays e t i := by
  obtain ⟨k,le,eq⟩ := visit_value (t:=t) (pow_ok oe) (pow_ok oa)
    (lex.mpr (.inl lt)) (by simp only [pow,norm]; omega)
  unfold Pays Ord.F at *
  rw [eq]
  exact Nat.le_trans h (H_mono (pow_ok oa) (by simp only [pow,norm]; omega) le)

theorem sequence (oe : OK e) (oa : OK a) (ob : OK b) (ab : a < b) (be : b < e)
    (sa : norm a < t) (sb : norm b < t) (ht : 1 < t)
    (first : Pays a t i) (next : Pays b (t+i) j) : Pays e t (i+j) := by
  have o : OK (node b 0 (pow a)) := ⟨ob,pow_ok oa,ab⟩
  obtain ⟨k,le,eq⟩ := visit_value (t:=t) (pow_ok oe) o (lex.mpr (.inl be))
    (by simp only [pow,norm]; omega)
  rw [suffix ob (pow_ok oa) (show Below b (pow a) from ab)] at eq
  unfold Pays Ord.F at *
  have c := Nat.le_trans first (H_mono (pow_ok oa) (by simp only [pow,norm]; omega) le)
  rw [eq,← Nat.add_assoc]
  exact Nat.le_trans next (H_mono (pow_ok ob) (by simp only [pow,norm]; omega) c)

theorem unit (t : Nat) : Pays z t 1 := by rw [Pays,F_zero]; exact Nat.le_refl _
theorem nil (o : OK a) (t : Nat) : Pays a t 0 := H_ge (pow_ok o) t

/-- Initially use two copies of omega^a. After a reset the second
copy is replaced by omega^b with b < a. The phase is stored plus one. -/
def code (a : ENX.Ord) (b : Option ENX.Ord) (i : Nat) :=
  match b with
  | none => node a 1 (node z i z)
  | some v => node a 0 (node v 0 (node z i z))

def Proper (a : ENX.Ord) (t : Nat) : Option ENX.Ord → Prop
  | none => True
  | some v => OK v ∧ z < v ∧ v < a ∧ norm v < t

variable {u v : Option ENX.Ord} {d : ENX.Ord}

theorem Proper.later (h : Proper a t u) (l : t ≤ j) : Proper a j u := by
  cases u with
  | none => trivial
  | some b => exact ⟨h.1,h.2.1,h.2.2.1,Nat.lt_of_lt_of_le h.2.2.2 l⟩

theorem normal (o : OK a) (p : z < a) (h : Proper a t u) (i : Nat) :
    OK (code a u i) := by
  cases u with
  | none => exact ⟨o,⟨True.intro,True.intro,True.intro⟩,p⟩
  | some b => exact ⟨o,⟨h.1,⟨True.intro,True.intro,True.intro⟩,h.2.1⟩,h.2.2.1⟩

theorem small (s : norm a < t) (h : Proper a t u) (hi : i+1 < t) (ht : 2 < t) :
    norm (code a u i) < t := by
  cases u with
  | none => simp only [code,norm]; omega
  | some b => have := h.2.2.2; simp only [code,norm]; omega

theorem positive (a u i) : z < code a u i := by cases u <;> exact zero_lt

theorem child (l : d < a) : code d v i < code a u j := by
  cases u <;> cases v <;> exact lex.mpr (.inl l)

theorem phase (h : i < j) : code a u i < code a u j := by
  have e : node z i z < node z j z := lex.mpr (.inr ⟨rfl,.inl h⟩)
  cases u with
  | none => exact lex.mpr (.inr ⟨rfl,.inr ⟨rfl,e⟩⟩)
  | some b => exact lex.mpr (.inr ⟨rfl,.inr ⟨rfl,lex.mpr (.inr ⟨rfl,.inr ⟨rfl,e⟩⟩)⟩⟩)

theorem restart (l : ∀ b, u = some b → d < b) :
    code a (some d) i < code a u j := by
  cases u with
  | none => exact lex.mpr (.inr ⟨rfl,.inl (by decide)⟩)
  | some b => exact lex.mpr (.inr ⟨rfl,.inr ⟨rfl,lex.mpr (.inl (l b rfl))⟩⟩)

end ENX.Pay
