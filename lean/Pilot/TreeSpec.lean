import Init

/-! Standalone statement using finite trees, a minimum and function iteration.
This file knows nothing about the digit construction or the Pilot definitions. -/
namespace ENX

inductive Tree where
  | leaf
  | join (l r : Tree)

def value : Tree → Rat
  | .leaf => 0
  | .join l r => (value l + value r + 1) / 2

def legal : Tree → Prop
  | .leaf => True
  | .join l r => legal l ∧ legal r ∧ (value l - value r).abs < 1

def F (x : Rat) : Prop := ∃ t, legal t ∧ value t = x
abbrev Point := {x : Rat // F x}

def Next (x y : Point) : Prop :=
  x.val < y.val ∧ ∀ z : Point, x.val < z.val → y.val ≤ z.val

/-- The default branch makes s total. Statement explicitly rules it out. -/
noncomputable def s (x : Point) : Point := by
  classical
  exact if h : ∃ y, Next x y then Classical.choose h else x

noncomputable def iter (x : Point) : Nat → Point
  | 0 => x
  | n+1 => s (iter x n)

noncomputable def width (x : Point) (n : Nat) : Rat :=
  2 * ((s x).val - x.val) / (2 : Rat)^n

noncomputable def ell (x : Point) (n : Nat) : Rat :=
  (s x).val + 1 - width x n

def Statement : Prop :=
  (∀ x : Point, Next x (s x)) ∧
  ∀ (x : Point) (n : Nat), 1 ≤ n → ∀ r : Point,
    ell x n ≤ r.val → r.val < ell x (n+1) →
    ∃ z : Point, x.val+1-width x n ≤ z.val ∧ z.val < x.val+1 ∧
      ((iter x n).val - z.val).abs < 1 ∧
      r.val = ((iter x n).val + z.val + 1)/2

end ENX
