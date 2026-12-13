import Pilot.Transition

/-! The nested rows lemma. The induction is on the target alone. In one
case the target reads a bit and we retain the entire source word. -/
namespace Pilot.Digit

/-- Dom p q E D means the source E with p doublings dominates the target
D with q doublings. At matching positions i-p ≤ j-q means that the source
weight is at least the target weight. Use addition to avoid truncation. -/
def Dom (p q : Nat) : List Nat → List Nat → Prop
  | _, [] => True
  | [], _::_ => False
  | i::is, j::js => i+q ≤ j+p ∧ Dom p q is js

theorem dom_shift {p q r s : Nat} {E D : List Nat}
    (h : Dom p q E D) (adv : s+p ≤ q+r) : Dom r s E D := by
  induction D generalizing E with
  | nil => cases E <;> exact True.intro
  | cons j js ih =>
    cases E with
    | nil => exact False.elim h
    | cons i is => exact ⟨by have := h.1; omega,ih h.2⟩

/-- Doubling a tail never places one of its bits above the bit at
the preceding position of the original list. -/
theorem dom_tail {p q j : Nat} {E js : List Nat}
    (h : Dom p q E (j::js)) (v : Valid (j+1) js) :
    Dom p (q+1) E js := by
  induction js generalizing E j with
  | nil => cases E <;> exact True.intro
  | cons k ks ih =>
    cases E with
    | nil => exact False.elim h
    | cons i is =>
      rw [Dom] at h
      rw [Valid] at v
      exact ⟨by omega,ih h.2 v.2⟩

theorem nestedRun {x y : Rat} {k l p q : Nat} {E D : List Nat}
    (mx : Model x) (my : Model y) (xy : x ≤ y)
    (pk : p ≤ k) (ql : q ≤ l)
    (ax : OnMesh x (k-p)) (ay : OnMesh y (l-q))
    (ve : Valid (k+1) E) (vd : Valid (l+1) D)
    (dom : Dom p q E D) (src : Run Model x p E) : Run Model y q D := by
  induction D generalizing E x y k l p q with
  | nil => exact True.intro
  | cons j js ih =>
    by_cases empty : js = []
    · exact Or.inl empty
    cases E with
    | nil => exact False.elim dom
    | cons i is =>
      have ne : is ≠ [] := by
        intro h
        subst is
        cases js with
        | nil => exact empty rfl
        | cons => exact dom.2
      have xp : 0 < x := by
        rw [Run] at src
        exact (src.resolve_left ne).1
      have yp : 0 < y := by grind only
      rw [Valid] at ve vd
      obtain ⟨a,r,ma,lt,rle,al,stepA,readA⟩ := safeStep mx xp pk (d := i) ve.1 ax
      obtain ⟨b,s,mb,lt',sle,bl,stepB,readB⟩ := safeStep my yp ql (d := j) vd.1 ay
      apply (readB js).mpr
      have tail := (readA is).mp src
      have both : a ≤ b → s+p ≤ q+r → Run Model b s js :=
        fun ab adv => ih ma mb ab rle sle al bl ve.2 vd.2 (dom_shift dom.2 adv) tail
      have first := dom.1
      have wt : i-p ≤ j-q := by omega
      rcases stepA with ⟨lx,ea,er⟩ | ⟨pa,er⟩ <;>
        rcases stepB with ⟨ly,eb,es⟩ | ⟨pb,es⟩
      · have := bit_mono wt
        exact both (by grind only) (by omega)
      · have strict : x < y := by
          by_cases eq : x = y
          · subst y; exact False.elim (pred_not_limit pb lx)
          · grind only
        subst s
        exact ih (E := i::is) mx mb (pb.2.2 x mx strict) pk sle ax bl ve vd.2 (dom_tail dom vd.2) src
      · have strict : x < y := by
          by_cases eq : x = y
          · subst y; exact False.elim (pred_not_limit pa ly)
          · grind only
        have mesh := (ay.finer (show l-q ≤ j-q by omega)).sub
          (ax.finer (show k-p ≤ j-q by omega))
        have := mesh.minimal (by grind only)
        exact both (by grind only) (by omega)
      · exact both (pb.2.2 a ma (by grind only)) (by omega)


private theorem fine_head {k i : Nat} {is : List Nat} (valid : Valid 0 (i::is))
    (h : value (i::is) ≤ bit k) (ne : is ≠ []) : Valid (k+1) (i::is) := by
  refine ⟨?_,valid.2⟩
  cases is with
  | nil => contradiction
  | cons a as =>
    have := value_nonneg as
    have := bit_pos a
    rw [value,value] at h
    by_cases lt : k < i
    · exact lt
    · have := bit_mono (show i ≤ k by omega)
      grind only

/-- Section 2, nested rows. The upper bounds may be attained. -/
theorem nested {x y : Rat} {k l : Nat} {E D : List Nat}
    (mx : Model x) (my : Model y) (xy : x ≤ y)
    (ax : OnMesh x k) (ay : OnMesh y l)
    (ve : Valid 0 E) (vd : Valid 0 D)
    (be : value E ≤ bit k) (bd : value D ≤ bit l)
    (dom : Dom 0 0 E D) (src : Accept Model x E) : Accept Model y D := by
  cases D with
  | nil => exact True.intro
  | cons j js =>
    by_cases empty : js = []
    · exact Or.inl empty
    cases E with
    | nil => exact False.elim dom
    | cons i is =>
      have ne : is ≠ [] := by
        intro h
        subst is
        cases js with
        | nil => exact empty rfl
        | cons => exact dom.2
      exact nestedRun (p := 0) (q := 0) (k := k) (l := l) mx my xy
        (Nat.zero_le _) (Nat.zero_le _) ax ay (fine_head ve be ne)
        (fine_head vd bd empty) dom src

end Pilot.Digit
