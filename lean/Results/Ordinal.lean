import Results.Cursor

/-! A concrete presentation of the ordinal power in Section 12.
The exponents, in increasing order, are a new bottom element
and the fusible points strictly below x. Finite coefficients are
stored directly. A term stores coefficient n+1 at exponent a.
Only terms with strictly decreasing exponents are valid. -/
namespace ENX.Cuts
open Pilot.Digit

inductive Code where
  | fin (n : Nat)
  | term (a : Rat) (n : Nat) (u : Code)

namespace Code

def Fits (x : Rat) : Code → Prop
  | fin _ => True
  | term a _ u => Model a ∧ a < x ∧ Fits a u

def Less : Code → Code → Prop
  | fin i, fin j => i < j
  | fin _, term .. => True
  | term .., fin _ => False
  | term a i u, term b j v =>
    a < b ∨ a = b ∧ (i < j ∨ i = j ∧ Less u v)

def plus : Code → Code → Code
  | fin i, fin j => fin (i+j)
  | fin _, term b j v => term b j v
  | term a i u, v =>
    match v with
    | fin _ => term a i (plus u v)
    | term b j w =>
      if a < b then v else if a = b then term a (i+1+j) w else term a i (plus u v)

variable {x a : Rat} {p u v : Code}

theorem plus_fits (h : Fits x p) (f : Fits x u) : Fits x (plus p u) := by
  induction p generalizing x u with
  | fin i => cases u <;> exact f
  | term a i p ih =>
    obtain ⟨ma,ax,hp⟩ := h
    cases u with
    | fin j => exact ⟨ma,ax,ih hp True.intro⟩
    | term b j v =>
      rw [plus]
      split
      next => exact f
      next le =>
        split
        next e => subst b; exact f
        next ne => exact ⟨ma,ax,ih hp (show Fits a (.term b j v) from
          ⟨f.1,by grind only,f.2.2⟩)⟩

theorem translate (p u v : Code) : Less (plus p u) (plus p v) ↔ Less u v := by
  induction p generalizing u v with
  | fin i => cases u <;> cases v <;> simp [plus,Less]
  | term a i p ih =>
    have same (c d : Code) :
        Less (.term a i (plus p c)) (.term a i (plus p d)) ↔ Less c d := by
      simp [Less,Rat.lt_irrefl,ih]
    cases u <;> cases v <;> simp only [plus] <;>
      repeat' first | apply same | split
    all_goals simp only [Less] <;> grind


theorem above (p u : Code) : ¬ Less (plus p u) p := by
  induction p generalizing u with
  | fin i => cases u <;> simp [Less,plus]
  | term a i p ih =>
    cases u <;> simp only [plus] <;> (repeat' split)
    all_goals simp only [Less] <;> grind

theorem difference (h : Fits x p) (f : Fits x v) (ge : ¬ Less v p) :
    ∃ u, Fits x u ∧ plus p u = v := by
  induction p generalizing x v with
  | fin i =>
    cases v with
    | fin j =>
      change ¬ j < i at ge
      exact ⟨.fin (j-i),True.intro,congrArg fin (Nat.add_sub_of_le (by omega))⟩
    | term => exact ⟨_,f,rfl⟩
  | term a i p ih =>
    obtain ⟨ma,ax,hp⟩ := h
    cases v with
    | fin => exact False.elim (ge True.intro)
    | term b j v =>
      rw [Less] at ge
      by_cases lt : a < b
      · exact ⟨_,f,by rw [plus,ite_eq_left lt]⟩
      have e : a = b := by grind only
      subst b
      obtain ⟨_,_,fv⟩ := f
      by_cases eq : i = j
      · subst j
        obtain ⟨u,fu,eu⟩ := ih hp fv (by grind)
        cases u with
        | fin l => exact ⟨.fin l,True.intro,by rw [plus,eu]⟩
        | term c l z =>
          have ca := fu.2.1
          exact ⟨.term c l z,⟨fu.1,by grind only,fu.2.2⟩,by
            rw [plus,ite_eq_right (by grind only : ¬ a < c),
              ite_eq_right (by grind only : a ≠ c),eu]⟩
      · exact ⟨.term a (j-(i+1)) v,⟨ma,ax,fv⟩,by
          rw [plus,ite_eq_right lt,ite_eq_left rfl,
            Nat.add_sub_of_le (show i+1 ≤ j by grind)]⟩

theorem trichotomy (u v : Code) : Less u v ∨ u = v ∨ Less v u := by
  induction u generalizing v with
  | fin => cases v <;> simp [Less] <;> omega
  | term a i u ih =>
    cases v with
    | fin => exact Or.inr (.inr True.intro)
    | term b j v =>
      have := ih v
      simp only [Less]
      grind only

theorem irrefl (u : Code) : ¬ Less u u := by
  induction u <;> simp_all [Less,Rat.lt_irrefl]

end Code


open Code

/-- A chart enumerates exactly the indicated final segment in order. -/
structure Chart (x l : Rat) (f : Code → Rat) : Prop where
  valid : ∀ u, Fits x u → Model (f u) ∧ l ≤ f u ∧ f u < x+1
  onto : ∀ z, Model z → l ≤ z → z < x+1 → ∃ u, Fits x u ∧ f u = z
  cmp : ∀ u v, Fits x u → Fits x v → (f u < f v ↔ Less u v)

variable {x l : Rat} {f : Code → Rat}

theorem Chart.tail (h : Chart x 0 f) (ml : Model l) (lt : l < x+1) :
    ∃ g, Chart x l g := by
  obtain ⟨p,hp,ep⟩ := h.onto l ml (nonneg ml) lt
  refine ⟨fun u => f (plus p u),?_,?_,?_⟩
  · intro u hu
    have fu := plus_fits hp hu
    have b := h.valid _ fu
    have r := (not_congr (h.cmp _ _ fu hp)).mpr (above p u)
    exact ⟨b.1,by grind only,b.2.2⟩
  · intro z mz lo hi
    obtain ⟨v,hv,ev⟩ := h.onto z mz (nonneg mz) hi
    obtain ⟨u,hu,eu⟩ := difference hp hv ((not_congr (h.cmp _ _ hv hp)).mp (by grind only))
    exact ⟨u,hu,by rw [eu,ev]⟩
  · exact fun u v hu hv => (h.cmp _ _ (plus_fits hp hu) (plus_fits hp hv)).trans
      (translate p u v)

noncomputable def block (a : Rat) (ma : Model a) (j : Nat) : Cell :=
  ⟨a,exponent a,exponent a+1+j,gap_exp ma,by omega⟩

def inject (B : Cell) (z : Rat) := (B.fixed + z + 1)/2

theorem inject_spec (B : Cell) {z : Rat} (lo : B.cap-bit B.d ≤ z) (hi : z < B.cap) :
    B.Contains (inject B z) ∧ B.child (inject B z) = z := by
  have eq : B.child (inject B z) = z := by unfold inject Cell.child; grind only
  have u := B.formula (inject B z)
  have t := bit_twice B.d
  unfold Cell.Contains Cell.left Cell.edge
  exact ⟨by grind only,eq⟩

def Piece (B : Cell) (g : Code → Rat) : Prop :=
  (∀ u, Fits B.base u → Model (g u) ∧ B.Contains (g u)) ∧
  (∀ z, Model z → B.Contains z → ∃ u, Fits B.base u ∧ g u = z) ∧
  ∀ u v, Fits B.base u → Fits B.base v → (g u < g v ↔ Less u v)

theorem piece_exists (B : Cell) (h : Chart B.base 0 f) : ∃ g, Piece B g := by
  have ml := one_bit_below B.base_mem
    (B.g.2.finer (show B.k ≤ B.d by have := B.kd; omega))
  obtain ⟨g,c⟩ := h.tail ml (by have := bit_pos B.d; grind only)
  refine ⟨fun u => inject B (g u),?_,?_,?_⟩
  · intro u hu
    obtain ⟨m,lo,hi⟩ := c.valid _ hu
    obtain ⟨i,e⟩ := inject_spec B lo hi
    exact ⟨(B.affine i).mpr (e.symm ▸ m),i⟩
  · intro z mz hz
    obtain ⟨lo,hi⟩ := B.range hz
    obtain ⟨u,hv,eq⟩ := c.onto _ ((B.affine hz).mp mz) lo hi
    refine ⟨u,hv,?_⟩
    dsimp only
    rw [eq]
    unfold inject Cell.child
    grind only
  · intro u v hu hv
    rw [← c.cmp u v hu hv]
    unfold inject
    grind only

theorem piece_order {a b : Rat} {ma : Model a} {mb : Model b} {i j : Nat}
    {z t : Rat} (h : (block a ma i).Contains z) (g : (block b mb j).Contains t)
    (lt : a < b ∨ a = b ∧ i < j) : z < t := by
  rcases lt with lt|⟨rfl,lt⟩
  · have top := ((block a ma i).bounds h).2
    have bot := ((block b mb j).bounds g).1
    have := (gap_exp ma).1.le mb lt
    simp only [block,Cell.top] at top bot
    grind only
  · have := bit_mono (show exponent a+1+i+1 ≤ exponent a+1+j by omega)
    simp only [block,Cell.Contains,Cell.left,Cell.edge,Cell.top] at h g
    grind only


def join (p : Rat → Nat → Code → Rat) : Code → Rat
  | fin n => 1-bit n
  | term a j u => p a j u

theorem identify (B : Cell) :
    B = block B.base B.base_mem (B.d-(B.k+1)) := by
  have ek := B.g.unique (gap_exp B.base_mem)
  have kd := B.kd
  cases B
  simp only [block,Cell.mk.injEq] at *
  grind

theorem assemble (mx : Model x) (p : Rat → Nat → Code → Rat)
    (pieces : ∀ a (ma : Model a), a < x → ∀ j, Piece (block a ma j) (p a j)) :
    Chart x 0 (join p) := by
  have get {a : Rat} {j : Nat} {u : Code} (h : Fits x (.term a j u)) :
      Model (p a j u) ∧ (block a h.1 j).Contains (p a j u) :=
    (pieces a h.1 h.2.1 j).1 u h.2.2
  have mono (u v : Code) (hu : Fits x u) (hv : Fits x v) (lt : Less u v) :
      join p u < join p v := by
    cases u <;> cases v <;> simp only [Less,join] at lt ⊢
    case fin.fin => have := bit_lt lt; grind only
    case fin.term i a j v =>
      have := (block a hv.1 j).large (get hv).2
      have := bit_pos i
      grind only
    case term.term a i u b j v =>
      rcases lt with lt | ⟨rfl,lt|⟨rfl,lt⟩⟩
      · exact piece_order (get hu).2 (get hv).2 (.inl lt)
      · exact piece_order (get hu).2 (get hv).2 (.inr ⟨rfl,lt⟩)
      · exact ((pieces a hu.1 hu.2.1 i).2.2 u v hu.2.2 hv.2.2).mpr lt
  constructor
  · intro u h
    cases u with
    | fin i =>
      have b : 1-bit i < 1 := by have := bit_pos i; grind only
      have m := (first_unit b).mpr ⟨_,rfl⟩
      exact ⟨m,nonneg m,show 1-bit i < x+1 by have := nonneg mx; grind only⟩
    | term a j u =>
      obtain ⟨m,hz⟩ := get h
      have top := ((block a h.1 j).bounds hz).2
      have := (gap_exp h.1).1.le mx h.2.1
      simp only [block,Cell.top] at top
      exact ⟨m,nonneg m,show p a j u < x+1 by grind only⟩
  · intro z mz _ hi
    by_cases low : z < 1
    · obtain ⟨d,e⟩ := (first_unit low).mp mz
      exact ⟨.fin d,True.intro,e.symm⟩
    obtain ⟨B,h⟩ := Cell.exists_cell (Rat.not_lt.mp low)
    have bx : B.base < x := by have := (B.bounds h).1; grind only
    let j := B.d-(B.k+1)
    have piece : Piece B (p B.base j) := by
      have u := pieces B.base B.base_mem bx j
      exact (identify B).symm ▸ u
    obtain ⟨u,hu,e⟩ := piece.2.1 z mz h
    exact ⟨.term B.base j u,⟨B.base_mem,bx,hu⟩,e⟩
  · intro u v hu hv
    refine ⟨fun lt => ?_,mono u v hu hv⟩
    rcases trichotomy u v with l|rfl|g
    · exact l
    · exact False.elim (Rat.lt_irrefl lt)
    · have := mono v u hv hu g
      grind only

theorem charts (x : Rat) (mx : Model x) : ∃ f, Chart x 0 f := by
  classical
  apply Classical.byContradiction
  intro fail
  obtain ⟨y,my,bad,minimal⟩ := modelOrdered (fun z => ¬ ∃ f, Chart z 0 f) ⟨x,mx,fail⟩
  have family (a : Rat) (j : Nat) :
      ∃ g, ∀ ma : Model a, a < y → Piece (block a ma j) g := by
    by_cases h : Model a ∧ a < y
    · have ex : ∃ f, Chart a 0 f := by
        apply Classical.byContradiction
        intro no
        have := minimal a h.1 no
        have := h.2
        grind only
      obtain ⟨f,hf⟩ := ex
      obtain ⟨g,hg⟩ := piece_exists (block a h.1 j) hf
      exact ⟨g,fun _ _ => hg⟩
    · exact ⟨fun _ => 0,fun ma lt => False.elim (h ⟨ma,lt⟩)⟩
  let p := fun a j => (family a j).choose
  exact bad ⟨_,assemble my p (fun a ma lt j => (family a j).choose_spec ma lt)⟩


/-- The public version uses only actual finite trees in the alphabet. -/
def Valid (x : Rat) : Code → Prop
  | fin _ => True
  | term a _ u => F a ∧ a < x ∧ Valid a u

theorem valid_iff (x : Rat) (u : Code) : Valid x u ↔ Fits x u := by
  induction u generalizing x with
  | fin => exact Iff.rfl
  | term a _ u ih => rw [Valid,Fits,← Scan.model_tree,ih]

theorem injective_on (h : Chart x l f) {u v : Code} (hu : Fits x u) (hv : Fits x v)
    (e : f u = f v) : u = v := by
  rcases trichotomy u v with a|a|a
  · have := (h.cmp _ _ hu hv).mpr a
    grind only
  · exact a
  · have := (h.cmp _ _ hv hu).mpr a
    grind only

/-- An explicit order-type statement. Each term corresponds to a positive
multiplicity of one exponent in the CNF, with the extra least exponent
encoded by the final natural. The theorem permits any fusible left cutoff. -/
theorem final_segment (x l : Rat) (fx : F x) (fl : F l) (lt : l < x+1) :
    ∃ f : Code → Rat,
      (∀ u, Valid x u → F (f u) ∧ l ≤ f u ∧ f u < x+1) ∧
      (∀ z, F z → l ≤ z → z < x+1 → ∃ u, Valid x u ∧ f u = z) ∧
      (∀ u v, Valid x u → Valid x v → f u = f v → u = v) ∧
      (∀ u v, Valid x u → Valid x v → (f u < f v ↔ Less u v)) := by
  obtain ⟨_,h⟩ := charts x ((Scan.model_tree _).mpr fx)
  obtain ⟨g,c⟩ := h.tail ((Scan.model_tree _).mpr fl) lt
  simp only [valid_iff,← Scan.model_tree]
  exact ⟨g,c.valid,c.onto,fun _ _ hu hv => injective_on c hu hv,c.cmp⟩

/-- Put a new least point before the cut. Its code is finite zero.
The other finite codes shift one place and infinite codes stay fixed. -/
def Before : Option Rat → Option Rat → Prop
  | none, some _ => True
  | some a, some b => a < b
  | _, _ => False

def InCut (x : Rat) : Option Rat → Prop
  | none => True
  | some a => F a ∧ a < x

def extend (f : Code → Rat) : Code → Option Rat
  | fin 0 => none
  | fin (n+1) => some (f (.fin n))
  | term a j u => some (f (.term a j u))

theorem peel (u : Code) (h : Fits x u) :
    u = .fin 0 ∨ ∃ v, Fits x v ∧ u = plus (.fin 1) v := by
  cases u with
  | fin n =>
    cases n with
    | zero => exact .inl rfl
    | succ n => exact .inr ⟨.fin n,True.intro,by simp [plus,Nat.add_comm]⟩
  | term => exact .inr ⟨_,h,rfl⟩

theorem extend_shift (f : Code → Rat) (u : Code) :
    extend f (plus (.fin 1) u) = some (f u) := by
  cases u <;> simp [plus,Nat.add_comm,extend]

theorem positive_code (v : Code) : Less (.fin 0) (plus (.fin 1) v) ∧
    ¬ Less (plus (.fin 1) v) (.fin 0) := by
  cases v <;> simp [plus,Less] <;> omega

/-- 1 + o(x+1) is order-isomorphic to the finite Cantor sums with
exponents from 1 + o(x). The extra least point is literally none. -/
theorem exact_cut (x : Rat) (fx : F x) :
    ∃ g : Code → Option Rat,
      (∀ u, Valid x u → InCut (x+1) (g u)) ∧
      (∀ z, InCut (x+1) z → ∃ u, Valid x u ∧ g u = z) ∧
      (∀ u v, Valid x u → Valid x v → g u = g v → u = v) ∧
      (∀ u v, Valid x u → Valid x v → (Before (g u) (g v) ↔ Less u v)) := by
  obtain ⟨f,h⟩ := charts x ((Scan.model_tree _).mpr fx)
  simp only [valid_iff]
  refine ⟨extend f,?_,?_,?_,?_⟩
  · intro u hu
    rcases peel u hu with rfl|⟨v,hv,rfl⟩
    · exact True.intro
    rw [extend_shift,InCut]
    exact ⟨(Scan.model_tree _).mp (h.valid _ hv).1,(h.valid _ hv).2.2⟩
  · intro z hz
    cases z with
    | none => exact ⟨.fin 0,True.intro,rfl⟩
    | some z =>
      have mz := (Scan.model_tree _).mpr hz.1
      obtain ⟨u,hu,e⟩ := h.onto _ mz (nonneg mz) hz.2
      exact ⟨_,plus_fits (show Fits x (.fin 1) from True.intro) hu,by rw [extend_shift,e]⟩
  · intro u v hu hv
    rcases peel u hu with rfl|⟨a,ha,rfl⟩ <;> rcases peel v hv with rfl|⟨b,hb,rfl⟩
    · exact fun _ => rfl
    · rw [extend_shift]; intro e; cases e
    · rw [extend_shift]; intro e; cases e
    · rw [extend_shift,extend_shift,Option.some.injEq]
      exact fun e => congrArg (plus (.fin 1)) (injective_on h ha hb e)
  · intro u v hu hv
    rcases peel u hu with rfl|⟨a,ha,rfl⟩ <;> rcases peel v hv with rfl|⟨b,hb,rfl⟩
    · simp [extend,Before,Less]
    · rw [extend_shift]; exact iff_of_true True.intro (positive_code _).1
    · rw [extend_shift]; exact iff_of_false id (positive_code _).2
    · rw [extend_shift,extend_shift,Before,translate]
      exact h.cmp a b ha hb

end ENX.Cuts

