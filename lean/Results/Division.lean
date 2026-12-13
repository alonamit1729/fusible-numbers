import Results.Bounds
/-! A bounded integer implementation of the scanner's bit decisions.
The two comparisons differ at exact halves. The strict stream keeps
the nonterminating expansion, even for an integral query. -/
namespace ENX.Scan
open Pilot.Digit

def takeBit (s : Bool) (q d : Nat) : Bool :=
  if s then decide (q < 2*d) else decide (q ≤ 2*d)

def residue (s : Bool) (q d : Nat) :=
  if takeBit s q d then 2*d-q else 2*d

variable {s : Bool} {q d k n : Nat} {t : Rat} {r : R}

theorem residue_le (s : Bool) (hd : d ≤ q) : residue s q d ≤ q := by
  cases s <;> simp [residue,takeBit] <;> split <;> omega

def Scaled (t : Rat) (q d k : Nat) (r : R) :=
  (r.x-t)*(q:Rat) = (d:Rat)*bit k

theorem frac (t : Rat) (p : 0 ≤ t) :
    t*(t.den:Rat) = (t.num.toNat:Rat) := by
  have e := Rat.num_divInt_den t
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at e
  conv => lhs; lhs; rw [← e]
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr t.den_pos)),
    ← Rat.intCast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr p)]

def seed (t : Rat) (n : Nat) := (n+1)*t.den - t.num.toNat

theorem seed_ok (lo : (n:Rat) ≤ t) (hi : t ≤ (n:Rat)+1) :
    seed t n ≤ t.den ∧ Scaled t t.den (seed t n) 0 (R.whole (n+1)) := by
  have p := Rat.le_trans Rat.natCast_nonneg lo
  have v := frac t p
  have u := Rat.mul_le_mul_of_nonneg_right lo (Rat.natCast_nonneg (a:=t.den))
  have w := Rat.mul_le_mul_of_nonneg_right hi (Rat.natCast_nonneg (a:=t.den))
  rw [v,← Rat.natCast_mul,Rat.natCast_le_natCast] at u
  rw [v,← show ((n+1:Nat):Rat) = (n:Rat)+1 by simp,← Rat.natCast_mul,Rat.natCast_le_natCast] at w
  have e : seed t n + t.num.toNat = (n+1)*t.den := Nat.sub_add_cancel w
  constructor
  · rw [Nat.succ_mul] at e; omega
  · have z := congrArg (fun a : Nat => (a:Rat)) e
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at z
    rw [Scaled,(whole_ok _).2.1,bit,Rat.natCast_add,Rat.natCast_ofNat]
    grind

theorem Scaled.test (h : Scaled t q d k r) (p : 0 < q) (s : Bool) :
    takeBit s q d = true ↔ meets s t (r.x-bit (k+1)) := by
  have u := bit_pos (k+1)
  have v := Rat.natCast_pos.mpr p
  unfold Scaled at h
  rw [← bit_twice k] at h
  cases s
  · simp only [takeBit,meets,Bool.false_eq_true,ite_false,decide_eq_true_eq]
    rw [← Rat.natCast_le_natCast,Rat.natCast_mul,Rat.natCast_ofNat]
    have a : (q:Rat) ≤ 2*d ↔ (q:Rat)*bit (k+1) ≤ (2*d)*bit (k+1) :=
      ⟨fun e => Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt u),
       fun e => Rat.le_of_mul_le_mul_right e u⟩
    rw [a]
    constructor
    · intro e
      apply Rat.le_of_mul_le_mul_right _ v
      grind
    · intro e
      have := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt v)
      grind
  · simp only [takeBit,meets,ite_true,decide_eq_true_eq]
    rw [← Rat.natCast_lt_natCast,Rat.natCast_mul,Rat.natCast_ofNat,
      ← Rat.mul_lt_mul_right u,← Rat.mul_lt_mul_right v (a:=t)]
    grind


structure Pack where
  recd : R
  rem : Nat
  num : Nat

def tick (s : Bool) (q : Nat) (a : Pack) (j : Nat) : Pack :=
  let d := residue s q a.rem
  let stay : Pack := ⟨a.recd,d,2*a.num⟩
  if takeBit s q a.rem then
    match append a.recd.top a.recd j with
    | none => stay
    | some b => ⟨b,d,2*a.num-1⟩
  else stay

def divide (s : Bool) (q n d : Nat) : Nat → Pack
  | 0 => ⟨R.whole (n+1),d,n+1⟩
  | k+1 => tick s q (divide s q n d k) (k+1)

structure Match (t : Rat) (q k : Nat) (a : Pack) (r : R) : Prop where
  eq : a.recd = r
  size : a.rem ≤ q
  value : r.x = (a.num:Rat)*bit k
  live : r.state ≠ none → Scaled t q a.rem k r

theorem Match.next {a : Pack} (h : Match t q k a r) (p : 0 < q)
    (w : Window s t k r) :
    Match t q (k+1) (tick s q a (k+1)) (step s t r (k+1)) := by
  have eq := h.value
  rw [← bit_twice k] at eq
  have db : r.x = ((2*a.num:Nat):Rat)*bit (k+1) := by
    rw [Rat.natCast_mul,Rat.natCast_ofNat]; grind
  have bound := residue_le s h.size
  unfold tick step
  rw [h.eq]
  dsimp only
  by_cases ex : r.state = none
  · have l : append r.top r (k+1) = none := by cases r.top <;> simp [append,ex]
    simp only [l,Option.getD_none,ite_self]
    exact ⟨rfl,bound,db,fun ne => False.elim (ne ex)⟩
  have sc := h.live ex
  have test := sc.test p s
  unfold Scaled at sc
  rw [← bit_twice k] at sc
  by_cases e : takeBit s q a.rem = true
  · obtain ⟨b,l,⟨_,_,bx⟩,_⟩ := append_ok _ _ _ w.good w.pos (Nat.le_refl _) (Nat.lt_succ_of_le w.last) ex
    have hd : q ≤ 2*a.rem := by cases s <;> simp [takeBit] at e <;> omega
    have pos := (w.good.info w.pos).pos
    have nz : a.num ≠ 0 := by intro z; rw [z] at eq; simp at eq; grind only
    have en := congrArg (fun i : Nat => (i:Rat)) (Nat.sub_add_cancel (show 1 ≤ 2*a.num by omega))
    have ed := congrArg (fun i : Nat => (i:Rat)) (Nat.sub_add_cancel hd)
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at en ed
    rw [ite_eq_left e,l,ite_eq_left (test.mp e)]
    refine ⟨rfl,bound,?_,?_⟩
    · change b.x = _
      rw [bx]
      grind
    · intro _
      change (b.x-t)*(q:Rat) = ((residue s q a.rem:Nat):Rat)*bit (k+1)
      rw [bx,residue,ite_eq_left e]
      grind
  · rw [ite_eq_right e,ite_eq_right (mt test.mpr e)]
    refine ⟨rfl,bound,db,?_⟩
    intro _
    change (r.x-t)*(q:Rat) = ((residue s q a.rem:Nat):Rat)*bit (k+1)
    rw [residue,ite_eq_right e,Rat.natCast_mul,Rat.natCast_ofNat]
    grind

theorem divide_ok (lo : ¬ meets s t (n:Rat)) (hi : meets s t ((n:Rat)+1)) (k : Nat) :
    Match t t.den k (divide s t.den n (seed t n) k) (scan s t n k) := by
  induction k with
  | zero =>
    have l : (n:Rat) ≤ t := by cases s <;> simp [meets] at lo <;> grind only
    have u : t ≤ (n:Rat)+1 := by cases s <;> simp [meets] at hi <;> grind only
    obtain ⟨b,g⟩ := seed_ok l u
    exact ⟨rfl,b,by simp only [scan,divide,(whole_ok _).2.1,bit,Rat.mul_one],fun _ => g⟩
  | succ k ih => exact ih.next t.den_pos (scan_ok lo hi k).1


theorem num_le (s : Bool) (q n d k : Nat) :
    (divide s q n d k).num ≤ (n+1)*2^k := by
  induction k with
  | zero => simp [divide]
  | succ k ih =>
    have h : (n+1)*2^(k+1) = (n+1)*2^k*2 := by rw [Nat.pow_succ,Nat.mul_assoc]
    rw [divide,h]
    simp only [tick]
    split
    · split <;> simp only <;> omega
    · simp only; omega

theorem num_bits (s : Bool) (q n d k : Nat) (nk : n < k) :
    (divide s q n d k).num < 2^(2*k) := by
  have e : 2^(2*k) = (2:Nat)^k*2^k := by rw [Nat.two_mul,Nat.pow_add]
  rw [e]
  exact Nat.lt_of_le_of_lt (num_le ..)
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt nk Nat.lt_two_pow_self) (Nat.two_pow_pos _))

def output (p : Pack) (k : Nat) : Rat := mkRat p.num (2^k)

theorem Match.out {a : Pack} (h : Match t q k a r) : output a k = r.x := by
  rw [output,← cast_bit,Rat.intCast_natCast,h.value]

def binaryGrid (t : Rat) (k : Nat) : Rat :=
  if t < 0 then 0 else
    let n := t.floor.toNat
    if t = (n:Rat) ∨ k ≤ n then t else output (divide false t.den n (seed t n) k) k

theorem binaryGrid_eq (t : Rat) (k : Nat) : binaryGrid t k = weakGrid t k := by
  unfold binaryGrid weakGrid
  split
  · rfl
  next h =>
    dsimp only
    split
    · rfl
    next g =>
      obtain ⟨l,u⟩ := unit_floor (Rat.not_lt.mp h)
      exact (divide_ok (s:=false) (t:=t) (n:=t.floor.toNat)
        (show ¬ t ≤ _ by grind only) (Rat.le_of_lt u) k).out

def binaryMember (t : Rat) : Bool :=
  decide (t.den = 2^t.den.log2) && decide (binaryGrid t t.den.log2 = t)

theorem binaryMember_iff (t : Rat) : binaryMember t = true ↔ ENX.F t := by
  rw [binaryMember,binaryGrid_eq,← member_iff]
  rfl

def current (s : Bool) (t : Rat) (k : Nat) :=
  divide s t.den t.floor.toNat (seed t t.floor.toNat) k

theorem strictMatch (p : 0 ≤ t) (k : Nat) :
    Match t t.den k (current true t k) (scan true t t.floor.toNat k) :=
  divide_ok (s:=true) (t:=t) (n:=t.floor.toNat) (Rat.not_lt.mpr (unit_floor p).1) (unit_floor p).2 k

theorem strict_stop (p : 0 ≤ t) (k : Nat) :
    (current true t k).recd.state = none ↔ (strict t).den.log2 ≤ k := by
  rw [(strictMatch p k).eq]
  exact (strict_budget p).2 k

theorem strict_out (p : 0 ≤ t) (k : Nat) (h : (current true t k).recd.state = none) :
    output (current true t k) k = strict t := by
  have m := strictMatch p k
  rw [m.out]
  rw [m.eq] at h
  have w := (scan_ok (s:=true) (t:=t) (n:=t.floor.toNat)
    (Rat.not_lt.mpr (unit_floor p).1) (unit_floor p).2 k).1
  exact (w.exhausted h).unique (strict_ok _)


/-- The equality proof and termination measure are erased. Only the
pack, denominator and next place are needed in the loop. -/
def produce (t : Rat) (p : 0 ≤ t) (k : Nat) (a : Pack) (e : a = current true t k) :
    {z : Rat // z = strict t} :=
  if h : a.recd.state = none then
    ⟨output a k,by subst a; exact strict_out p k h⟩
  else produce t p (k+1) (tick true t.den a (k+1)) (by subst a; rfl)
termination_by depth t p - k
decreasing_by
  rw [depth_eq p (strict_ok _)]
  rw [e,strict_stop p] at h
  omega

def binaryStrict (t : Rat) : Rat :=
  if p : 0 ≤ t then (produce t p 0 (current true t 0) rfl).val else 0

theorem binaryStrict_eq (t : Rat) : binaryStrict t = strict t := by
  unfold binaryStrict
  split
  next p => exact (produce t p 0 (current true t 0) rfl).property
  next p => rw [strict,dite_eq_right p]

def binaryWeak (t : Rat) : Rat :=
  if t.den = 2^t.den.log2 then binaryGrid t t.den.log2 else binaryStrict t

theorem binaryWeak_eq (t : Rat) : binaryWeak t = weak t := by
  rw [binaryWeak,binaryStrict_eq,binaryGrid_eq,weak]

/-- Register bounds even at intermediate positions smaller than the
initial integer endpoint. The strict output denominator sets the cap. -/
theorem registers (s : Bool) (t : Rat) (n k : Nat) (lo : ¬ meets s t (n:Rat))
    (hi : meets s t ((n:Rat)+1)) (small : n < k) :
    ∀ i, i ≤ k →
      let a := divide s t.den n (seed t n) i
      a.rem ≤ t.den ∧ a.num < 2^(2*k) ∧ a.recd.top ≤ k ∧ a.recd.last ≤ i := by
  intro i le a
  obtain ⟨w,u⟩ := scan_ok lo hi i
  have m := divide_ok lo hi i
  have e : a.recd = scan s t n i := m.eq
  rw [e]
  refine ⟨m.size,?_,Nat.le_trans u small,w.last⟩
  rw [Nat.two_mul,Nat.pow_add]
  exact Nat.lt_of_le_of_lt (num_le ..)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (n+1) (Nat.pow_le_pow_right (by decide) le))
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt small Nat.lt_two_pow_self)
        (Nat.two_pow_pos _)))
end ENX.Scan
