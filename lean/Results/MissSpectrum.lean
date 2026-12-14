import Results.PeakScan
import Results.ShortHeap
/-! Strict stopping depths. In each unit, the depths on rejected
inputs of a given precision form a complete interval. -/
namespace ENX.Scan
open Pilot Pilot.Digit
variable {x a : Rat} {n k d : Nat}

theorem gap_depth (g : Gap a k) (l : a ≤ x) (u : x < a+bit (k+1)) :
    strict x = a+bit (k+1) ∧ (strict x).den.log2 = k+1 := by
  have e := (strict_ok x).unique (show Best true x (a+bit (k+1)) from
    ⟨g.1.1,u,fun _ h v => g.1.le h (by change x < _ at v; grind only)⟩)
  have z := (strict_ok a).unique (show Best true a (a+bit (k+1)) from
    ⟨g.1.1,g.1.2.2.1,fun _ h v => g.1.le h v⟩)
  refine ⟨e,?_⟩
  rw [e,← z,answer_precision g.1.2.1,g.unique (gap_exp g.1.2.1)]

theorem bracket (l : (n:Rat) ≤ x) :
    ∃ a k, Gap a k ∧ (n:Rat) ≤ a ∧ a ≤ x ∧ x < a+bit (k+1) ∧
      (strict x).den.log2 = k+1 := by
  have ht := Rat.le_trans Rat.natCast_nonneg l
  have b := strict_ok x
  obtain ⟨lo,hi⟩ := unit_floor ht
  have gt : x < strict x := b.2.1
  have my := den_mesh (den_power (model_dyadic b.1))
  have v := (scan_ok (s:=true) (n:=x.floor.toNat) (t:=x) (Rat.not_lt.mpr lo) hi
    (strict x).den.log2).1
  obtain ⟨eq,e⟩ := v.strict b my
  have p := (v.good.info v.pos).pred e
  rw [eq] at p
  generalize strict x - bit (scan true x x.floor.toNat (strict x).den.log2).last = a at p
  have z := p.2.2 _ (integer_model n) (by grind only)
  have u : a ≤ x := by
    apply Rat.not_lt.mp
    intro h
    have := b.2.2 a p.1 h
    have := p.2.1
    grind only
  obtain ⟨k,g,r⟩ := (show Succ a (strict x) from ⟨b.1,p⟩).gap
  rw [r] at gt
  exact ⟨a,k,g,z,u,gt,(gap_depth g u gt).2⟩

theorem least_depth (l : (n:Rat) ≤ x) :
    exponent (n:Rat)+1 ≤ (strict x).den.log2 ∧
    ((strict x).den.log2 = exponent (n:Rat)+1 ↔ x < strict (n:Rat)) := by
  have g := gap_exp (integer_model n)
  have eq := (gap_depth g Rat.le_refl g.1.2.2.1).1
  rw [eq]
  obtain ⟨a,k,h,z,u,v,r⟩ := bracket l
  by_cases e : a = (n:Rat)
  · subst a
    have b := h.unique g
    rw [b] at v r
    exact ⟨Nat.le_of_eq r.symm,iff_of_true r v⟩
  · have lt : (n:Rat) < a := by grind only
    have c := g.tail h lt
    have := g.1.le h.1.2.1 lt
    exact ⟨by omega,iff_of_false (by omega) (by grind only)⟩

theorem miss_lt (l : (n:Rat) ≤ x) (m : OnMesh x k) (bad : ¬ ENX.F x) :
    (strict x).den.log2 < k := by
  obtain ⟨a,i,g,_,u,v,r⟩ := bracket l
  have ne : x ≠ a := by intro e; subst x; exact bad ((model_tree _).mp g.1.2.1)
  apply Nat.lt_of_not_le
  intro h
  have b := ((m.finer (show k ≤ i+1 by omega)).sub
    (g.2.finer (Nat.le_succ _))).minimal (by grind only)
  grind only

theorem chain_bounds (n i j : Nat) :
    (n:Rat) ≤ chain (n:Rat) i j ∧ chain (n:Rat) i j < (n:Rat)+1 := by
  have h : bit i ≤ 1 := bit_mono (Nat.zero_le _)
  have := bit_mono (Nat.le_add_right i j)
  have := bit_pos (i+j)
  unfold chain
  grind only

theorem depth_range (n d : Nat) :
    (∃ x : Rat, (n:Rat) ≤ x ∧ x < (n:Rat)+1 ∧ ENX.F x ∧ (strict x).den.log2 = d) ↔
      exponent (n:Rat)+1 ≤ d := by
  constructor
  · rintro ⟨x,h,_,_,rfl⟩; exact (least_depth h).1
  intro l
  let j := d-(exponent (n:Rat)+1)
  have g := (gap_exp (integer_model n)).chain_gap j
  obtain ⟨a,b⟩ := chain_bounds n (exponent (n:Rat)) j
  refine ⟨_,a,b,(model_tree _).mp g.1.2.1,?_⟩
  rw [(gap_depth g Rat.le_refl g.1.2.2.1).2]
  unfold j; omega

theorem miss_spectrum (n k d : Nat) :
    (∃ x : Rat, (n:Rat) ≤ x ∧ x < (n:Rat)+1 ∧ x.den = 2^k ∧
      ¬ ENX.F x ∧ (strict x).den.log2 = d) ↔
      exponent (n:Rat)+1 ≤ d ∧ d < k := by
  constructor
  · rintro ⟨x,l,_,m,bad,rfl⟩
    exact ⟨(least_depth l).1,miss_lt l (den_mesh m) bad⟩
  rintro ⟨l,u⟩
  let i := exponent (n:Rat)
  let j := d-(i+1)
  let a := chain (n:Rat) i j
  have e : i+j+1 = d := by unfold j i; omega
  have g : Gap a (i+j) := (gap_exp (integer_model n)).chain_gap j
  have z : (n:Rat) ≤ a := (chain_bounds n i j).1
  have v : a+bit (i+j+1) < (n:Rat)+1 := by
    unfold a; rw [← chain_add]; exact (chain_bounds n i (j+1)).2
  let x := a+bit k
  have p : a < x := by unfold x; have := bit_pos k; grind only
  have q : x < a+bit (i+j+1) := by unfold x; have := bit_lt (show i+j+1 < k by omega); grind only
  have m : OnMesh x k := (g.2.finer (by omega)).add (OnMesh.bit_self k)
  have den := den_power (show Dyadic x from ⟨k,m⟩)
  have r : x.den.log2 = k := by
    have t := precision_le m
    by_cases w : x.den.log2 = k
    · exact w
    have b := (((den_mesh den).finer (show x.den.log2 ≤ k-1 by omega)).sub
      (g.2.finer (by omega))).minimal (by grind only)
    have := bit_lt (show k-1 < k by omega)
    unfold x at b; grind only
  rw [r] at den
  refine ⟨x,Rat.le_trans z (Rat.le_of_lt p),by grind only,den,?_,
    (gap_depth g (Rat.le_of_lt p) q).2.trans e⟩
  intro f
  exact Rat.not_le.mpr q (g.1.le ((model_tree _).mpr f) p)

/-- Strict successor cannot preserve the reduced denominator of a
nonnegative dyadic. Its direction of change detects membership. -/
theorem denominator_test (p : 0 ≤ x) (h : Dyadic x) :
    (ENX.F x ↔ 2*x.den ≤ (strict x).den) ∧
    (¬ ENX.F x ↔ 2*(strict x).den ≤ x.den) := by
  have q := den_power h
  have r := den_power (model_dyadic (strict_ok x).1)
  have u := x.den_pos
  have v := (strict x).den_pos
  by_cases m : ENX.F x
  · have a := (model_tree _).mpr m
    have l := precision_le (gap_exp a).2
    have w := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ l)
    rw [Nat.pow_succ 2 x.den.log2,← q,Nat.succ_eq_add_one,← answer_precision a,← r] at w
    exact ⟨iff_of_true m (by omega),iff_of_false (by exact fun z => z m) (by omega)⟩
  · have b := miss_lt (n:=0) (by simpa using p) (den_mesh q) m
    have w := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt b)
    rw [Nat.pow_succ,← q,← r] at w
    exact ⟨iff_of_false m (by omega),iff_of_true m (by omega)⟩

theorem one_less (p : 0 ≤ x) (h : Dyadic x) :
    Flat.done (Flat.currentRow true x (x.den.log2-1)) = false ↔ ENX.F x := by
  rw [← Bool.not_eq_true,Flat.halt p]
  by_cases m : ENX.F x
  · have a := (model_tree _).mpr m
    have := precision_le (gap_exp a).2
    rw [answer_precision a]
    exact iff_of_true (by omega) m
  · have := miss_lt (n:=0) (by simpa using p) (den_mesh (den_power h)) m
    exact iff_of_false (by omega) m
end ENX.Scan
