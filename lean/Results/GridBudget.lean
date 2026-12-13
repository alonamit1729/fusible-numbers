import Results.GridCost
import Results.BitCost

/-! A verifier theorem in the bit-pass model, independent of the
optimizer's running time. Input size is signed magnitude (one extra
sign bit can be added) and binary denominator and budget. The list
argument is untrusted and may have any length.
-/
namespace ENX.Sharing.Grid
open ENX.Scan ENX.Binary
variable {a : Int} {q b n : Nat} {L : List Bool}

def inputSize (a : Int) (q b : Nat) := Flat.lengthIn a q + bits b
def maxGates (n : Nat) := 4*allowance n
def maxBits (n : Nat) := n+2*(maxGates n+1)*maxGates n
def maxReads (n : Nat) := n+2+maxGates n*(2*(maxGates n+1)+3)
def maxProbes (n : Nat) := maxGates n*(maxGates n+3)
def width (n : Nat) := 2*maxGates n + 2*n + 4

/-- Tariff. Reserve 16 units per adder/subtractor cell, 32 word passes
per field event, register probe and explicit instruction, and 64 square
word units for setup, computing the cubic caps, shifts and comparison.
The final adder and multiplier are reserved even on a rejection. -/
def price (W cells events : Nat) :=
  16*cells + 32*W*events + 64*W*W

def charge (a : Int) (q b : Nat) (t : Bill) :=
  let W := width (inputSize a q b)
  let w := finalWidth t.length b
  price W (t.cells+w+area w (Flat.lengthIn a q)) (t.reads+t.probes+t.length+1)

/-- The polynomial is left factored. Its degree is nine. -/
def polynomial (n : Nat) :=
  let W := width n
  price W (redBound n + W + n*W) (maxReads n+maxProbes n+maxGates n+1)

theorem cap_le (a : Int) (q b : Nat) : capIn a q ≤ maxGates (inputSize a q b) :=
  Nat.mul_le_mul_left _ (allowance_mono (Nat.le_add_right _ _))

theorem input_bounds (a : Int) (q b : Nat) :
    let n := inputSize a q b
    limit a q b ≤ maxBits n ∧ readCap a q b ≤ maxReads n ∧
    Flat.lengthIn a q + finalWidth (capIn a q) b < width n := by
  intro n
  have z : bits b ≤ n := Nat.le_add_left ..
  have u : capIn a q ≤ maxGates n := cap_le a q b
  have v : bits (capIn a q) ≤ maxGates n + 1 :=
    Nat.succ_le_succ (Nat.le_trans (Nat.log2_le_self _) u)
  refine ⟨Nat.add_le_add z (Nat.mul_le_mul (Nat.mul_le_mul_left _ v) u),
    Nat.add_le_add (by omega : bits b+2 ≤ n+2) (Nat.mul_le_mul u
      (by omega : 2*bits (capIn a q)+3 ≤ 2*(maxGates n+1)+3)),?_⟩
  unfold width finalWidth
  have : Flat.lengthIn a q ≤ n := Nat.le_add_right ..
  omega

theorem cost_bound {t : Bill} (g : Costs a q b t) :
    charge a q b t ≤ polynomial (inputSize a q b) := by
  let n := inputSize a q b
  have l : Flat.lengthIn a q ≤ n := Nat.le_add_right ..
  obtain ⟨r,p,c,m⟩ := g
  have s : t.length ≤ maxGates n := Nat.le_trans m (cap_le _ _ _)
  have v : t.probes ≤ maxProbes n := Nat.le_trans p (Nat.mul_le_mul s (by omega))
  obtain ⟨_,reads,sz⟩ := input_bounds a q b
  have w : Flat.lengthIn a q + finalWidth t.length b ≤ width n := by
    unfold finalWidth at *
    unfold n; omega
  have f := Nat.le_trans (area_le (finalWidth t.length b) (Flat.lengthIn a q))
    (Nat.mul_le_mul l w)
  have bnd := Nat.le_trans c (Flat.red_mono l)
  have y : finalWidth t.length b ≤ width n := by omega
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add bnd y) f))
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ
      (Nat.add_le_add (Nat.add_le_add (Nat.le_trans r reads) v) s)))) (Nat.le_refl _)

/-- Actual fields and sums for any prefix an untrusted parsed message
can reach, including attempts to fuse equal or illegal operands. -/
theorem gate_bits {p : Code × Nat} {P : Code} {V : List Nat} {i j : Nat}
    (e : parse a q b L = some p) (l : P.length ≤ p.1.length)
    (s : run p.1.length P = some V) (x : i ∈ V) (y : j ∈ V) :
    i+j+2^p.1.length < 2^width (inputSize a q b) := by
  have u := (parse_ok e).1
  have v := (input_bounds a q b).2.2
  unfold finalWidth at v
  exact Nat.lt_of_lt_of_le (sum_width l s x y) (Nat.pow_le_pow_right (by decide) (by omega))

theorem cross_bits {p : Code × Nat} {z : Nat} {V : List Nat}
    (e : parse a q b L = some p) (s : run p.1.length p.1 = some (z::V)) :
    let W := width (inputSize a q b)
    2*a.natAbs*2^p.1.length < 2^W ∧ q*(2*z+p.2*2^p.1.length) < 2^W := by
  intro W
  obtain ⟨u,_,d,_⟩ := parse_ok e
  have v := (input_bounds a q b).2.2
  have g := field (Nat.le_refl _) s (List.Mem.head _)
  obtain ⟨t,r⟩ := Flat.lengths a q
  unfold finalWidth at v
  have w : Flat.lengthIn a q + (2*p.1.length+bits b+2) ≤ W := by unfold W; omega
  have sz : 2*z+p.2*2^p.1.length < 2^(2*p.1.length+bits b+2) := by
    have h := Nat.mul_lt_mul_of_pos_right d (Nat.two_pow_pos p.1.length)
    rw [← Nat.pow_add] at h
    have h' := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide)
      (show bits b+p.1.length ≤ 2*p.1.length+bits b by omega))
    have g' := Nat.lt_of_lt_of_le g (Nat.pow_le_pow_right (by decide)
      (show 2*p.1.length ≤ 2*p.1.length+bits b by omega))
    rw [Nat.pow_add _ _ 2,show 2^2=4 by rfl]; omega
  refine ⟨?_,Nat.lt_of_lt_of_le (times_ok r sz).2 (Nat.pow_le_pow_right (by decide) w)⟩
  have h := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left t (by decide : 0<2))
    (Nat.two_pow_pos p.1.length)
  rw [← Nat.pow_succ',← Nat.pow_add] at h
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

/-- No upper bound on the size of an incoming witness is assumed.
The verifier inspects only a bounded prefix even if the suffix is junk. -/
theorem bounded_verifier (a : Int) (h : 0 < q) (b : Nat) :
    let n := inputSize a q b
    (Within (mkRat a q) b ↔ ∃ L, L.length ≤ maxBits n ∧ (meter a q b L).answer = true) ∧
    ∀ L, charge a q b (meter a q b L) ≤ polynomial n ∧
      ((meter a q b L).answer = true → L.length ≤ limit a q b ∧ Within (mkRat a q) b) := by
  intro n
  have sound (L : List Bool) (ok : (meter a q b L).answer = true) :
      L.length ≤ limit a q b ∧ Within (mkRat a q) b := by
    rw [(meter_ok a h b L).1] at ok
    unfold accept at ok
    cases e : parse a q b L with
    | none => simp [e] at ok
    | some p =>
      obtain ⟨l,_,_,_,g⟩ := parse_ok e
      rw [e] at ok
      refine ⟨by rw [g]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _,?_⟩
      exact (verify_iff a h b).mpr ⟨p,ok⟩
  refine ⟨⟨?_,?_⟩,fun L => ⟨cost_bound (meter_ok a h b L).2,sound L⟩⟩
  · intro v
    obtain ⟨L,r,g⟩ := (language a h b).mp v
    exact ⟨L,Nat.le_trans r (input_bounds a q b).1,by rwa [(meter_ok a h b L).1]⟩
  rintro ⟨L,_,e⟩
  exact (sound L e).2


/-- Truncating after one extra bit preserves both acceptance and rejection.
Keeping the extra bit matters when the prefix itself encodes a valid program. -/
theorem bounded_prefix (a : Int) (h : 0 < q) (b : Nat) (L : List Bool) :
    (meter a q b (L.take (limit a q b+1))).answer = (meter a q b L).answer := by
  by_cases l : L.length ≤ limit a q b
  · rw [List.take_of_length_le (by omega)]
  have reject (T : List Bool) (t : limit a q b < T.length) :
      (meter a q b T).answer = false := by
    cases e : (meter a q b T).answer with
    | false => rfl
    | true =>
      have := (((bounded_verifier a h b).2 T).2 e).1
      omega
  rw [reject L (by omega),reject _ (by rw [List.length_take]; omega)]

end ENX.Sharing.Grid
