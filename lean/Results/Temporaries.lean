import Results.MemoCost

/-! Word sizes in the dyadic search, including intermediate expressions
of Algorithm 3. The arithmetic slots use reduced rational results. -/
namespace ENX.Search
open Pilot Pilot.Digit Scan

/-- An overapproximation. Allow the arithmetic operations on arbitrary
registers at the same frame. Completed candidates, reset values and
accumulated minima are already included in Register. -/
inductive Scratch (q : Frame) : Rat → Prop where
  | stored : Register x q → Scratch q x
  | unit : Scratch q 1
  | half : Scratch q (1/2)
  | guard : Register x q → Scratch q (x-1/2)
  | double : Register x q → Scratch q (2*x)
  | diff : Register x q → Register y q → Scratch q (x-y)
  | difference : Register x q → Register y q → Scratch q (2*x-y)
  | arg : Register x q → Register y q → Scratch q (query x y)
  | pair : Register x q → Register y q → Scratch q (x+y)
  | sum : Register x q → Register y q → Scratch q (x+y+1)

theorem reset_step (r x : Rat) (a : Option Rat) (b : Rat) :
    Scratch (.second r x a b) (1/(b.den:Rat)) := by
  rw [show 1/(b.den:Rat) = b-reset b by unfold reset; grind only]
  exact .diff (by simp [Register]) (by simp [Register])

variable {q : Frame} {r t R : Rat} {k p : Nat}

theorem scratch_mesh (h : Reach R q) (m : OnMesh R k) (p0 : 0 ≤ R)
    (v : Scratch q t) :
    OnMesh t (k+1) ∧ -(4*(R+1)) ≤ t ∧ t ≤ 4*(R+1) := by
  have u := OnMesh.one (k+1)
  have b := (OnMesh.one k).half
  cases v with
  | unit => exact ⟨u,by grind only,by grind only⟩
  | half => exact ⟨b,by grind only,by grind only⟩
  | stored a =>
    obtain ⟨g,l,d⟩ := h.range m p0 a
    exact ⟨g,by grind only,by grind only⟩
  | guard a =>
    obtain ⟨g,l,d⟩ := h.range m p0 a
    exact ⟨g.sub b,by grind only,by grind only⟩
  | @double x a =>
    obtain ⟨g,l,d⟩ := h.range m p0 a
    rw [show 2*x=x+x by grind only]
    exact ⟨g.add g,by grind only,by grind only⟩
  | diff a c =>
    obtain ⟨g,l,d⟩ := h.range m p0 a
    obtain ⟨i,j,f⟩ := h.range m p0 c
    exact ⟨g.sub i,by grind only,by grind only⟩
  | @difference x y a c =>
    obtain ⟨g,l,d⟩ := h.range m p0 a
    obtain ⟨i,j,f⟩ := h.range m p0 c
    rw [show 2*x=x+x by grind only]
    exact ⟨(g.add g).sub i,by grind only,by grind only⟩
  | arg a c =>
    obtain ⟨g,l,d⟩ := h.range m p0 a
    obtain ⟨i,j,f⟩ := h.range m p0 c
    exact ⟨mesh_query g i,by unfold query; grind only,by unfold query; grind only⟩
  | pair a c =>
    obtain ⟨g,l,d⟩ := h.range m p0 a
    obtain ⟨i,j,f⟩ := h.range m p0 c
    exact ⟨g.add i,by grind only,by grind only⟩
  | sum a c =>
    obtain ⟨g,l,d⟩ := h.range m p0 a
    obtain ⟨i,j,f⟩ := h.range m p0 c
    exact ⟨(g.add i).add u,by grind only,by grind only⟩

theorem scratch_size (h : Reach ((p:Rat)/2^k) q) (v : Scratch q t) :
    t.num.natAbs ≤ 8*(p+2^k) ∧ t.den ≤ 2^(k+1) := by
  obtain ⟨m,p0,_,e⟩ := grid_data p k
  obtain ⟨g,l,d⟩ := scratch_mesh h m p0 v
  have eq : ((8*(p+2^k):Nat):Rat)*bit (k+1) = 4*((p:Rat)/2^k+1) := by
    rw [← e,Rat.natCast_mul, Rat.natCast_ofNat,← bit_twice k]
    grind
  apply size g
  · rwa [eq]
  · rwa [eq]

theorem call_scale (h : Reach ((p:Rat)/2^k) (.call r)) (pr : 0 < r) :
    ∃ i : Nat, 0 < i ∧ i ≤ p ∧ r / bit k = (i:Rat) ∧ idx k r = i+1 := by
  have ub := call_index p k h
  obtain ⟨m,l,_,_⟩ := grid_data p k
  obtain ⟨j,e⟩ := (h.ready m l).1
  rw [e,idx_of] at ub
  have pj : (0:Int) < j := by
    rw [← Rat.intCast_lt_intCast,← Rat.mul_lt_mul_right (bit_pos k)]
    simpa [e] using pr
  refine ⟨j.toNat,by omega,by omega,?_,?_⟩
  · rw [e,Rat.mul_div_cancel (Rat.ne_of_gt (bit_pos _)),← Rat.intCast_natCast,
        Int.toNat_of_nonneg (by omega)]
  · rw [e,idx_of]; omega

def wordWidth (p k : Nat) := k+(p+2).log2+5

theorem word_room (p k : Nat) : 8*(p+2^k) < 2^wordWidth p k := by
  have l : p+2 < 2^((p+2).log2+1) := Nat.lt_log2_self
  have a := Nat.mul_le_mul_left (2^k) (Nat.le_of_lt l)
  have b := Nat.le_mul_of_pos_left p (Nat.two_pow_pos k)
  rw [Nat.mul_add,← Nat.pow_add,← Nat.add_assoc,Nat.pow_succ] at a
  have := Nat.two_pow_pos k
  unfold wordWidth
  rw [Nat.pow_add _ _ 5]
  omega


def Small (w : Nat) (z : Rat) := z.num.natAbs < 2^w ∧ z.den < 2^w

theorem scratch_small (h : Reach ((p:Rat)/2^k) q) (v : Scratch q t) :
    Small (wordWidth p k) t := by
  obtain ⟨a,b⟩ := scratch_size h v
  have := word_room p k
  rw [Nat.pow_succ] at b
  exact ⟨by omega,by omega⟩

/-- Magnitudes of raw products, before cancelling any common factors.
This covers either cross product for comparison, and numerator and
denominator products in multiplication or division. -/
def Fields (z : Rat) (a : Nat) := a = z.num.natAbs ∨ a = z.den

theorem product_room {w a b : Nat} {x y : Rat} (hx : Small w x) (hy : Small w y)
    (f : Fields x a) (g : Fields y b) : a*b < 2^(2*w) := by
  rw [Nat.two_mul,Nat.pow_add]
  have aa : a < 2^w := f.elim (fun e => e.symm ▸ hx.1) (fun e => e.symm ▸ hx.2)
  have bb : b < 2^w := g.elim (fun e => e.symm ▸ hy.1) (fun e => e.symm ▸ hy.2)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_of_lt aa))
    (Nat.mul_lt_mul_of_pos_left bb (Nat.two_pow_pos _))

theorem raw_sum_room {w : Nat} {x y : Rat} (hx : Small w x) (hy : Small w y) :
    let a := x.num * (y.den:Int)
    let b := y.num * (x.den:Int)
    (a+b).natAbs < 2^(2*w+1) ∧ (a-b).natAbs < 2^(2*w+1) := by
  have l := product_room hx hy (a:=x.num.natAbs) (b:=y.den) (.inl rfl) (.inr rfl)
  have r' := product_room hy hx (a:=y.num.natAbs) (b:=x.den) (.inl rfl) (.inr rfl)
  have l' : (x.num * (y.den:Int)).natAbs < 2^(2*w) := by
    rwa [Int.natAbs_mul,Int.natAbs_natCast]
  have r : (y.num * (x.den:Int)).natAbs < 2^(2*w) := by
    rwa [Int.natAbs_mul,Int.natAbs_natCast]
  dsimp only
  rw [Nat.pow_succ]
  omega

/-- Combine existence and cost of the memoized search with bounds for
all reachable arithmetic, including index formation at positive calls. -/
theorem memo_words (p k : Nat) :
    let R := (p:Rat)/2^k
    let w := wordWidth p k
    ∃ z U d, Priced k R empty (.call R) z U d ∧
      d ≤ 8+64*((p+1)*(p+1)) ∧
      (F z ∧ R ≤ z ∧ ∀ v, F v → R ≤ v → z ≤ v) ∧
      (∀ i t, U i = some t → 0 < i ∧ i ≤ p+1 ∧ Small w t) ∧
      (∀ f t, Reach R f → Scratch f t → Small w t) ∧
      (∀ r, Reach R (.call r) → 0 < r →
        ∃ i : Nat, 0 < i ∧ i+1 < 2^w ∧ r / bit k = (i:Rat) ∧ idx k r = i+1) := by
  intro R w
  obtain ⟨z,U,d,a,b,c,g,_⟩ := memo_arithmetic p k
  have v := word_room p k
  have pos := Nat.two_pow_pos k
  refine ⟨z,U,d,a,b,c,?_,fun _ _ h l => scratch_small h l,?_⟩
  · intro i t l
    obtain ⟨a1,a2,a3,a4⟩ := g _ _ l
    exact ⟨a1,a2,by unfold Small w; omega⟩
  · intro r h pr
    obtain ⟨i,u,l,e,f⟩ := call_scale h pr
    exact ⟨i,u,by unfold w; omega,e,f⟩
end ENX.Search
