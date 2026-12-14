import Results.SmallWalls
import Results.RunLower
import Results.MissSpectrum

namespace ENX.Scan.Flat.Quick
open Pilot Pilot.Digit
variable {t a z : Rat} {s : Bool} {i j n w k : Nat}

theorem second_floor (l : 1 < t) (u : t < 2) : t.floor.toNat = 1 := by
  obtain ⟨b,c⟩ := unit_floor (t:=t) (by grind)
  have e : t.floor.toNat < 2 := Rat.natCast_lt_natCast.mp (by
    rw [Rat.natCast_ofNat]; grind only)
  have v : 1 < t.floor.toNat+1 := Rat.natCast_lt_natCast.mp (by
    rw [Rat.natCast_add,Rat.natCast_ofNat]; grind)
  omega

theorem pair_len (l : 1 < t) (u : t < 2) :
    lengthIn t.num t.den ≤ 2*t.den.log2+3 := by
  have p : 0 ≤ t := by grind
  have h := (read_ok t.num t.den_pos).2.1
  rw [(read_ok t.num t.den_pos).1,Rat.mkRat_self] at h
  have e := h.floor p
  rw [second_floor l u,show t.num.toNat = t.num.natAbs by have := Rat.num_nonneg.mpr p; omega] at e
  have b := (Nat.div_lt_iff_lt_mul t.den_pos).mp (show t.num.natAbs/t.den < 2 by omega)
  have c : t.num.natAbs < 2^(t.den.log2+1+1) := by
    rw [Nat.pow_succ 2 (t.den.log2+1)]
    have : t.den < 2^(t.den.log2+1) := Nat.lt_log2_self
    omega
  have g := (Nat.log2_lt (show t.num.natAbs ≠ 0 by
    intro v; rw [v,Nat.zero_div] at e; omega)).mpr c
  unfold lengthIn
  omega

theorem path (m : Mode) (h : Input t w) (l : 1 < t) (u : t < 2)
    (mt : Model t) (d : 4 ≤ t.den.log2) (e : (next t).den.log2 = t.den.log2+1) :
    ∃ s k, (Star.ticket m t w h).path = some (s,k) ∧ t.den.log2 ≤ k := by
  have f := second_floor l u
  have p : 0 ≤ t := by grind
  have q := Rat.num_nonneg.mpr p
  have y := den_power (model_dyadic mt)
  have c : Star.canSkip m t w ≠ true := by
    intro v
    have r := ((Star.skip_iff h).mp v).2.2.2
    have z : 2 ≤ t.den.log2.log2 := Nat.le_of_not_gt (fun b =>
      Nat.not_lt.mpr d ((Nat.log2_lt (by omega)).mp b))
    unfold Mesh.cutoff at r
    omega
  have no : ¬ (t.den = 1 ∨ t.den.log2 ≤ t.floor.toNat) := by
    rintro (a|a)
    · rw [a] at d; revert d; decide
    · omega
  simp only [Star.ticket,ite_eq_right c,ask,dite_eq_left_of_eq_true (eq_true q)]
  cases m <;> simp only [ite_eq_left y,askStrict_eq,askGrid,h.start p,ite_eq_right no,finishRow]
  all_goals exact ⟨_,_,rfl,by omega⟩

theorem long_price (m : Mode) (l : 1 < t) (u : t < 2)
    (mt : Model t) (d : 4 ≤ t.den.log2) (e : (next t).den.log2 = t.den.log2+1)
    (mesh : OnMesh a j) (at' : a < t) (tz : t < z) (mz : Model z)
    (b : z ≤ a+bit (j+i)) (r : j+i ≤ t.den.log2) :
    32*(idxWidth t.den.log2*(8*i^2)) ≤ (run m t.num t.den t.den_pos).price := by
  let w := lengthIn t.num t.den
  have h := (read_ok t.num t.den_pos).2.1
  have eq := (read_ok t.num t.den_pos).1.trans (Rat.mkRat_self t)
  have hc := cert m h
  simp only [run,hc.path,hc.count,charge]
  apply Nat.le_trans _ (Nat.le_add_left ..)
  generalize hv : (Star.ticket m _ _ h).path = v
  clear hc
  generalize (readPair t.num t.den t.den_pos).1 = q at h hv eq ⊢
  subst q
  obtain ⟨s,k,hv',lk⟩ := path m h l u mt d e
  rw [← hv,hv']
  have f := second_floor l u
  have lo : ¬ meets s t (t.floor.toNat:Rat) := by rw [f]; cases s <;> simp [meets] <;> grind
  have hi : meets s t ((t.floor.toNat:Rat)+1) := by rw [f]; cases s <;> simp [meets] <;> grind
  have g := row_lower h (by grind) lo hi mesh at' tz mz b (Nat.le_trans r lk)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (show idxWidth t.den.log2 ≤ idxWidth k by have := log_le lk; unfold idxWidth; omega) g)

def testPoint (j : Nat) := tip 1 j + bit (2*j+3)

theorem family (j : Nat) (p : 1 ≤ j) :
    let t := testPoint j
    1 < t ∧ t < 2 ∧ ENX.F t ∧ t.den.log2 = 2*j+3 ∧
    next t = t + bit (2*j+4) ∧
    ∀ m : Mode, Packed.budget m t.num t.den ≤ 8*j+20 ∧
      32*(idxWidth (2*j+3)*(8*(j+2)^2)) ≤ (run m t.num t.den t.den_pos).price := by
  intro t
  let a := tip 1 j
  let z := t + bit (2*j+4)
  have g : Gap a (2*j+2) := by rw [← tip_height_one]; exact gap_exp (tip_mem 1 j)
  have eq : t = a + bit (2*j+3) := rfl
  have la : 1 < a := by
    have b : bit j < 1 := bit_lt p
    unfold a tip; simp only [Rat.natCast_ofNat]; grind only
  have at' : a < t := g.1.2.2.1
  have tz : t < z := g.halve.1.2.2.1
  have b : z ≤ a + bit (j+(j+2)) := by
    have q := bit_twice (2*j+2)
    have r := bit_mono (show 2*j+3 ≤ 2*j+4 by omega)
    rw [show j+(j+2) = 2*j+2 by omega]
    unfold z; grind only
  have uz : z < 2 := by
    have q := bit_lt (show j < j+(j+2) by omega)
    unfold a tip at b; simp only [Rat.natCast_ofNat] at b; grind
  have l : 1 < t := by grind only
  have u : t < 2 := by grind only
  have mt : Model t := g.1.1
  have mz : Model z := g.halve.1.1
  have d : t.den.log2 = 2*j+3 := by
    obtain ⟨y,r⟩ := gap_depth g Rat.le_refl g.1.2.2.1
    rw [y] at r; exact r
  have e : next t = z ∧ (next t).den.log2 = 2*j+4 := by
    rw [next_eq]
    exact gap_depth g.halve Rat.le_refl g.halve.1.2.2.1
  have mem := (model_tree _).mp mt
  refine ⟨l,u,mem,d,e.1,?_⟩
  intro m
  constructor
  · have c : ceiling t = t := Rat.le_antisymm
      ((flat_algorithms t).2.1.2.2 _ mem Rat.le_refl) (flat_algorithms t).2.1.2.1
    have v := pair_len l u
    have w := pair_len (show 1 < z by grind only) uz
    rw [d] at v
    have f := e.2
    rw [e.1] at f
    rw [f] at w
    cases m <;> simp only [Packed.budget,Rat.mkRat_self,c,e.1] <;> omega
  · rw [← d]
    exact long_price m l u mt (by omega) (by have := e.2; omega)
      (tip_mesh 1 j) at' tz mz b (by omega)

theorem compare_log {N : Nat} (l : 3 ≤ j) (b : N < 16*(j+1)) :
    (N+1)^2*((N+1).log2+1) ≤ 32*(idxWidth (2*j+3)*(8*(j+2)^2)) := by
  let d := (2*j+3+1).log2
  have h : 3 ≤ d := by
    apply Nat.le_of_not_gt
    intro u
    have r := (Nat.log2_lt (show 2*j+3+1 ≠ 0 by omega)).mp u
    change 2*j+3+1 < 8 at r
    omega
  have v : (N+1).log2 < d+1+3 := by
    apply (Nat.log2_lt (by omega)).mpr
    rw [Nat.pow_add 2 (d+1) 3]
    have r : 2*j+3+1 < 2^(d+1) := Nat.lt_log2_self
    change N+1 < 2^(d+1)*8
    omega
  refine Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left
    (show N+1 ≤ 16*(j+2) by omega) 2) (show (N+1).log2+1 ≤ 2*(d+1) by omega)) ?_
  change _ ≤ 32*(2*(d+1)*(8*(j+2)^2))
  grind

/-- One and the same reduced member forces a logarithmic factor in
all three modes, even when the entire answer is charged to the budget. -/
theorem superquadratic (N : Nat) (l : 48 ≤ N) :
    ∃ t : Rat, 1 < t ∧ t < 2 ∧ ENX.F t ∧
      ∀ m : Mode, Packed.budget m t.num t.den ≤ N ∧
        (N+1)^2*((N+1).log2+1) ≤ (run m t.num t.den t.den_pos).price := by
  let j := N/16
  obtain ⟨a,b,c,_,_,h⟩ := family j (by unfold j; omega)
  refine ⟨_,a,b,c,?_⟩
  intro m
  obtain ⟨r,u⟩ := h m
  exact ⟨Nat.le_trans r (by unfold j; omega), Nat.le_trans (compare_log
    (by unfold j; omega) (by unfold j; omega)) u⟩

/-- Refutation of every eventual uniform quadratic bound, with the
threshold imposed on the actual budget of the witness. -/
theorem no_quadratic (C M : Nat) :
    ∃ t : Rat, 1 < t ∧ t < 2 ∧ ENX.F t ∧
      ∀ m : Mode, M ≤ Packed.budget m t.num t.den ∧
        C * (Packed.budget m t.num t.den + 1)^2 < (run m t.num t.den t.den_pos).price := by
  let N := 48 + 16*M + 2^C
  let j := N/16
  have powpos := Nat.two_pow_pos C
  have h : 48 ≤ N := by unfold N; omega
  have q : C ≤ (N+1).log2 := Nat.le_of_not_gt (fun v => by
    have := (Nat.log2_lt (Nat.succ_ne_zero N)).mp v
    unfold N at this; omega)
  obtain ⟨l,u,p,d,_,b⟩ := family j (by unfold j; omega)
  refine ⟨_,l,u,p,?_⟩
  intro m
  obtain ⟨r,g⟩ := b m
  have a := Nat.le_trans (compare_log (j:=j) (N:=N)
    (by unfold j; omega) (by unfold j; omega)) g
  constructor
  · have v : M ≤ j := by unfold j N; omega
    cases m <;> simp only [Packed.budget,lengthIn,d] <;> omega
  · rw [Nat.mul_comm C]
    have f := Nat.le_trans r (show 8*j+20 ≤ N by unfold j; omega)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right C (Nat.pow_le_pow_left (Nat.succ_le_succ f) 2))
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le q) (Nat.pow_pos (Nat.succ_pos N)))) a
end ENX.Scan.Flat.Quick
