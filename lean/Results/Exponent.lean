import Results.NearCost

/-! The exponent of the worst-case price is exactly two, expressed
without real analysis. All inequalities are in natural numbers. -/
namespace ENX.Scan.Flat.Quick
open ENX.Binary Pilot.Digit
open Packed (fib fib_step fib_bounds small_output)
variable {N j m y : Nat}

theorem absorb (j : Nat) (h : 0 < m) : (j+1)^m ≤ m^m*2^j := by
  have u : j+1 ≤ m*2^(j/m) := by
    have a := Nat.div_add_mod j m
    have b := Nat.mod_lt j h
    have c := Nat.mul_le_mul_left m (show j/m+1 ≤ 2^(j/m) from Nat.lt_two_pow_self)
    rw [Nat.mul_succ] at c
    omega
  refine Nat.le_trans (Nat.pow_le_pow_left u m) ?_
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm (j/m)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le j m))

theorem beats (a b : Nat) (h : a*(b+1)^(b+1) ≤ j) : a*(j+1)^b ≤ 2^j := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < j+1 by omega)
  rw [Nat.mul_assoc,← Nat.pow_succ,Nat.mul_comm (2^j)]
  refine Nat.le_trans (Nat.mul_le_mul_left a (absorb j (Nat.succ_pos b))) ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le.step h)

theorem overhead (N : Nat) : 65536*factor N ≤ 1638400*((N+1).log2+1)^3 := by
  have d : Mesh.depth (N+1) ≤ (N+1).log2+1 := by
    rw [Mesh.depth]
    split
    · exact Nat.succ_le_succ (Mesh.depth_le _)
    · omega
  have l : Star.limit N+1 ≤ 5*((N+1).log2+1) := by unfold Star.limit; omega
  refine Nat.le_trans (Nat.mul_le_mul_left 65536 (Nat.mul_le_mul_left ((N+1).log2+1)
    (Nat.pow_le_pow_left l 2))) ?_
  generalize (N+1).log2 = L
  grind

theorem near (p : Nat) :
    ∃ M, ∀ N : Nat, M ≤ N → (bound N)^p ≤ (N+1)^(2*p+1) := by
  let a := 1638400^p
  let b := 3*p
  let J := a*(b+1)^(b+1)
  refine ⟨2^J,?_⟩
  intro N h
  have l : J ≤ (N+1).log2 :=
    Nat.le_of_not_gt (fun u => by have := (Nat.log2_lt (Nat.succ_ne_zero N)).mp u; omega)
  have g : 2^(N+1).log2 ≤ N+1 :=
    Nat.le_of_not_gt (fun u => Nat.lt_irrefl _ ((Nat.log2_lt (Nat.succ_ne_zero N)).mpr u))
  have z : (65536*factor N)^p ≤ N+1 := by
    refine Nat.le_trans (Nat.pow_le_pow_left (overhead N) p) ?_
    rw [Nat.mul_pow,← Nat.pow_mul]
    exact Nat.le_trans (beats a b l) g
  rw [bound,Nat.mul_comm 65536, Nat.mul_assoc,Nat.mul_pow,← Nat.pow_mul,Nat.pow_succ]
  exact Nat.mul_le_mul_left _ z

theorem floor_price (mode : Mode) (x : Int) (hy : 0 < y) :
    128*(lengthIn x y+1)^2 ≤ (run mode x y hy).price := by
  have b (w k c e : Nat) : 128*(w+1)^2 ≤ charge w k c e := by
    unfold charge bill width wide
    grind
  exact b _ _ _ _

theorem fits (mode : Mode) (x : Int) (y : Nat) :
    size mode (mkRat x y) (lengthIn x y) ≤ Packed.budget mode x y := by
  cases mode <;> simp only [Packed.budget,size,lengthIn] <;> (try split) <;> omega

theorem exponent (mode : Mode) (p : Nat) :
    ∃ M, ∀ N : Nat, M ≤ N →
      (∀ x y (hy : 0 < y), Packed.budget mode x y ≤ N →
        (run mode x y hy).price ^ p ≤ (N+1)^(2*p+1)) ∧
      (∃ (x y : Nat) (hy : 0 < y), x.gcd y = 1 ∧ Packed.budget mode x y ≤ N ∧
        ¬ ENX.F (mkRat x y) ∧ ceiling (mkRat x y) = 3/4 ∧ next (mkRat x y) = 3/4 ∧
        (N+1)^2 ≤ (run mode x y hy).price) := by
  obtain ⟨M,e⟩ := near p
  refine ⟨M+12,?_⟩
  intro N h
  constructor
  · intro x y hy l
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans (price mode x hy).2.2
      (bound_mono (Nat.le_trans (fits ..) l))) _) (e N (by omega))
  · let n := (N-12)/4
    obtain ⟨g,_,_,u,v,z,r,_⟩ := small_output n
    refine ⟨_,_,(fib_bounds (2*n+3)).1,g,?_,u,v,z,?_⟩
    · have q : lengthIn ((3/4:Rat).num) ((3/4:Rat).den) = 5 := by decide +kernel
      cases mode <;> simp only [Packed.budget,v,z,q] <;> unfold n at * <;> omega
    · refine Nat.le_trans ?_ (floor_price ..)
      have l := (Packed.input_size (n+1)).1
      rw [Nat.mul_succ 2 n] at l
      change n+1+1 ≤ lengthIn (fib (2*n+3)) (fib (2*n+2)) at l
      simp only [lengthIn,Int.natAbs_natCast] at l ⊢
      have d : N+1 ≤ 8*(n+3) := by unfold n; omega
      refine Nat.le_trans (Nat.pow_le_pow_left d 2) ?_
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by omega) _)
end ENX.Scan.Flat.Quick
