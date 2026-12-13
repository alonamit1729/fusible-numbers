import Results.Lower
/-! A Hardy lower bound at every dyadic approach to an integer.
Use the exact fundamental-sequence index available on an unscaled wall. -/
namespace ENX.Stretch
open Pilot Pilot.Digit ENX.Ord

theorem shell {x : Rat} {j : Nat} {b : ENX.Ord}
    (m : Model x) (u : OnMesh x 0) (p : 0 < j)
    (h : Rich (x-bit j) j b) : Funded (x+1-bit j) j (pow b) := by
  have c : Copy x 0 0 (x+1) := by
    refine ⟨model_add_one m,u.add (OnMesh.one _),Nat.zero_le _,?_⟩
    intro y _ _ e; simpa only [bit,Rat.mul_one] using e
  have base : Base (x+1) (0+0) z := by
    refine ⟨0,Nat.zero_le _,.zero ?_⟩
    rw [show x+1-bit (0+0)=x by rw [bit]; grind only]
    exact ⟨m,u,Nat.zero_le _⟩
  have low := (c.bridge m u base (j-1)).move
  rw [show 0+0+(j-1)+1=j by omega] at low
  have d := c.child m (u.finer (Nat.zero_le j)) (Nat.le_refl j) p
  rw [Nat.sub_self] at d
  exact h.build (Nat.le_refl _) d (Context.id b) low

theorem tower_limit (n : Nat) :
    tower (n+1) ≠ z ∧ (tower (n+1)).inc = false := by
  cases n <;> exact ⟨by simp [tower,pow],rfl⟩

theorem exact_shell (n j : Nat) (p : 0 < j) :
    Rich ((n:Rat)+1-bit j) j (down j (tower (n+1))) := by
  induction n with
  | zero =>
    change Rich ((0:Rat)+1-bit j) j (down j (tower 1))
    rw [Rat.zero_add]
    cases j with
    | zero => omega
    | succ j => exact initial (j+1)
  | succ n ih =>
    rw [Rat.natCast_add,Rat.natCast_ofNat,show tower (n+1+1)=pow (tower (n+1)) by rfl,pow,down,keep,expand,
      ite_eq_right (tower_limit n).1,(tower_limit n).2]
    have u := (towers n).site
    exact (shell u.mem u.mesh p ih).rich

theorem approach (n j : Nat) (p : 0 < j) :
    fast (tower n) j ≤ exponent ((n:Rat)+1+1+1+1-bit j) := by
  have u := (towers n).site
  have v := shell u.mem u.mesh p (exact_shell n j p)
  have l : norm (tower (n+1)) ≤ j := by rw [tower_norm]; omega
  have w := v.hardy (.endTerm ..) p (norm_down l) (by omega)
  unfold fuel at w
  rw [show (n:Rat)+1+1-bit j+1+1=(n:Rat)+1+1+1+1-bit j by grind only] at w
  rw [fast_eq (tower_ok n) p]
  change H (tower (n+1)) j ≤ _
  rw [H_step (tower_ok _) (tower_limit _).1,tick,(tower_limit n).2]
  exact w

theorem wall_step (n j : Nat) (p : 0 < j) (q : j ≤ exponent ((n:Rat)+1+1+1)+1) :
    fast (tower n) j < exponent ((n:Rat)+1+1+1+1) := by
  have u := (towers (n+1)).site
  rw [Rat.natCast_add,Rat.natCast_ofNat] at u
  have g := up (model_add_one u.mem) ((u.mesh.add (OnMesh.one _)).finer (Nat.zero_le _)) q
  have c := one_bit_below (model_add_one u.mem) ((u.mesh.add (OnMesh.one _)).finer (Nat.zero_le j))
  have a := bit_pos j
  have b : bit j < 1 := by simpa only [bit] using bit_lt p
  have e := (edge g c (by grind only) (by grind only) (x:=(n:Rat)+1+1+1+1) (by grind only)).2
  exact Nat.lt_of_le_of_lt (approach n j p) e
end ENX.Stretch
