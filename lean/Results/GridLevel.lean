import Results.Linear
namespace ENX
open Pilot Pilot.Digit ENX.Ord
namespace Stretch

theorem unitCopy (n j : Nat) : Copy ((n:Rat)+1-bit j) j 0 (tip (n+1) j) := by
  refine ⟨tip_mem _ _,tip_mesh _ _,by have := tip_depth (n+1) j; omega,?_⟩
  intro d _ _ h
  rw [tip,Rat.natCast_add,Rat.natCast_ofNat,show bit 0=1 by rfl]
  rwa [show (n:Rat)+1+1-bit j-d*1=(n:Rat)+1-bit j+1-d by grind]

theorem unitPass (n j i : Nat) (h : j+1 ≤ i) :
    ∃ u, i+(j+1) ≤ u ∧ Pass (tip (n+1) (j+1)) i (tip (n+1) j) u := by
  obtain ⟨u,l,p⟩ := (exact_shell n (j+1) (Nat.succ_pos _)).linear
    (Nat.le_refl _) (unitCopy n (j+1)) h
  rw [tower_child_norm n _ (Nat.succ_pos _)] at l
  rw [show tip (n+1) (j+1)-bit (j+1+0)=tip (n+1) j by
    unfold tip; have := bit_twice j; grind only] at p
  exact ⟨u,l,p⟩

/-- Start one position above the given mesh. Two adjacent intervals
pay for all the extra positions needed by the fast iteration. -/
theorem additive (n t i : Nat) (p : 0 < t) (room : t+2 ≤ i) :
    fast (tower (n+1)) t ≤ exponent (tip (n+2) i) := by
  have first : Pass ((n+2:Nat):Rat) i (tip (n+1) (t+3)) (i+1) := by
    have m := wall_limit (integer_model (n+1))
    rw [show ((n+1:Nat):Rat)+1=((n+2:Nat):Rat) by grind] at m
    intro L e
    apply e.step (tip_mem _ _) m ((tip_mesh _ _).finer (by omega)) (nat_mesh _ _)
    unfold tip; have := bit_pos (t+3); grind
  obtain ⟨v,hv,a⟩ := unitPass n (t+2) (i+1) (by omega)
  obtain ⟨w,hw,b⟩ := unitPass n (t+1) v (by omega)
  have o := tower_ok (n+1)
  obtain ⟨nz,lim⟩ := tower_limit n
  have l := down_sub t o nz
  have h := tower_child_norm n t p
  have lt := ENX.Ord.skip o lim l.1 l.2 (show norm (down t (tower (n+1))) < t+1 by omega)
  obtain ⟨j,g,c⟩ := (exact_shell n (t+1) (Nat.succ_pos _)).amplify l.1 lt p
    (Nat.le_of_eq h) (Nat.le_refl _) (unitCopy n (t+1)) (i:=w) (by omega)
  rw [fast_limit o nz lim]
  apply Pays.height
  apply first.thenPass (a.thenPass (b.thenPass c))
  intro d hd
  have : d = 0 := by omega
  subst d; exact True.intro
end Stretch

theorem grid_additive (n i : Nat) (hn : 3 ≤ n) (hi : 3 ≤ i) :
    fast (tower (n-1)) (i-2) ≤ exponent (tip n i) ∧
    2^(exponent (tip n i)+1) ≤ fast (tower (n-1)) (i+3) := by
  have h := Stretch.additive (n-2) (i-2) i (by omega) (by omega)
  rw [show n-2+1=n-1 by omega,show n-2+2=n by omega] at h
  refine ⟨h,?_⟩
  rw [fast_eq (tower_ok _) (by omega),show pow (tower (n-1))=tower n by
    change tower (n-1+1)=tower n; rw [show n-1+1=n by omega]]
  exact tip_upper n i hn
end ENX
