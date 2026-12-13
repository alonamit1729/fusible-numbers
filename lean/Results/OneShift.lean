import Results.Amplify
import Results.TipBounds

namespace ENX
open Pilot Pilot.Digit ENX.Ord
namespace Stretch

theorem transfer (n t i : Nat) (p : 0 < t) (room : 2*t+2 ≤ i) :
    fast (tower (n+1)) t ≤ exponent (tip (n+2) i) := by
  have h := towers n
  have m := h.site
  have c : Copy ((n:Rat)+1) 0 0 ((n:Rat)+1+1) := by
    refine ⟨model_add_one m.mem,m.mesh.add (OnMesh.one _),Nat.zero_le _,?_⟩
    intro y _ _ e; simpa only [bit,Rat.mul_one] using e
  have o := tower_ok (n+1)
  obtain ⟨nz,lim⟩ := tower_limit n
  have l := down_sub t o nz
  have b : norm (tower (n+1)) ≤ t := by rw [tower_norm]; omega
  obtain ⟨j,v,w⟩ := h.amplify l.1 l.2 p (norm_down b) (Nat.le_refl _) c (i:=i) (by omega)
  rw [fast_limit o nz lim]
  rw [show (n:Rat)+1+1=((n+2:Nat):Rat) by grind] at w
  apply Pays.height
  apply w
  intro d hd
  have : d = 0 := by omega
  subst d
  exact True.intro

theorem next_height (n t : Nat) (p : 0 < t)
    (room : 2*t+2 ≤ exponent ((n+2:Nat):Rat)+1) :
    fast (tower (n+1)) t < exponent ((n+3:Nat):Rat) := by
  rw [show ((n+3:Nat):Rat)=((n+2:Nat):Rat)+1 by grind,wall_exact]
  exact Nat.lt_succ_of_le (transfer n t _ p room)

theorem one_shift (n : Nat) : diagonal (n+1) < exponent ((n+3:Nat):Rat) := by
  have d := wall_double (integer_model (n+1))
  rw [show ((n+1:Nat):Rat)+1=((n+2:Nat):Rat) by grind] at d
  have e := wall_double (integer_model n)
  rw [show (n:Rat)+1=((n+1:Nat):Rat) by grind] at e
  have := room_nat n
  exact next_height n (n+1) (by omega) (by omega)
end Stretch

theorem one_shift_bounds (n : Nat) (hn : 4 ≤ n) :
    let g := spacing (integerPoint n)
    0 < g ∧
    (∀ x : Point, (n:Rat) ≤ x.val → spacing x ≤ g ∧ (spacing x = g ↔ x.val = n)) ∧
    diagonal (n-2) < exponent (n:Rat) ∧
    (diagonal (n-2) : Rat) < 1/g ∧
    1/g ≤ (fast (tower (n-1)) 3 : Rat) ∧
    fast (tower (n-1)) 3 ≤ diagonal (n-1) := by
  obtain ⟨p,q,u⟩ := largest_gap_upper n hn
  have a := Stretch.one_shift (n-3)
  rw [show n-3+3=n by omega,show n-3+1=n-2 by omega] at a
  refine ⟨p,q,a,?_,u⟩
  rw [Stretch.reciprocal,Rat.natCast_lt_natCast]
  exact Nat.lt_trans (by omega : diagonal (n-2) < exponent (n:Rat)+1) Nat.lt_two_pow_self

theorem grid_level (n i t : Nat) (hn : 3 ≤ n) (p : 0 < t) (room : 2*t+2 ≤ i) :
    fast (tower (n-1)) t ≤ exponent (tip n i) ∧
    2^(exponent (tip n i)+1) ≤ fast (tower (n-1)) (i+3) := by
  have h := Stretch.transfer (n-2) t i p room
  rw [show n-2+1=n-1 by omega,show n-2+2=n by omega] at h
  refine ⟨h,?_⟩
  rw [fast_eq (tower_ok _) (by omega),show pow (tower (n-1))=tower n by
    change tower (n-1+1)=tower n; rw [show n-1+1=n by omega]]
  exact tip_upper n i hn
end ENX
