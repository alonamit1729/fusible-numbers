import Results.Sharing
import Results.Stretch

/-! Reversing scanner transitions with shared gates. If a continuation
is already constructed at the lower state, turn it into a continuation
of the prefix. The suffix d is measured after all previous doublings. -/
namespace ENX.Sharing
open Pilot Pilot.Digit Pilot.Exchange

variable {H : Gates} {z a : Rat} {c l j k : Nat}

def unitCost (_k : Nat) := 1

def Back (H : Gates) (k : Nat) (z a : Rat) (c l : Nat) :=
  ∀ (G : Gates) (d : Rat), 0 ≤ d → d ≤ bit (l-c) →
    Holds (G++H) (a+1-d) → Build (G++H) (z-d*bit c) (l*unitCost k)

theorem Back.extend (h : Back H k z a c l) (P : Gates) :
    Back (P++H) k z a c l := by
  intro G d p b u
  rw [← List.append_assoc] at u ⊢
  exact h _ _ p b u

theorem Back.initial (H : Gates) (k : Nat) (a : Rat) : Back H k (a+1) a 0 0 := by
  intro G d _ _ u
  rw [bit,Rat.mul_one]
  exact ⟨[],Nat.zero_le _,u⟩

theorem Back.finish (h : Back H k z a c l) (u : Holds H a) :
    Build H z (2+l*unitCost k) := by
  apply u.wall.thenDo
  intro P e
  have f := h P 0 Rat.le_refl (Rat.le_of_lt (bit_pos _)) (by rwa [show a+1-0=a+1 by grind])
  rwa [show z-0*bit c=z by grind] at f

theorem tail_le (cl : c ≤ l) (lj : l < j) {d : Rat} (s : d ≤ bit (j-c)) :
    bit (j-c)+d ≤ bit (l-c) := by
  have := bit_mono (show l-c+1 ≤ j-c by omega)
  have := bit_twice (l-c)
  grind only

theorem shifted (cl : c ≤ l) (lj : l < j) : bit (j-c)*bit c = bit j := by
  rw [← Stretch.bit_mul,show j-c+c=j by omega]

theorem Back.limitStep (h : Back H k z a c l) (cl : c ≤ l) (lj : l < j) :
    Back H k (z-bit j) (a-bit (j-c)) c j := by
  intro G d p b u
  have q := bit_pos (j-c)
  rw [show a-bit (j-c)+1-d=a+1-(bit (j-c)+d) by grind only] at u
  have r := h G _ (by grind only : 0 ≤ bit (j-c)+d) (tail_le cl lj b) u
  rw [Rat.add_mul,shifted cl lj,show z-(bit j+d*bit c)=z-bit j-d*bit c by grind only] at r
  exact r.mono (Nat.mul_le_mul_right _ (Nat.le_of_lt lj))

theorem Back.isolatedStep (h : Back H k z a c l) (cl : c ≤ l) (lj : l < j)
    (jk : j ≤ k) (u : Holds H a) (iso : Isolated Model a) (pos : 0 < a)
    (m : OnMesh a (l-c)) :
    ∃ Q : Gates, Q.length ≤ k ∧ Back (Q++H) k (z-bit j) (a-bit (exponent a)) (c+1) j := by
  let i := j-(c+1)
  have e : j-c = i+1 := by unfold i; omega
  have t : exponent a ≤ i :=
    Nat.le_trans (((isolated_mesh iso pos).2.1 _).mp m) (by omega)
  obtain ⟨Q,lq,q⟩ := prepare u iso pos t
  refine ⟨Q,by omega,?_⟩
  intro G d p b v
  have g : d/2 ≤ bit (i+1) := by
    change d ≤ bit i at b
    have := bit_twice i
    grind
  have p1 := bit_pos (i+1)
  have p2 := bit_twice i
  have p3 := bit_mono t
  have p4 := bit_lt (isolated_mesh iso pos).1
  rw [bit] at p4
  have r := (q.keep G).fusion v (z:=a+1-(bit (i+1)+d/2))
    (by grind) (by grind) (by grind)
  refine Build.mono (r.thenDo (j:=l*unitCost k) ?_) (by unfold unitCost; omega)
  intro P a'
  rw [← List.append_assoc] at a' ⊢
  have bound := tail_le cl lj (show d/2 ≤ bit (j-c) by rwa [e])
  have out := (h.extend Q) (P++G) (bit (i+1)+d/2) (by have := bit_pos (i+1); grind)
    (by rwa [e] at bound) a'
  rw [Rat.add_mul,← e,shifted cl lj,
    show z-(bit j+d/2*bit c)=z-bit j-d*bit (c+1) by
      rw [show bit (c+1)=bit c/2 by rfl]; grind] at out
  exact out

theorem Back.lastStep (h : Back H k z 0 c l) (cl : c ≤ l) (lj : l < j) (jk : j ≤ k) :
    Build H (z-bit j) (k+l*unitCost k) := by
  apply ((single H (j-c)).mono (show j-c ≤ k by omega)).thenDo
  intro G v
  have r := h G _ (Rat.le_of_lt (bit_pos (j-c))) (bit_mono (by omega))
    (by rwa [Rat.zero_add])
  rwa [shifted cl lj] at r
end ENX.Sharing
