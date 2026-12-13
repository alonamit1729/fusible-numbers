import Results.Paths

/-! Executable continuations. The spine is the list of already prepared
operands, in the order in which the return path uses them. -/
namespace ENX.Sharing.Emit
open Pilot Pilot.Digit Pilot.Exchange ENX.Scan
variable {H : Gates} {z a : Rat} {c l j k : Nat} {S : List Rat}

def wall (x : Rat) : Gates := [(x+1/2,x+1/2),(x,x)]

theorem wall_ok (u : Holds H a) : Made H (wall a) (a+1) 2 := by
  have h := one u u (z:=a+1/2) (by grind) (by grind) (by grind)
  exact h.next (one h.2 h.2 (by grind) (by grind) (by grind))

def line : List Rat → Rat → Gates
  | [], _ => []
  | y::ys,x => line ys ((y+x+1)/2) ++ [(y,x)]

def finish (S : List Rat) (x : Rat) := line S (x+1) ++ wall x

def Back (H : Gates) (S : List Rat) (z a : Rat) (c l : Nat) :=
  ∀ (G : Gates) (d : Rat), 0 ≤ d → d ≤ bit (l-c) →
    Holds (G++H) (a+1-d) → Made (G++H) (line S (a+1-d)) (z-d*bit c) l

theorem Back.extend (h : Back H S z a c l) (P : Gates) :
    Back (P++H) S z a c l := by
  intro G d p b u
  rw [← List.append_assoc] at u ⊢
  exact h _ _ p b u

theorem Back.initial (H : Gates) (a : Rat) : Back H [] (a+1) a 0 0 := by
  intro G d _ _ u
  rw [bit,Rat.mul_one]
  exact ⟨Nat.le_refl _,u⟩

theorem Back.endAt (h : Back H S z a c l) (u : Holds H a) :
    Made H (finish S a) z (2+l) := by
  have w := wall_ok u
  have f := h (wall a) 0 Rat.le_refl (Rat.le_of_lt (bit_pos _)) (by
    rw [show a+1-0=a+1 by grind]; exact w.2)
  rw [show z-0*bit c=z by grind,show a+1-0=a+1 by grind] at f
  exact w.next f

theorem Back.limitStep (h : Back H S z a c l) (cl : c ≤ l) (lj : l < j) :
    Back H S (z-bit j) (a-bit (j-c)) c j := by
  intro G d p b u
  have q := bit_pos (j-c)
  rw [show a-bit (j-c)+1-d=a+1-(bit (j-c)+d) by grind only] at u ⊢
  have r := h G _ (by grind only : 0 ≤ bit (j-c)+d) (tail_le cl lj b) u
  rw [Rat.add_mul,shifted cl lj,show z-(bit j+d*bit c)=z-bit j-d*bit c by grind only] at r
  exact r.mono (Nat.le_of_lt lj)

theorem Back.isolatedStep (h : Back H S z a c l) (cl : c ≤ l) (lj : l < j)
    (jk : j ≤ k) (u : Holds H a) (iso : Isolated Model a) (pos : 0 < a)
    (m : OnMesh a (l-c)) :
    let i := j-(c+1)
    let Q := prepare H a i
    Q.length ≤ k ∧ Back (Q++H) ((a+bit (exponent a)-bit i)::S)
      (z-bit j) (a-bit (exponent a)) (c+1) j := by
  intro i Q
  have e : j-c = i+1 := by unfold i; omega
  have t : exponent a ≤ i :=
    Nat.le_trans (((isolated_mesh iso pos).2.1 _).mp m) (by omega)
  have pQ : Made H Q (a+bit (exponent a)-bit i) i := prepare_ok u iso pos t
  obtain ⟨lq,q⟩ := pQ
  refine ⟨by omega,?_⟩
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
  let C := a+bit (exponent a)-bit i
  let Y := a-bit (exponent a)+1-d
  let P : Gates := [(C,Y)]
  have r : Made (G++(Q++H)) P (a+1-(bit (i+1)+d/2)) 1 :=
    one (q.keep G) v (by grind) (by grind) (by grind)
  have a' := r.2
  rw [← List.append_assoc] at a'
  have bound := tail_le cl lj (show d/2 ≤ bit (j-c) by rwa [e])
  have out := (h.extend Q) (P++G) (bit (i+1)+d/2) (by have := bit_pos (i+1); grind)
    (by rwa [e] at bound) a'
  rw [List.append_assoc,Rat.add_mul,← e,shifted cl lj,
    show z-(bit j+d/2*bit c)=z-bit j-d*bit (c+1) by
      rw [show bit (c+1)=bit c/2 by rfl]; grind] at out
  rw [line,show (C+Y+1)/2=a+1-(bit (j-c)+d/2) by unfold C Y; rw [e]; grind]
  exact (r.next out).mono (by omega)

def last (S : List Rat) (i : Nat) := line S (1-bit i) ++ ladder i

theorem Back.lastStep (h : Back H S z 0 c l) (cl : c ≤ l) (lj : l < j) :
    Made H (last S (j-c)) (z-bit j) (j-c+l) := by
  have w := ladder_ok H (j-c)
  have r := h (ladder (j-c)) _ (Rat.le_of_lt (bit_pos (j-c))) (bit_mono (by omega))
    (by rw [Rat.zero_add]; exact w.2)
  rw [Rat.zero_add,shifted cl lj] at r
  exact w.next r

def spine : R → List Rat
  | .zero => []
  | .node _ j c r _ =>
    if j = 0 then []
    else if c = r.shift then spine r
    else match r.state with
      | none => []
      | some a => (a.x+bit a.last-bit (j-c))::spine r

end ENX.Sharing.Emit
