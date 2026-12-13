import Results.DiagonalCut
namespace ENX.Ord

/-- A single descent cannot destroy more than one unit of maximum coefficient. -/
theorem retain (a : ENX.Ord) (t : Nat) : norm a ≤ norm (down t a)+1 := by
  induction a with
  | z => simp [norm]
  | node a n v ha hv =>
    cases v with
    | node => simp only [down,norm] at hv ⊢; omega
    | z =>
      rw [down,norm,norm]
      cases n with
      | succ => rw [keep,norm]; omega
      | zero =>
        rw [keep,expand]
        split
        · subst a; simp [norm]
        · rw [norm]; omega

theorem tower_child_norm (n t : Nat) (p : 0 < t) :
    norm (down t (tower (n+1))) = t := by
  induction n with
  | zero => cases t with
    | zero => omega
    | succ t => simp [tower,pow,down,keep,expand,inc,norm]
  | succ n ih =>
    rw [tower,pow,down,keep,expand,ite_eq_right (Stretch.tower_limit n).1,
        (Stretch.tower_limit n).2,norm,ih,norm]
    simp; omega
end ENX.Ord

namespace ENX.Stretch
open Pilot Pilot.Digit ENX.Ord
variable {x X : Rat} {r s k i l q : Nat} {a : ENX.Ord}

def Linear (x : Rat) (k : Nat) (a : ENX.Ord) :=
  ∀ {r s X i}, k ≤ r → Copy x r s X → r+s ≤ i →
    ∃ j, i+norm a ≤ j ∧ Pass X i (X-bit (r+s)) j

theorem Copy.firstChild (c : Copy x r s X) (g : Site x k) (kr : k ≤ r)
    (kl : k ≤ l) (lr : l ≤ r+1) (ql : q ≤ l)
    (low : Linear (x-bit l) q a) (room : r+s ≤ i) :
    ∃ j, i+1+norm a ≤ j ∧ Pass X i (X-bit (r+s)) j := by
  have d := c.inside g kl (i:=r+1) (by omega) lr
  obtain ⟨j,h,v⟩ := low ql d (i:=i+1) (by omega)
  rw [show l+(r+1-l+s)=r+s+1 by omega,show r+1+s=r+s+1 by omega,
      show X-bit (r+s+1)-bit (r+s+1)=X-bit (r+s) by
        have := bit_twice (r+s); grind only] at v
  obtain ⟨u,m⟩ := c.shellSite g kr 1
  exact ⟨j,h,Pass.thenPass (fun _ e => e.step u (c.limitTop g.mem) (m.finer (by omega))
    (c.mesh.finer room) (by have := bit_pos (r+s+1); grind only)) v⟩

theorem Rich.linear (h : Rich x k a) : Linear x k a := by
  induction h with
  | @zero x k g =>
    intro r s X i kr c room
    obtain ⟨u,m⟩ := c.shellSite g kr 0
    exact ⟨i,by simp [norm],fun _ e => e.above u c.top (m.finer room)
      (c.mesh.finer room) (by have := bit_pos (r+s); grind only)⟩
  | @skip x k l q a g kl lk pl ql f ih =>
    intro r s X i kr c room
    obtain ⟨j,b,v⟩ := c.firstChild g kr kl (by omega) ql ih room
    exact ⟨j,by omega,v⟩
  | @step x k a q g oa incA qk f ih =>
    intro r s X i kr c room
    obtain ⟨j,b,v⟩ := c.firstChild g kr (Nat.le_refl k) (by omega) qk ih room
    have := retain a 1
    exact ⟨j,by omega,v⟩
  | @lim x k a f g oa nz lim bounds children ih =>
    intro r s X i kr c room
    obtain ⟨j,b,v⟩ := c.firstChild g kr (Nat.le_succ k) (by omega) (Nat.le_refl _) (ih 1 (by decide)) room
    have := retain a (f 1)
    exact ⟨j,by omega,v⟩
end ENX.Stretch
