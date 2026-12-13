import Results.DescentBudget

/-! A comparison between the digit budgets at the two ends of an
interval. A pass is valid for every final position L, so passes compose. -/
namespace ENX.Stretch
open Pilot Pilot.Digit ENX.Ord

def Pass (x : Rat) (i : Nat) (y : Rat) (j : Nat) :=
  ∀ L, Pays y j L → Pays x i L

variable {x y z X : Rat} {i j k r s n : Nat}

theorem Pass.thenPass (h : Pass x i y j) (g : Pass y j z k) : Pass x i z k :=
  fun _ p => h _ (g _ p)

/-- A strictly interior deficit carries a limit through a copy.
The top, at deficit zero, is also allowed. -/
theorem Copy.liftLimit (c : Copy x r s X) {d : Rat} (lo : 0 ≤ d) (hi : d < bit r)
    (u : Limit Model (x+1-d)) : Limit Model (X-d*bit s) := by
  intro t e
  have a := bit_pos s
  have b : d < (X-t)/bit s := (Rat.lt_div_iff a).mpr (by grind only)
  let q := min (bit r) ((X-t)/bit s)
  have l : d < q := by unfold q; grind
  obtain ⟨v,m,y,w⟩ := u (x+1-q) (by grind only)
  have y' : x+1-v < q := by grind only
  have g : x+1-v < (X-t)/bit s := by unfold q at y'; grind
  have h := (Rat.lt_div_iff a).mp g
  have f := (Rat.mul_lt_mul_right a).mpr (show d < x+1-v by grind only)
  have b := c.maps (x+1-v) (by grind only) (by unfold q at y'; grind)
    (by rwa [show x+1-(x+1-v)=v by grind only])
  exact ⟨_,b,by grind only,by grind only⟩

theorem Copy.limitTop (c : Copy x r s X) (m : Model x) : Limit Model X := by
  have h := c.liftLimit (Rat.le_refl (a:=0)) (bit_pos r)
    (by rw [show x+1-0=x+1 by grind only]; exact wall_limit m)
  rwa [show X-0*bit s=X by grind] at h

theorem Copy.limitShell (c : Copy x r s X) (g : Site x k) (p : 0 < x)
    (kr : k ≤ r) (l : 0 < n) : Limit Model (X-bit (r+s+n)) := by
  rw [show r+s+n=r+n+s by omega,bit_mul]
  exact c.liftLimit (Rat.le_of_lt (bit_pos _)) (bit_lt (by omega))
    (shifted_limit g.mem (g.mesh.finer (by omega)) p)

theorem Copy.shellSite (c : Copy x r s X) (g : Site x k)
    (kr : k ≤ r) (n : Nat) :
    Model (X-bit (r+s+n)) ∧ OnMesh (X-bit (r+s+n)) (r+s+n) := by
  refine ⟨?_, (c.mesh.finer (by omega)).sub (OnMesh.bit_self _)⟩
  rw [show r+s+n=r+n+s by omega]
  exact c.point g.mem (g.mesh.finer kr) (by omega)

/-- Walk from shell n+m to shell n, spending m consecutive positions. -/
theorem Copy.walk (c : Copy x r s X) (g : Site x k) (p : 0 < x)
    (kr : k ≤ r) (n m : Nat) (room : r+s+(n+m) ≤ i) :
    Pass (X-bit (r+s+(n+m))) i (X-bit (r+s+n)) (i+m) := by
  induction m generalizing i with
  | zero => exact fun _ h => h
  | succ m ih =>
    rw [show i+(m+1)=i+1+m by omega]
    refine Pass.thenPass ?_ (ih (i:=i+1) (by omega))
    obtain ⟨a,b⟩ := c.shellSite g kr (n+m)
    have d := (c.shellSite g kr (n+(m+1))).2
    have e := bit_lt (show r+s+(n+m)<r+s+(n+(m+1)) by omega)
    exact fun _ h => h.step a (c.limitShell g p kr (by omega))
      (b.finer (by omega)) (d.finer room) (by grind only)

theorem Copy.enterShell (c : Copy x r s X) (g : Site x k) (p : 0 < x)
    (kr : k ≤ r) (m : Nat) (room : r+s+2*m ≤ i) :
    Pass X i (X-bit (r+s+m)) (i+m) := by
  refine Pass.thenPass ?_ (c.walk (i:=i) g p kr m m (by omega))
  obtain ⟨a,b⟩ := c.shellSite g kr (m+m)
  exact fun _ h => h.above a c.top (b.finer (by omega)) (c.mesh.finer (by omega))
    (by have := bit_pos (r+s+(m+m)); grind only)

end ENX.Stretch
