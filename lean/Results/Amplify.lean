import Results.Pass
/-! Use an ordinal strictly smaller than the label on the source.
At a successor, adjacent copies compose in reverse order of depth,
exactly as required for finite iteration in the fast hierarchy. -/
namespace ENX.Stretch
open Pilot Pilot.Digit ENX.Ord

def Amplify (x : Rat) (k : Nat) (a : ENX.Ord) :=
  ∀ {b : ENX.Ord} {r s X t i}, OK b → b < a → 0 < t → norm b ≤ t →
    k ≤ r → Copy x r s X → r+s+2*t+2 ≤ i →
    ∃ j, i+2*fast b t ≤ j+2*t ∧ Pass X i (X-bit (r+s)) j

variable {x X : Rat} {k s r i j q t : Nat} {a b : ENX.Ord}

theorem fast_ge (o : OK b) (p : 0 < t) : t ≤ fast b t := by
  rw [fast_eq o p]; exact H_ge (pow_ok o) _

theorem Copy.relay (c : Copy x r s X) (g : Site x k) (kr : k ≤ r)
    (qk : q ≤ k) (lower : Amplify (x-bit k) q a)
    (o : OK b) (ba : b < a) (n : Nat) (p : 0 < t) (h : norm b ≤ t)
    (room : r+s+n+2*t+2 ≤ i) :
    ∃ j, i+2*ENX.Ord.iter (fast b) n t ≤ j+2*t ∧
      Pass (X-bit (r+s+n)) i (X-bit (r+s)) j := by
  induction n generalizing t i with
  | zero => exact ⟨i,Nat.le_refl _,fun _ f => f⟩
  | succ n ih =>
    have d := c.inside g (Nat.le_refl k) (i:=r+(n+1)) (by omega) (by omega)
    obtain ⟨u,l,v⟩ := lower o ba p h qk d (i:=i) (by omega)
    rw [show r+(n+1)+s=r+s+(n+1) by omega,
        show k+(r+(n+1)-k+s)=r+s+(n+1) by omega,
        show X-bit (r+s+(n+1))-bit (r+s+(n+1))=X-bit (r+s+n) by
          have := bit_twice (r+s+n); rw [Nat.add_succ]; grind only] at v
    have ge := fast_ge o p
    obtain ⟨j,bj,w⟩ := ih (t:=fast b t) (i:=u) (by omega) (by omega) (by omega)
    exact ⟨j,by rw [ENX.Ord.iter]; omega,v.thenPass w⟩

theorem Copy.leaveShell (c : Copy x r s X) (g : Site x k) (kr : k ≤ r)
    (n : Nat) (room : r+s+(n+1) ≤ j) :
    Pass (X-bit (r+s+(n+1))-bit (r+s+(n+1))) j (X-bit (r+s)) j := by
  have u := c.shellSite g kr n
  have v := c.shellSite g kr 0
  rw [show X-bit (r+s+(n+1))-bit (r+s+(n+1))=X-bit (r+s+n) by
        have := bit_twice (r+s+n); rw [Nat.add_succ]; grind only]
  have := bit_mono (show r+s ≤ r+s+n by omega)
  exact fun _ h => h.above v.1 u.1 (v.2.finer (by omega)) (u.2.finer (by omega))
    (by grind only)

theorem Rich.positive (h : Rich x k a) (nz : a ≠ ENX.Ord.z) : 0 < x := by
  cases h with
  | zero => contradiction
  | @skip _ _ j _ _ _ _ _ _ _ f =>
    have := nonneg f.site.mem
    have := bit_pos j
    grind only
  | @step _ k _ _ _ _ _ _ f =>
    have := nonneg f.site.mem
    have := bit_pos k
    grind only
  | @lim _ k _ _ _ _ _ _ _ f =>
    have := nonneg (f 1 (by decide)).site.mem
    have := bit_pos (k+1)
    grind only

theorem Copy.start (c : Copy x r s X) (g : Site x k) (kr : k ≤ r)
    (p : 0 < x) (room : r+s+2 ≤ i) :
    Pass X i (X-bit (r+s)) (i+2) := by
  have h := c.walk g p kr 0 2 (i:=i) (by omega)
  obtain ⟨m,v⟩ := c.shellSite g kr 2
  exact Pass.thenPass (fun _ z => z.above m c.top (v.finer room)
    (c.mesh.finer (by omega)) (by have := bit_pos (r+s+2); grind only)) h

theorem Rich.amplify (h : Rich x k a) : Amplify x k a := by
  induction h with
  | zero =>
    intro b r s X t i o ba
    exact False.elim (not_lt_zero _ ba)
  | @skip x k l q a g kl lk pl ql f ih =>
    intro b r s X t i o ba p h kr c room
    have d := c.inside g kl (i:=r+1) (by omega) (by omega)
    obtain ⟨j,w,v⟩ := ih o ba p h ql d (i:=i+1) (by omega)
    rw [show r+1+s=r+s+1 by omega,show l+(r+1-l+s)=r+s+1 by omega] at v
    have pos : 0 < x := by have := nonneg f.site.mem; have := bit_pos l; grind only
    have e := c.enterShell g pos kr 1 (i:=i) (by omega)
    have := fast_ge o p
    exact ⟨j,by omega,e.thenPass (v.thenPass (c.leaveShell g kr 0 (by omega)))⟩
  | @step x k a q g oa incA qk f ih =>
    intro b r s X t i o ba p h kr c room
    have pos : 0 < x := by have := nonneg f.site.mem; have := bit_pos k; grind only
    by_cases bz : b = z
    · subst b
      exact ⟨i+2,by rw [fast_zero]; omega,c.start g kr pos (by omega)⟩
    have nz : a ≠ z := by intro e; subst a; contradiction
    have l := down_sub 1 oa nz
    have low := down_sub t o bz
    have lt : down t b < down 1 a := by
      rcases lt_succ l.1 o (by rwa [inc_pred oa incA 1] : b < succ (down 1 a)) with u|u
      · exact trans low.2 u
      · rw [←u]; exact low.2
    rw [fast_step o bz]
    cases ib : b.inc with
    | true =>
      rw [ite_eq_left rfl]
      obtain ⟨j,w,v⟩ := c.relay g kr qk ih low.1 lt t p (norm_down h)
        (i:=i+t) (by omega)
      exact ⟨j,by omega,(c.enterShell g pos kr t (by omega)).thenPass v⟩
    | false =>
      rw [ite_eq_right (by decide)]
      obtain ⟨j,w,v⟩ := c.relay g kr qk ih low.1 lt 1 p (norm_down h)
        (i:=i+1) (by omega)
      simp only [ENX.Ord.iter] at w
      exact ⟨j,by omega,(c.enterShell g pos kr 1 (by omega)).thenPass v⟩
  | @lim x k a f g oa nz lim bounds children ih =>
    intro b r s X t i o ba p h kr c room
    have pos : 0 < x := by
      have := nonneg (children 1 (by decide)).site.mem
      have := bit_pos (k+1)
      grind only
    let n := r+(t+1)-k
    have pn : 0 < n := by unfold n; omega
    have lb := (bounds n pn).1
    have less := ENX.Ord.skip oa lim o ba (show norm b < f n by unfold n at *; omega)
    have d := c.inside g (j:=r+(t+1)) (i:=r+(t+1)) (by omega) (by omega) (Nat.le_refl _)
    have low : Amplify (x-bit (k+n)) (k+n) (down (f n) a) := ih n pn
    rw [show k+n=r+(t+1) by unfold n; omega] at low
    obtain ⟨j,w,v⟩ := low o less p h (Nat.le_refl _) d (i:=i+(t+1)) (by omega)
    rw [show r+(t+1)+s=r+s+(t+1) by omega,
        show r+(t+1)+(r+(t+1)-(r+(t+1))+s)=r+s+(t+1) by omega] at v
    have e := c.enterShell g pos kr (t+1) (i:=i) (by omega)
    have := fast_ge o p
    exact ⟨j,by omega,e.thenPass (v.thenPass (c.leaveShell g kr t (by omega)))⟩

end ENX.Stretch
