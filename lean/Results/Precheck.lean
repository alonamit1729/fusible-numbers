import Results.Iterated

/-! Stop before building the initial heap when the iterated length
test proves that the entire thin grid is fusible. -/
namespace ENX.Scan.Flat.Star
open Pilot.Digit ENX.Binary
variable {t : Rat} {w N : Nat} {m : Mode}

def limit (k : Nat) := Mesh.depth (k+1)+3

theorem limit_mono {j k : Nat} (l : j ≤ k) : limit j ≤ limit k :=
  Nat.add_le_add_right (Mesh.depth_mono (Nat.succ_le_succ l)) _

def Small (t : Rat) (a : Ticket) :=
  ∀ s j, a.path = some (s,j) → t.floor.toNat < limit j

def canSkip (m : Mode) (t : Rat) (w : Nat) : Bool :=
  match m with
  | .strict => false
  | _ => decide (0 ≤ t.num) && decide (t.den = 2^t.den.log2) &&
      decide (Mesh.cutoff t.den.log2 ≤ (setup w t.num.toNat t.den).quot)

open Fast (immediate)

def ticket (m : Mode) (t : Rat) (w : Nat) (h : Input t w) : Ticket :=
  if canSkip m t w then immediate t else ask m t w h

theorem skip_iff (h : Input t w) :
    canSkip m t w = true ↔ m ≠ .strict ∧ 0 ≤ t ∧ t.den = 2^t.den.log2 ∧
      Mesh.cutoff t.den.log2 ≤ t.floor.toNat := by
  by_cases p : 0 ≤ t
  · cases m <;> simp [canSkip,h.start p,p,Rat.num_nonneg.mpr p]
  · have a := mt Rat.num_nonneg.mp p
    cases m <;> simp [canSkip,p,a]

theorem skip_mem (h : Input t w) (e : canSkip m t w = true) :
    0 ≤ t ∧ desired m t = t ∧ ENX.F t := by
  obtain ⟨l,p,d,q⟩ := (skip_iff h).mp e
  have mem := (Mesh.exact_tail t.den.log2 t.floor.toNat).1.mp
    (Nat.le_trans (Mesh.cutoff_ok _) q) _ (den_mesh d) (unit_floor p).1
  refine ⟨p,?_,mem⟩
  have g : grid t t.den.log2 = t := by
    simpa only [desired,ite_eq_left d] using (membership_answer t).mpr mem
  cases m with
  | strict => exact False.elim (l rfl)
  | weak => simpa only [desired,ceiling,ite_eq_left d] using g
  | membership => exact (membership_answer t).mpr mem

theorem strict_small (p : 0 ≤ t) (h : Input t w) :
    Small t (askStrict t w p h) := by
  rw [askStrict_eq]
  intro s j e
  simp only [finishRow,Option.some.injEq,Prod.mk.injEq] at e
  rw [← e.2]
  rw [next_eq]; exact Mesh.strict_cut t p

theorem grid_small (p : 0 ≤ t) (d : t.floor.toNat < Mesh.cutoff t.den.log2) (w : Nat) :
    Small t (askGrid t w p) := by
  intro s j e
  unfold askGrid at e
  dsimp only at e
  split at e
  · cases e
  · simp only [finishRow,Option.some.injEq,Prod.mk.injEq] at e
    rw [← e.2]
    exact Nat.lt_of_lt_of_le d (Nat.le_trans (Mesh.cutoff_le _)
      (Nat.add_le_add_right (Mesh.depth_mono (Nat.le_succ _)) _))

theorem fallback_small (h : Input t w) (e : ¬ canSkip m t w = true) :
    Small t (ask m t w h) := by
  rw [skip_iff h] at e
  unfold ask
  split
  next r =>
    have p := Rat.num_nonneg.mp r
    cases m with
    | strict => exact strict_small p h
    | membership =>
      simp only
      split
      next d => exact grid_small p (Nat.lt_of_not_le (fun l => e ⟨by simp,p,d,l⟩)) _
      next => intro _ _ g; cases g
    | weak =>
      simp only
      split
      next d => exact grid_small p (Nat.lt_of_not_le (fun l => e ⟨by simp,p,d,l⟩)) _
      next => exact strict_small p h
  next => intro _ _ g; cases g

theorem spec (m : Mode) (h : Input t w) :
    let r := ticket m t w h
    r.Is (desired m t) ∧ Trace t w (size m t w) r ∧ Small t r := by
  simp only [ticket]
  split
  next e =>
    obtain ⟨p,d,_⟩ := skip_mem h e
    rw [d]
    exact ⟨⟨Int.toNat_of_nonneg (Rat.num_nonneg.mpr p),rfl⟩,
      ⟨Nat.zero_le _,fun _ _ g => by cases g⟩,fun _ _ g => by cases g⟩
  next e => exact ⟨(ask_spec m h).1,(ask_spec m h).2,fallback_small h e⟩
end ENX.Scan.Flat.Star
