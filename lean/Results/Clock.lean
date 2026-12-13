import Results.Payment
import Results.Rational

namespace ENX.Search
open Pilot Pilot.Digit Scan

def Stored (a : Option Rat) (i : Nat) := ∀ z, a = some z → OnMesh z i
def extra : Frame → Nat
  | .call _ => 0
  | _ => 1

variable {i j c L q : Nat} {r y x b z : Rat} {a : Option Rat}

theorem Stored.later (h : Stored a i) (le : i ≤ j) : Stored a j :=
  fun _ e => (h _ e).finer le

/-- A pending minimum is allowed one more place than the already
returned children. At restart only its precision needs that extra place. -/
def Held (i : Nat) : Frame → Prop
  | .call _ => True
  | .loop _ _ a => Stored a (i+1)
  | .first _ _ a x => Stored a (i+1) ∧ OnMesh x i
  | .second _ x a b => Stored a (i+1) ∧ OnMesh x i ∧ OnMesh b i

theorem held_update (h : Stored a (i+1)) (mx : OnMesh x i) (mb : OnMesh b i) :
    OnMesh (update a x b) (i+1) := by
  have m := ((mx.add mb).add (OnMesh.one _)).half
  cases a with
  | none => exact m
  | some t =>
    simp only [update]
    split
    · exact m
    · exact h t rfl

theorem Run.mesh {f} (g : Run true f z c) :
    ∀ i, Held i f → OnMesh z (i+c+extra f) := by
  induction g with
  | base => exact fun _ _ => OnMesh.integer 0 _
  | start _ _ ih =>
    intro i _
    exact (ih i (by simp [Held,Stored])).finer (by simp [extra]; omega)
  | @left r y x d a z e _ _ il ir =>
    intro i m
    exact (ir (i+d) ⟨Stored.later m (by omega),il i trivial⟩).finer (by simp [extra]; omega)
  | exactL h => simp [Hit] at h
  | @right r y x b d a z e _ _ _ il ir =>
    intro i m
    exact (ir (i+d) ⟨m.1.later (by omega),m.2.finer (by omega),il i trivial⟩).finer
      (by simp [extra]; omega)
  | exactR h => simp [Hit] at h
  | stop =>
    intro i m
    exact held_update m.1 m.2.1 m.2.2
  | more _ _ _ ih =>
    intro i m
    apply ih i
    intro w eq
    cases eq
    exact held_update m.1 m.2.1 m.2.2

theorem Run.precision (g : Run true (.call r) z c) : OnMesh z c := by
  simpa [extra] using g.mesh 0 trivial



theorem root_mesh (r : Rat) : OnMesh (r*(r.den:Rat)) 0 := by
  have e := Rat.num_divInt_den r
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at e
  refine ⟨r.num,?_⟩
  conv => lhs; lhs; rw [← e]
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr r.den_pos)),bit,Rat.mul_one]

theorem scale_mesh (m : OnMesh x j) (q : Nat) : OnMesh (x*(q:Rat)) j := by
  obtain ⟨n,e⟩ := m
  exact ⟨n*q,by rw [e,Rat.intCast_mul,Rat.intCast_natCast]; grind⟩

theorem query_grid (mr : OnMesh (r*(q:Rat)) j) (my : OnMesh (y*(q:Rat)) j) :
    OnMesh (query r y*(q:Rat)) j := by
  rw [show query r y*(q:Rat) = r*q+r*q-y*q-q by unfold query; grind]
  exact ((mr.add mr).sub my).sub (nat_mesh q _)

theorem scaled_bit (L j : Nat) : bit (L+j)*((2^L:Nat):Rat) = bit j := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.succ_add,Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat,← ih]
    have := bit_twice (L+j)
    grind

theorem separation (mq : OnMesh (x*(q:Rat)) j) (p : 0 < x)
    (pq : 0 < q) (bound : q ≤ 2^L) : bit (L+j) ≤ x := by
  have h := Rat.natCast_pos.mpr pq
  have m := mq.minimal (Rat.mul_pos p h)
  apply Rat.le_of_mul_le_mul_right _ h
  have l := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr bound)
    (Rat.le_of_lt (bit_pos (L+j)))
  rw [scaled_bit] at l
  exact Rat.le_trans l m

theorem first_cap (p : 0 ≤ r) (l : r-1/2 < y) :
    ∃ t, Model t ∧ query r y < t ∧ t ≤ r ∧ OnMesh t 1 := by
  obtain ⟨u,h⟩ := unit_floor p
  have m := integer_model r.floor.toNat
  have grid := nat_mesh r.floor.toNat 0
  unfold query
  by_cases e : (r.floor.toNat:Rat)+1/2 ≤ r
  · exact ⟨_,join m m (by grind only) (by grind only),by grind only,by grind only,
      ((grid.add grid).add (OnMesh.one _)).half⟩
  · exact ⟨_,m,by grind only,u,nat_mesh _ _⟩

theorem second_cap (m : Model x) (lo : r-1 < x) (hi : x ≤ r)
    (mr : OnMesh (r*(q:Rat)) j) (mx : OnMesh x j) (pq : 0 < q) (bound : q ≤ 2^L) :
    ∃ t, Model t ∧ query r x < t ∧ t ≤ r ∧ OnMesh t (L+j) := by
  have p : 0 < x+1-r := by grind only
  obtain ⟨d,_,l,h⟩ := band (k:=0) p (by rw [bit]; grind only)
  have md : OnMesh ((x+1-r)*(q:Rat)) j := by
    rw [show (x+1-r)*(q:Rat) = (x+1)*q-r*q by grind]
    exact (scale_mesh (mx.add (OnMesh.one _)) q).sub mr
  have le := separation md p pq bound
  have dl : d ≤ L+j := by
    by_cases e : L+j < d
    · have := bit_lt e
      grind only
    · omega
  have := bit_twice d
  unfold query
  exact ⟨_,shift m d,by grind only,by grind only,
    ((mx.finer (show j ≤ L+j by omega)).add (OnMesh.one _)).sub ((OnMesh.bit_self d).finer dl)⟩
end ENX.Search
