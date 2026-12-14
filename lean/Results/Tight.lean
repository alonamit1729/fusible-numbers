import Results.SmallCode

namespace ENX.Sharing
open Pilot Pilot.Digit ENX.Scan ENX.Mesh
variable {x : Rat} {n m k : Nat}

def base (k : Nat) := 3*overhead k / 2

theorem base_bounds (k : Nat) :
    Mesh.start k ≤ base k ∧ 2*base k ≤ 3*overhead k ∧ 3*overhead k < 2*base k+3 := by
  have := Nat.le_trans (start_le k) (Nat.log2_le_self _)
  have := (overhead_bounds k).1
  unfold base
  omega

theorem Optimal.tail (o : Optimal x m) (mesh : OnMesh x k) (lo : (n:Rat) ≤ x)
    (hi : x < (n:Rat)+1) (large : base k ≤ n) (d : Nat) :
    Optimal (x+(d:Rat)/2) (m+d) := by
  have := (o.quadratic mesh lo hi).2
  have := (base_bounds k).2.2
  have v := Rat.natCast_lt_natCast.mpr (show 3*m < 8*n+3 by omega)
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at v
  exact o.ray (by grind only) d

/-- Write out the small part only. Iterative deepening begins at the
precision and magnitude lower bound, with the quadratic cap. -/
def tight (x : Rat) : Option (Code × Nat) :=
  if member x then
    let k := x.den.log2
    let n := x.floor.toNat
    let u := min n (base k)
    let d := n-u
    (deepen (x-(d:Rat)) (2*u+k/3) (overhead k-k/3)).map (fun P => (P,2*d))
  else none

theorem tight_ok (x : Rat) :
    (tight x = none ↔ ¬ F x) ∧
    ∀ p, tight x = some p →
      p.1.length ≤ 4*overhead x.den.log2 ∧
      (∃ V, Exec (expand p) (x::V)) ∧ Optimal x (p.1.length+p.2) := by
  unfold tight
  split
  next t =>
    have h := (member_iff _).mp t
    have a := (model_tree _).mpr h
    obtain ⟨lo,hi⟩ := unit_floor (nonneg a)
    let n := x.floor.toNat
    let k := x.den.log2
    let u := min n (base k)
    let d := n-u
    let y := x-(d:Rat)
    have e : (n:Rat)=(u:Rat)+(d:Rat) := by rw [← Rat.natCast_add,show u+d=n by unfold d u; omega]
    have l : (u:Rat) ≤ y := by unfold y; unfold n at e; grind only
    have r : y < (u:Rat)+1 := by unfold y; unfold n at e; grind only
    have eq : y+(d:Rat)=x := by unfold y; grind only
    have mesh : OnMesh y k := (den_mesh (den_power (model_dyadic a))).sub (nat_mesh d _)
    have alt : d=0 ∨ u=base k := by unfold d u; omega
    have small : Model y := by
      rcases alt with z|z
      · rwa [show y=x by unfold y; rw [z]; grind]
      exact (model_tree _).mpr ((exact_tail k u).1.mp (by rw [z]; exact (base_bounds k).1) y mesh l)
    obtain ⟨W,g,v⟩ := (Emit.reduceAt_ok small mesh l r).1
    have b := Emit.reduced_cost small mesh l r
    have low : ∀ Q U, Exec Q U → y ∈ U → 2*u+k/3 ≤ Q.length :=
      fun Q U f w => f.start_bound w l eq
    obtain ⟨P,w,⟨V,f,v'⟩,o⟩ := deepen_ok (m:=overhead k-k/3) low
      ⟨_,_,g,List.mem_iff_getElem?.mpr ⟨_,v⟩,by omega⟩
    change ((deepen y (2*u+k/3) (overhead k-k/3)).map (fun P => (P,2*d)) = none ↔ _) ∧
      ∀ p, (deepen y (2*u+k/3) (overhead k-k/3)).map (fun P => (P,2*d)) = some p → _
    rw [w]
    refine ⟨by simp [h],?_⟩
    intro p u'
    cases u'
    have out : y+((2*d:Nat):Rat)/2 = x := by rw [Rat.natCast_mul,Rat.natCast_ofNat]; grind only
    refine ⟨?_,?_,?_⟩
    · change P.length ≤ 4*overhead k
      have := (base_bounds k).2.1
      have := (o.quadratic mesh l r).2
      have : u ≤ base k := Nat.min_le_right _ _
      omega
    · obtain ⟨L,rfl⟩ := o.head f v'
      have q := peak_extend f (2*d)
      rw [out] at q
      exact q
    · change Optimal x (P.length+2*d)
      rcases alt with z|z
      · rw [z,Nat.mul_zero,Nat.add_zero]
        rwa [show x=y by unfold y; rw [z]; grind]
      rw [← out]
      exact o.tail mesh l r (Nat.le_of_eq z.symm) _
  next t => simp [← member_iff,t]

theorem quadratic_certificate (x : Rat) (b : Nat) :
    Within x b ↔ ∃ p, p.1.length ≤ 4*overhead x.den.log2 ∧ check x b p = true := by
  constructor
  · rintro ⟨Q,W,e,t,bb⟩
    cases s : tight x with
    | none => exact (((tight_ok _).1.mp s) (e.bounds t).1).elim
    | some p =>
      obtain ⟨l,w,o⟩ := (tight_ok _).2 p s
      have q : extra x.den.log2 ≤ allowance x.den.log2 := by
        have h := Nat.le_trans (start_le x.den.log2) (Nat.log2_le_self _)
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ h))) _
      have := (overhead_bounds x.den.log2).2.2.1
      exact ⟨p,l,Best.accept ⟨by omega,w,o⟩ ⟨Q,W,e,t,bb⟩⟩
  rintro ⟨_,_,h⟩
  exact check_sound h
end ENX.Sharing
