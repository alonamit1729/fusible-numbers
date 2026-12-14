import Results.Adaptive
import Results.Certificates

/-! One bounded search for the exact minimum. The bound on candidate
lengths depends only on the fractional precision. -/
namespace ENX.Sharing
open Pilot Pilot.Digit ENX.Scan ENX.Mesh

variable {x y : Rat} {k n u d : Nat} {P : Code} {V : List Rat}

theorem Exec.start_bound (e : Exec P V) (w : y ∈ V) (l : (u:Rat) ≤ y)
    (eq : y+(d:Rat) = x) :
    2*u+x.den.log2/3 ≤ P.length := by
  obtain ⟨f,_,_⟩ := e.bounds w
  have p := den_mesh (den_power (model_dyadic ((model_tree _).mpr f)))
  have z := p.add (nat_mesh d _)
  rw [eq] at z
  have a := precision_le z
  have t := e.tradeoff w
  have h : 6*u+y.den.log2 ≤ 3*P.length+2 := by
    apply Rat.natCast_le_natCast.mp
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
    grind only
  omega

def exactPlan (x : Rat) (n k : Nat) : Option (Code × Nat) :=
  let u := min n (onset k)
  let d := n-u
  (deepen (x-(d:Rat)) (2*u + k/3) (extra k-k/3)).map (fun P => (P,2*d))

theorem exactPlan_ok (h : F x) (lo : (n:Rat) ≤ x) (hi : x < (n:Rat)+1)
    (k : Nat) (hk : k=x.den.log2) :
    ∃ P, let u := min n (onset k)
         let d := n-u
         exactPlan x n k = some (P,2*d) ∧
         2*u+k/3 ≤ P.length ∧ P.length ≤ 2*u+extra k ∧
         (∃ V, Exec P ((x-(d:Rat))::V)) ∧
         Optimal (x-(d:Rat)) P.length ∧ Optimal x (P.length+2*d) := by
  let u := min n (onset k)
  let d := n-u
  let y := x-(d:Rat)
  have e : (n:Rat) = (u:Rat)+(d:Rat) := by
    rw [← Rat.natCast_add,show u+d=n by unfold d u; omega]
  have l : (u:Rat) ≤ y := by unfold y; grind only
  have r : y < (u:Rat)+1 := by unfold y; grind only
  have eq : y+(d:Rat)=x := by unfold y; grind only
  have xm : OnMesh x k := hk.symm ▸ den_mesh (den_power (model_dyadic ((model_tree _).mpr h)))
  have mesh := xm.sub (nat_mesh d _)
  have small : F y := by
    by_cases z : d=0
    · rwa [show y=x by unfold y; rw [z]; grind]
    exact (exact_tail k u).1.mp (Nat.le_trans (onset_spec k).1 (by unfold d u at *; omega)) y mesh l
  obtain ⟨⟨W,g,v⟩,b⟩ := Emit.reduceAt_ok ((model_tree _).mpr small) mesh l r
  have low : ∀ Q U, Exec Q U → y ∈ U → 2*u+k/3 ≤ Q.length :=
    fun Q U f w => hk.symm ▸ f.start_bound w l eq
  obtain ⟨P,t,⟨V,f,w⟩,o⟩ := deepen_ok (m:=extra k-k/3) low
    ⟨_,_,g,List.mem_iff_getElem?.mpr ⟨_,v⟩,by omega⟩
  have upper := o.adaptive_bound mesh l r
  refine ⟨P,?_,low _ _ f w,upper,?_,o,?_⟩
  · change (deepen y (2*u+k/3) (extra k-k/3)).map _ = _
    rw [t]; rfl
  · obtain ⟨L,hv⟩ := o.head f w
    exact ⟨L,hv ▸ f⟩
  by_cases z : d=0
  · change Optimal x (P.length+2*d)
    rw [z,Nat.mul_zero,Nat.add_zero]
    rwa [show x=y by unfold y; rw [z]; grind]
  have uu : u=onset k := by unfold d u at *; omega
  have a := (onset_spec k).2.2
  have c := Rat.natCast_lt_natCast.mpr (show 3*P.length < 8*u+3 by omega)
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at c
  have q := o.ray (by grind only) (2*d)
  rw [show y+((2*d:Nat):Rat)/2=x by rw [Rat.natCast_mul,Rat.natCast_ofNat]; grind only] at q
  exact q

def direct (x : Rat) : Option (Code × Nat) :=
  if member x then exactPlan x x.floor.toNat x.den.log2 else none

theorem direct_ok (x : Rat) :
    (direct x = none ↔ ¬ F x) ∧
    ∀ p, direct x = some p →
      p.1.length ≤ 4*extra x.den.log2 ∧
      (∃ V, Exec (expand p) (x::V)) ∧ Optimal x (p.1.length+p.2) := by
  unfold direct
  split
  next m =>
    have h := (member_iff _).mp m
    obtain ⟨l,r⟩ := unit_floor (nonneg ((model_tree _).mpr h))
    obtain ⟨P,t,_,a,⟨V,e⟩,_,o⟩ := exactPlan_ok h l r _ rfl
    rw [t]
    refine ⟨by simp [h],?_⟩
    intro p u
    cases u
    refine ⟨?_,?_,o⟩
    · dsimp only
      have := (onset_spec x.den.log2).2.1
      omega
    let d := x.floor.toNat-min x.floor.toNat (onset x.den.log2)
    have q := peak_extend e (2*d)
    change ∃ L, Exec (List.replicate (2*d) (0,0) ++ P) (x::L)
    rw [show x-(d:Rat)+((2*d:Nat):Rat)/2=x by rw [Rat.natCast_mul,Rat.natCast_ofNat]; grind only] at q
    exact q
  next m => simp [← member_iff,m]

theorem smaller_certificate (x : Rat) (b : Nat) :
    Within x b ↔ ∃ p, p.1.length ≤ 4*extra x.den.log2 ∧ check x b p = true := by
  constructor
  · intro v
    obtain ⟨Q,W,e,t,bb⟩ := v
    cases s : direct x with
    | none => exact (((direct_ok _).1.mp s) (e.bounds t).1).elim
    | some p =>
      obtain ⟨l,w,o⟩ := (direct_ok _).2 p s
      have q : extra x.den.log2 ≤ allowance x.den.log2 := by
        have h := Nat.le_trans (start_le x.den.log2) (Nat.log2_le_self _)
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ h))) _
      exact ⟨p,l,Best.accept ⟨by omega,w,o⟩ ⟨Q,W,e,t,bb⟩⟩
  rintro ⟨_,_,h⟩
  exact check_sound h
end ENX.Sharing
