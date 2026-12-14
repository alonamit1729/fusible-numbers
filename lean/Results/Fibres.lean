import Results.MissSpectrum
/-! Counts of rejected grid inputs grouped by their strict successor.
Enumeration means a strictly increasing list indexed by Fin n with
the prescribed range, so the size assertion includes uniqueness. -/
namespace ENX.Scan.Fibres
open Pilot Pilot.Digit
variable {a x : Rat} {i k j r : Nat}

def Miss (y x : Rat) := 0 ≤ x ∧ ¬ ENX.F x ∧ strict x = y

theorem interior (g : Gap a i) :
    Miss (a+bit (i+1)) x ↔ a < x ∧ x < a+bit (i+1) := by
  constructor
  · rintro ⟨_,m,e⟩
    have b := strict_ok x
    rw [e] at b
    have u : x < a → a+bit (i+1) ≤ a := b.2.2 a g.1.2.1
    have t := bit_pos (i+1)
    have ne : x ≠ a := fun l => m (l.symm ▸ (model_tree a).mp g.1.2.1)
    exact ⟨by grind only,b.2.1⟩
  · rintro ⟨l,u⟩
    exact ⟨Rat.le_trans (nonneg g.1.2.1) (Rat.le_of_lt l),
      fun m => Rat.not_le.mpr u (g.1.le ((model_tree _).mpr m) l),
      (gap_depth g (Rat.le_of_lt l) u).1⟩

def tick (a : Rat) (k j : Nat) := a+(j:Rat)*bit k

theorem order {u : Nat} : tick a k j < tick a k u ↔ j < u := by
  unfold tick
  have h := (Rat.mul_lt_mul_right (a:=(j:Rat)) (b:=(u:Rat)) (bit_pos k)).trans Rat.natCast_lt_natCast
  grind only

theorem scale (a : Rat) (d r : Nat) : tick a (d+r) (2^r) = a+bit d := by
  induction r with
  | zero => simp [tick,Rat.one_mul]
  | succ r ih =>
    unfold tick at *
    rw [Nat.pow_succ,Nat.mul_two,Rat.natCast_add,Rat.add_mul,← Rat.mul_add,← Nat.add_assoc,bit_twice]
    exact ih

theorem mesh_tick (h : OnMesh a k) (j : Nat) : OnMesh (tick a k j) k :=
  h.add ⟨(j:Int),by rw [Rat.intCast_natCast]⟩

theorem index (h : OnMesh a k) (m : OnMesh x k) (l : a < x) :
    ∃ j : Nat, 0 < j ∧ x = tick a k j := by
  obtain ⟨z,e⟩ := m.sub h
  have p : (0:Int) < z := by
    rw [← Rat.intCast_lt_intCast,← Rat.mul_lt_mul_right (bit_pos k),
      Rat.intCast_zero,Rat.zero_mul,← e]
    grind only
  refine ⟨z.toNat,by omega,?_⟩
  rw [← Int.toNat_of_nonneg (Int.le_of_lt p),Rat.intCast_natCast] at e
  unfold tick
  grind only

theorem on_grid (g : Gap a i) :
    Miss (a+bit (i+1)) x ∧ OnMesh x (i+1+r) ↔
    ∃ j : Nat, 0 < j ∧ j < 2^r ∧ x = tick a (i+1+r) j := by
  rw [interior g]
  have z : tick a (i+1+r) 0 = a := by simp [tick,Rat.zero_mul,Rat.add_zero]
  constructor
  · rintro ⟨⟨l,u⟩,m⟩
    obtain ⟨j,p,e⟩ := index (g.2.finer (by omega)) m l
    exact ⟨j,p,order.mp (by rw [← e,scale]; exact u),e⟩
  · rintro ⟨j,p,q,rfl⟩
    exact ⟨⟨by have v := (order (a:=a) (k:=i+1+r)).mpr p; rw [z] at v; exact v,
      by rw [← scale a (i+1) r]; exact order.mpr q⟩,mesh_tick (g.2.finer (by omega)) _⟩

def Lists (P : Rat → Prop) (n : Nat) (f : Fin n → Rat) :=
  (∀ j u, j.val < u.val → f j < f u) ∧ ∀ x, P x ↔ ∃ j, x = f j

theorem count (g : Gap a i) (r : Nat) :
    Lists (fun x => Miss (a+bit (i+1)) x ∧ OnMesh x (i+1+r))
      (2^r-1) (fun j => tick a (i+1+r) (j.val+1)) := by
  refine ⟨fun j u l => order.mpr (Nat.succ_lt_succ l),fun x => ?_⟩
  dsimp only
  rw [on_grid g]
  constructor
  · rintro ⟨j,p,l,e⟩
    exact ⟨⟨j-1,by omega⟩,by simpa [Nat.sub_add_cancel p] using e⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j.val+1,by omega,by omega,rfl⟩

theorem even (a : Rat) (k j : Nat) : tick a (k+1) (2*j) = tick a k j := by
  unfold tick
  rw [Nat.two_mul,Rat.natCast_add,Rat.add_mul,← Rat.mul_add,bit_twice]

theorem even_den (h : OnMesh a k) : (tick a (k+1) (2*j)).den ≠ 2^(k+1) := by
  rw [even]
  intro u
  have l := precision_le (mesh_tick h j)
  rw [u,Nat.log2_two_pow] at l
  omega

theorem odd_den (h : OnMesh a k) : (tick a (k+1) (2*j+1)).den = 2^(k+1) := by
  let x := tick a (k+1) (2*j+1)
  have m : OnMesh x (k+1) := mesh_tick (h.finer (by omega)) _
  have d := den_power (show Dyadic x from ⟨_,m⟩)
  have l := precision_le m
  have s : x - tick a k j = bit (k+1) := by
    rw [← even a k j]
    unfold x tick
    rw [Rat.natCast_add,show ((1:Nat):Rat)=1 from rfl,Rat.add_mul,Rat.one_mul]
    grind only
  have e : x.den.log2 = k+1 := by
    by_cases u : x.den.log2 ≤ k
    · have w := ((den_mesh d).finer u).sub (mesh_tick h j)
      rw [s] at w
      exact False.elim (Rat.not_le.mpr (bit_lt (Nat.lt_succ_self k)) (w.minimal (bit_pos _)))
    omega
  rw [e] at d
  exact d

theorem exact_count (g : Gap a i) (r : Nat) :
    Lists (fun x => Miss (a+bit (i+1)) x ∧ x.den = 2^(i+1+r+1))
      (2^r) (fun j => tick a (i+1+r+1) (2*j.val+1)) := by
  refine ⟨fun j u l => order.mpr (by omega),fun x => ?_⟩
  dsimp only
  have h : OnMesh a (i+1+r) := g.2.finer (by omega)
  have g1 := on_grid (x:=x) (r:=r+1) g
  rw [← Nat.add_assoc,Nat.pow_succ] at g1
  constructor
  · rintro ⟨m,e⟩
    obtain ⟨j,_,q,eq⟩ := g1.mp ⟨m,den_mesh e⟩
    have ne : j ≠ 2*(j/2) := by
      intro z
      rw [eq,z] at e
      exact even_den h e
    refine ⟨⟨j/2,by omega⟩,?_⟩
    dsimp only
    exact eq.trans (congrArg (tick a _) (by omega))
  · rintro ⟨j,rfl⟩
    exact ⟨(g1.mpr ⟨_,by omega,by omega,rfl⟩).1,odd_den h⟩
end ENX.Scan.Fibres
