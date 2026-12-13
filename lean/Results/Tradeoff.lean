import Results.Circuits

/-! A precision penalty for straight-line programs. The bound applies
even to out-of-order programs with dead code or repeated values. -/
namespace ENX.Sharing
open Pilot Pilot.Digit ENX.Scan

variable {P : Code} {V : List Rat} {x y : Rat} {k : Nat}

def Budget (V : List Rat) (m : Nat) : Prop :=
  ∃ (a b : Rat) (k : Nat), 1 ≤ k ∧ b ≤ a ∧ a ≤ b+1/2 ∧
    4*a+2*b+(k:Rat) ≤ 3*(m:Rat)+1 ∧
    ∀ x ∈ V, OnMesh x k ∧ x ≤ a ∧ (x = a ∨ x ≤ b)

theorem Exec.budget (e : Exec P V) : Budget V P.length := by
  induction e with
  | start =>
    refine ⟨0,0,1,by decide,by decide,by grind,by simp; grind,?_⟩
    simp only [List.mem_singleton]
    rintro x rfl
    exact ⟨nat_mesh 0 1, Rat.le_refl, .inl rfl⟩
  | @gate P V i x j y t l r _ _ ih =>
    obtain ⟨a,b,k,h,ba,ab,w,v⟩ := ih
    obtain ⟨u,p,g⟩ := v x (List.mem_iff_getElem?.mpr ⟨i,l⟩)
    obtain ⟨s,q,d⟩ := v y (List.mem_iff_getElem?.mpr ⟨j,r⟩)
    let z := (x+y+1)/2
    rw [List.length_cons]
    by_cases hi : a < z
    · by_cases eq : x=y
      · have m : OnMesh z k := by
          rw [show z = x+1/2 by unfold z; grind]
          exact u.add (((OnMesh.one 0).half).finer h)
        refine ⟨z,a,k,h,Rat.le_of_lt hi,by unfold z; grind,?_,?_⟩
        · rw [Rat.natCast_add,Rat.natCast_ofNat]
          unfold z; grind
        intro t ht
        rcases List.mem_cons.mp ht with rfl|old
        · exact ⟨m,Rat.le_refl,.inl rfl⟩
        have := v _ old
        exact ⟨this.1,by grind only,.inr this.2.1⟩
      · have xy : x+y ≤ a+b := by grind only
        refine ⟨z,a,k+1,by omega,Rat.le_of_lt hi,by unfold z; grind,?_,?_⟩
        · rw [Rat.natCast_add,Rat.natCast_add,Rat.natCast_ofNat]
          unfold z; grind
        intro t ht
        rcases List.mem_cons.mp ht with rfl|old
        · exact ⟨((u.add s).add (.one _)).half,Rat.le_refl,.inl rfl⟩
        have := v _ old
        exact ⟨this.1.finer (by omega),by grind only,.inr this.2.1⟩
    · refine ⟨a,a,k+1,by omega,Rat.le_refl,by grind,?_,?_⟩
      · rw [Rat.natCast_add,Rat.natCast_add,Rat.natCast_ofNat]; grind
      intro t ht
      rcases List.mem_cons.mp ht with rfl|old
      · have le : z ≤ a := Rat.not_lt.mp hi
        exact ⟨((u.add s).add (.one _)).half,le,.inr le⟩
      have := v _ old
      exact ⟨this.1.finer (by omega),this.2.1,.inr this.2.1⟩

theorem Exec.tradeoff (e : Exec P V) (v : x ∈ V) :
    6*x+(x.den.log2:Rat) ≤ 3*(P.length:Rat)+2 := by
  obtain ⟨a,b,k,_,_,ab,w,u⟩ := e.budget
  obtain ⟨m,l,_⟩ := u _ v
  have := Rat.natCast_le_natCast.mpr (precision_le m)
  grind

def Optimal (x : Rat) (m : Nat) : Prop :=
  (∃ P V, Exec P V ∧ x ∈ V ∧ P.length = m) ∧
  ∀ P V, Exec P V → x ∈ V → m ≤ P.length

/-- The two latest registers supply the next gate. -/
def zig : Nat → Rat
  | 0 => 0
  | 1 => 1/2
  | i+2 => (zig (i+1)+zig i+1)/2

theorem zig_step (i : Nat) :
    1/4 ≤ zig (i+1)-zig i ∧ zig (i+1)-zig i ≤ 1/2 ∧
    4*zig (i+1)+2*zig i = 2*(i:Rat)+2 := by
  induction i with
  | zero => simp [zig]; grind
  | succ i ih =>
    rw [zig,Rat.natCast_add,Rat.natCast_ofNat]
    grind

theorem zig_code (i : Nat) :
    ∃ P L, Exec P (zig (i+1)::zig i::L) ∧ P.length = i+1 := by
  induction i with
  | zero =>
    have h : [(0:Rat)][0]? = some 0 := rfl
    rw [show zig (0+1)=(0+0+1)/2 by simp [zig]; grind]
    exact ⟨[(0,0)],[],.gate .start h h (by grind) (by grind),rfl⟩
  | succ i ih =>
    obtain ⟨P,L,e,q⟩ := ih
    have := zig_step i
    rw [zig]
    exact ⟨(0,1)::P,zig i::L,.gate e rfl rfl (by grind) (by grind),by simp [q]⟩

theorem zig_pair (i : Nat) : OnMesh (zig i) i ∧ OnMesh (zig (i+1)) (i+1) := by
  induction i with
  | zero => exact ⟨nat_mesh 0 0,(OnMesh.one 0).half⟩
  | succ i ih =>
    refine ⟨ih.2,?_⟩
    rw [zig]
    exact ((ih.2.add (ih.1.finer (by omega))).add (.one _)).half

theorem zig_mesh (i : Nat) : OnMesh (zig i) i := (zig_pair i).1

theorem zig_off (i : Nat) : ¬ OnMesh (zig (i+1)) i := by
  induction i with
  | zero =>
    intro h
    have t := h.minimal (by simp [zig]; grind)
    rw [bit, show zig (0+1)=1/2 by rfl] at t; grind
  | succ i ih =>
    intro h
    have := (h.twice.sub (zig_mesh i)).sub (.one _)
    rw [zig,show 2*((zig (i+1)+zig i+1)/2)-zig i-1=zig (i+1) by grind] at this
    exact ih this

theorem zig_optimal (i n : Nat) :
    let z := zig (i+1)+(n:Rat)
    z.den.log2 = i+1 ∧ Optimal z (i+1+2*n) := by
  intro z
  obtain ⟨P,L,e,q⟩ := zig_code i
  obtain ⟨Q,W,g,l,u⟩ := e.translate (x:=zig (i+1)) (by simp) n
  have m : OnMesh z (i+1) := (zig_mesh _).add (nat_mesh n _)
  have d : z.den.log2 = i+1 := by
    have le := precision_le m
    have off := zig_off i
    by_cases a : z.den.log2 ≤ i
    · have w := ((den_mesh (den_power (show Dyadic z from ⟨_,m⟩))).finer a).sub (nat_mesh n i)
      rw [show z-(n:Rat)=zig (i+1) by unfold z; grind] at w
      contradiction
    omega
  refine ⟨d,⟨_,_,g,u,by rw [l,q]⟩,?_⟩
  intro T U b v
  have bound := b.tradeoff v
  rw [d,Rat.natCast_add,Rat.natCast_ofNat] at bound
  have a := zig_step i
  by_cases s : T.length ≤ i+2*n
  · have le := Rat.natCast_le_natCast.mpr s
    rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at le
    unfold z at bound
    grind
  omega

/-- An asymptotic 4/3 separation of two minima. -/
theorem separation (r : Nat) :
    let x := zig (6*r+2)+(r:Rat)
    Attains x (6*r+2) ∧ (∀ h, Attains x h → 6*r+2 ≤ h) ∧
      Optimal x (8*r+2) := by
  intro x
  obtain ⟨d,a⟩ := zig_optimal (6*r+1) r
  have step := zig_step (6*r+1)
  refine ⟨?_,?_,by rw [show 8*r+2=6*r+1+1+2*r by omega]; exact a⟩
  · apply top_strip (k:=6*r+1) ((zig_mesh _).add (nat_mesh r _))
    all_goals
      simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at step ⊢
      grind
  · rintro h ⟨t,_,e,q⟩
    have mesh := (tree_bounds t).1
    rw [e,q] at mesh
    exact Nat.le_trans (Nat.le_of_eq d.symm) (precision_le mesh)
end ENX.Sharing
