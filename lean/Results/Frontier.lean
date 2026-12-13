import Results.Tradeoff

/-! Maximum output under simultaneous size and precision constraints.
Self-fusions can be moved to the end for the purpose of this extremum. -/
namespace ENX.Sharing
open Pilot Pilot.Digit ENX.Scan
variable {P : Code} {V : List Rat} {x : Rat} {m i : Nat}

/-- Upper envelopes for the two largest distinct values. -/
def cap (m k : Nat) : Rat := zig k + ((m:Rat)-(k:Rat))/2

theorem cap_step (m i : Nat) :
    cap (m+1) (i+2) = (cap m (i+1)+(cap m i-1/2)+1)/2 ∧
    cap (m+1) (i+1)-1/2 = cap m (i+1) ∧
    cap (m+1) i-1/2 = cap m i ∧
    cap m (i+1) ≤ cap m i := by
  have := zig_step i
  unfold cap
  rw [zig]
  simp only [Rat.natCast_add,Rat.natCast_ofNat]
  grind

theorem cap_le (m : Nat) {i j : Nat} (le : i ≤ j) : cap m j ≤ cap m i := by
  induction le with
  | refl => exact Rat.le_refl
  | step l ih => exact Rat.le_trans (cap_step m _).2.2.2 ih

def Envelope (V : List Rat) (m : Nat) :=
  ∃ i : Nat, ∀ t ∈ V, OnMesh t (i+1) ∧ t ≤ cap m (i+1) ∧
    (t ≤ cap m i-1/2 ∨ ∀ u ∈ V, u ≤ cap m i-1/2 ∨ u=t)

theorem Exec.envelope (e : Exec P V) : Envelope V P.length := by
  induction e with
  | start =>
    refine ⟨0,?_⟩
    simp only [List.mem_singleton,List.length_nil]
    rintro t rfl
    refine ⟨nat_mesh 0 1,?_,.inr (by simp)⟩
    simp [cap,zig]; grind
  | @gate P V l s j t e f g _ _ ih =>
    obtain ⟨i,h⟩ := ih
    have vs := List.mem_iff_getElem?.mpr (show ∃ k, V[k]? = some s from ⟨l,f⟩)
    have vt := List.mem_iff_getElem?.mpr (show ∃ k, V[k]? = some t from ⟨j,g⟩)
    obtain ⟨ms,bs,ds⟩ := h s vs
    obtain ⟨mt,bt,dt⟩ := h t vt
    obtain ⟨c,d,b,a⟩ := cap_step P.length i
    rw [List.length_cons]
    by_cases eq : s=t
    · refine ⟨i,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with eq'|v
      · subst z
        rw [show (s+t+1)/2=s+1/2 by grind]
        refine ⟨ms.add (((OnMesh.one 0).half).finer (by omega)),by grind,.inr ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl|old
        · exact .inr rfl
        have := (h _ old).2.1
        exact .inl (by grind)
      obtain ⟨mz,bz,_⟩ := h _ v
      exact ⟨mz,by grind,.inl (by grind)⟩
    · have sum : s+t ≤ cap P.length (i+1)+(cap P.length i-1/2) := by
        rcases ds with lo|hi
        · grind
        have := hi _ vt
        grind
      refine ⟨i+1,?_⟩
      have up : cap P.length (i+1) ≤ cap (P.length+1) (i+2) := by grind
      intro z hz
      rcases List.mem_cons.mp hz with eq'|v
      · subst z
        refine ⟨((ms.add mt).add (.one _)).half,by grind,.inr ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl|old
        · exact .inr rfl
        have := (h _ old).2.1
        exact .inl (by grind)
      obtain ⟨mz,bz,_⟩ := h _ v
      exact ⟨mz.finer (by omega),by grind,.inl (by grind)⟩

theorem Exec.frontier (e : Exec P V) (v : x ∈ V) :
    x ≤ cap P.length x.den.log2 := by
  obtain ⟨i,h⟩ := e.envelope
  obtain ⟨m,l,_⟩ := h _ v
  exact Rat.le_trans l (cap_le _ (precision_le m))

theorem Exec.halves (e : Exec P V) (v : x ∈ V) (m : Nat) :
    ∃ Q W, Exec Q W ∧ x+(m:Rat)/2 ∈ W ∧ Q.length = P.length+m := by
  induction m with
  | zero =>
    exact ⟨_,_,e,by rwa [show x+((0:Nat):Rat)/2=x by grind],rfl⟩
  | succ m ih =>
    obtain ⟨Q,W,g,u,r⟩ := ih
    obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp u
    refine ⟨_,_,g.gate h h (by grind) (by grind),List.mem_cons.mpr (.inl ?_),by simp [r]; omega⟩
    rw [Rat.natCast_add,Rat.natCast_ofNat]; grind

theorem sharp_cap (k m : Nat) (lo : 2 ≤ k) (hi : k ≤ m) :
    let x := cap m k
    x.den.log2 = k ∧ Optimal x m ∧
      ∀ P V y, Exec P V → y ∈ V → P.length ≤ m → k ≤ y.den.log2 → y ≤ x := by
  intro x
  cases k with
  | zero => omega
  | succ i =>
    obtain ⟨P,L,e,q⟩ := zig_code i
    obtain ⟨Q,W,b,v,u⟩ := e.halves (x:=zig (i+1)) (by simp) (m-(i+1))
    have eq : x = zig (i+1)+((m-(i+1):Nat):Rat)/2 := by
      unfold x cap
      have e := congrArg (fun j : Nat => (j:Rat)) (Nat.sub_add_cancel hi)
      simp only [Rat.natCast_add] at e
      grind
    rw [← eq] at v
    have l : Q.length = m := by omega
    have hm := (nat_mesh (m-(i+1)) 0).half.finer (show 1 ≤ i by omega)
    have f : OnMesh x (i+1) := by rw [eq]; exact (zig_mesh _).add (hm.finer (by omega))
    have d : x.den.log2 = i+1 := by
      have le := precision_le f
      by_cases t : x.den.log2 ≤ i
      · have o := ((den_mesh (den_power (show Dyadic x from ⟨_,f⟩))).finer t).sub hm
        rw [eq, Rat.add_sub_cancel] at o
        exact False.elim (zig_off i o)
      omega
    refine ⟨d,⟨⟨_,_,b,v,l⟩,?_⟩,?_⟩
    · intro R U g a
      have := g.frontier a
      rw [d] at this
      unfold x cap at this
      apply Rat.natCast_le_natCast.mp
      grind
    intro R U y g a l' f'
    have r := Rat.le_trans (g.frontier a) (cap_le _ f')
    have := Rat.natCast_le_natCast.mpr l'
    unfold x cap
    unfold cap at r
    grind

theorem zig_formula (i : Nat) :
    zig i = (i:Rat)/3 + (1-(-1/2:Rat)^i)/9 := by
  suffices p : 9*zig i = 3*(i:Rat)+1-(-1/2:Rat)^i by grind
  induction i with
  | zero => rw [Rat.pow_zero,zig]; grind
  | succ i ih =>
    have h := (zig_step i).2.2
    rw [Rat.pow_succ,Rat.natCast_add,Rat.natCast_ofNat]
    grind

/-- A concrete optimal program for the precision frontier.
Relative index 0 always denotes the most recently stored value. -/
def peakCode (k m : Nat) : Code :=
  List.replicate (m-k) (0,0) ++ List.replicate (k-1) (0,1) ++ [(0,0)]

theorem peak_base (i : Nat) :
    ∃ L, Exec (List.replicate i (0,1) ++ [(0,0)]) (zig (i+1)::zig i::L) := by
  induction i with
  | zero =>
    have h : [(0:Rat)][0]? = some 0 := rfl
    rw [show zig (0+1)=(0+0+1)/2 by simp [zig]; grind]
    exact ⟨[],.gate .start h h (by grind) (by grind)⟩
  | succ i ih =>
    obtain ⟨L,e⟩ := ih
    have := zig_step i
    rw [List.replicate_succ,List.cons_append,zig]
    exact ⟨zig i::L,.gate e rfl rfl (by grind) (by grind)⟩

theorem peak_extend (e : Exec P (x::V)) (n : Nat) :
    ∃ L, Exec (List.replicate n (0,0) ++ P) ((x+(n:Rat)/2)::L) := by
  induction n with
  | zero =>
    rw [show x+((0:Nat):Rat)/2=x by grind]
    exact ⟨V,e⟩
  | succ n ih =>
    obtain ⟨L,h⟩ := ih
    rw [List.replicate_succ,List.cons_append,Rat.natCast_add,Rat.natCast_ofNat,
      show x+((n:Rat)+1)/2=(x+(n:Rat)/2+(x+(n:Rat)/2)+1)/2 by grind]
    exact ⟨_,h.gate (i:=0) (j:=0) (x:=x+(n:Rat)/2) (y:=x+(n:Rat)/2)
      rfl rfl (by grind) (by grind)⟩

theorem peak_program (k m : Nat) (lo : 2 ≤ k) (hi : k ≤ m) :
    (peakCode k m).length = m ∧ (∃ L, Exec (peakCode k m) (cap m k::L)) ∧
    Optimal (cap m k) m := by
  refine ⟨by simp [peakCode]; omega,?_,(sharp_cap k m lo hi).2.1⟩
  cases k with
  | zero => omega
  | succ i =>
    obtain ⟨L,e⟩ := peak_base i
    have g := peak_extend e (m-(i+1))
    have a := congrArg (fun j : Nat => (j:Rat)) (Nat.sub_add_cancel hi)
    rw [Rat.natCast_add] at a
    rw [peakCode,List.append_assoc,show cap m (i+1) = zig (i+1)+((m-(i+1):Nat):Rat)/2 by
      unfold cap; grind]
    exact g
end ENX.Sharing
