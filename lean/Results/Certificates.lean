import Results.Rays
import Results.Construct
import Results.Words
import Results.BinaryInput

/-! Certificates for a BINARY gate budget. The verifier never expands the
trailing steps and never invokes the search algorithm. -/
namespace ENX.Sharing
open Pilot Pilot.Digit ENX.Scan
variable {P : Code} {V : List Rat} {x : Rat} {b w m : Nat} {p : Code × Nat}

def Within (x : Rat) (b : Nat) : Prop :=
  ∃ Q W, Exec Q W ∧ x ∈ W ∧ Q.length ≤ b

def fits (P : Code) (w : Nat) : Bool :=
  P.length ≤ w && P.all (fun g => g.1 < w && g.2 < w)

def check (x : Rat) (b : Nat) (p : Code × Nat) : Bool :=
  fits p.1 (4*allowance x.den.log2) && decide (p.1.length+p.2 ≤ b) &&
    match Emit.replay p.1 with
    | some (y::_) => decide (y+(p.2:Rat)/2=x)
    | _ => false

theorem Exec.indices (e : Exec P V) :
    ∀ g ∈ P, g.1 < P.length ∧ g.2 < P.length := by
  induction e with
  | start => simp
  | gate e l r _ _ ih =>
    intro g h
    rw [List.length_cons]
    rcases List.mem_cons.mp h with rfl|h
    · obtain ⟨i,_⟩ := List.getElem?_eq_some_iff.mp l
      obtain ⟨j,_⟩ := List.getElem?_eq_some_iff.mp r
      rw [← e.size]
      exact ⟨i,j⟩
    have := ih g h
    omega

theorem Exec.fits (e : Exec P V) (l : P.length ≤ w) : fits P w = true := by
  simp only [Sharing.fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨l,fun g h => ⟨Nat.lt_of_lt_of_le (e.indices g h).1 l,
    Nat.lt_of_lt_of_le (e.indices g h).2 l⟩⟩

/-- This bound applies even to a rejected witness up to the first failed
instruction, by applying the theorem to its successfully executed part. -/
theorem Exec.width (e : Exec P V) (l : P.length ≤ m) (v : x ∈ V) :
    x.num.natAbs < 2^(2*m) ∧ x.den ≤ 2^m := by
  obtain ⟨f,h,a⟩ := e.bounds v
  have z := nonneg ((model_tree _).mpr f)
  have y := Rat.natCast_le_natCast.mpr l
  have eq : (((m*2^m:Nat):Rat)*bit m) = (m:Rat) := by
    rw [Rat.natCast_mul,Rat.mul_assoc,bit_formula,Rat.mul_comm _ (1/_),
      ← Rat.natCast_ofNat (a:=2),← Rat.natCast_pow,
      Rat.div_mul_cancel (Rat.ne_of_gt (by
        have t := Rat.natCast_lt_natCast.mpr (Nat.two_pow_pos m)
        simpa using t)),Rat.mul_one]
  obtain ⟨c,d⟩ := Search.size (h.finer l) (m*2^m) (by rw [eq]; grind only)
    (by rw [eq]; grind only)
  refine ⟨Nat.lt_of_le_of_lt c ?_,d⟩
  rw [show 2*m=m+m by omega,Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)

theorem check_sound (h : check x b p = true) : Within x b := by
  unfold check at h
  cases e : Emit.replay p.1 with
  | none => simp [e] at h
  | some V =>
    cases V with
    | nil => simp [e] at h
    | cons y W =>
      simp only [e,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨_,l⟩,q⟩ := h
      obtain ⟨L,t⟩ := peak_extend (Emit.replay_exact.mp e) p.2
      rw [q] at t
      exact ⟨_,_,t,.head _,by simp; omega⟩

theorem Best.accept (h : Best p x x.den.log2) (v : Within x b) :
    check x b p = true := by
  obtain ⟨a,⟨L,e⟩,o⟩ := h
  obtain ⟨Q,W,f,w,d⟩ := v
  have t := Nat.le_trans (o.2 _ _ f w) d
  have unroll (P : Code) (n : Nat) (x : Rat) (L : List Rat)
      (e : Exec (List.replicate n (0,0) ++ P) (x::L)) :
      ∃ y U, Exec P (y::U) ∧ y+(n:Rat)/2=x := by
    induction n generalizing x L with
    | zero => exact ⟨_,_,e,by grind⟩
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append] at e
      cases e with
      | gate g i j _ _ =>
        cases L with
        | nil => simp at i
        | cons z R =>
          simp at i j
          obtain ⟨y,U,c,b⟩ := ih z R g
          exact ⟨_,_,c,by rw [Rat.natCast_add,Rat.natCast_ofNat]; grind only⟩
  obtain ⟨y,U,g,u⟩ := unroll p.1 p.2 x L e
  simp [check,g.fits a,t,Emit.replay_exact.mpr g,u]

theorem certificate_iff (x : Rat) (b : Nat) :
    Within x b ↔ ∃ p, check x b p = true := by
  constructor
  · intro v
    obtain ⟨Q,W,e,t,bnd⟩ := v
    cases s : packed x with
    | none => exact (((packed_ok _).1.mp s) (e.bounds t).1).elim
    | some p => exact ⟨p,((packed_ok _).2 _ s).accept ⟨_,_,e,t,bnd⟩⟩
  rintro ⟨_,h⟩
  exact check_sound h

theorem allowance_mono (h : m ≤ w) : allowance m ≤ allowance w := by
  rw [allowance_eq,allowance_eq]
  have := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 3)
  have := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h 2)
  omega

/-- A witness bound for arbitrary numerator, positive denominator and
binary budget. It covers the whole trace of the verifier. -/
theorem certificate_bounds (a : Int) {q : Nat} (pos : 0 < q) (b : Nat)
    (h : check (mkRat a q) b p = true) :
    let M := 4*allowance (Flat.lengthIn a q)
    p.1.length ≤ M ∧ p.2 ≤ b ∧
      (∀ g ∈ p.1, g.1 < M ∧ g.2 < M) ∧
      ∃ W, Emit.replay p.1 = some W ∧ W.length ≤ M+1 ∧
        ∀ y ∈ W, y.num.natAbs < 2^(2*M) ∧ y.den ≤ 2^M := by
  intro M
  have u := (Flat.signed_ok a pos).2.2.2.1
  rw [(Flat.signed_ok a pos).2.1] at u
  have l := (Nat.log2_lt (mkRat a q).den_nz).mpr
    (Nat.lt_of_le_of_lt u (Flat.lengths a q).2)
  have le := Nat.mul_le_mul_left 4 (allowance_mono (Nat.le_of_lt l))
  unfold check at h
  cases e : Emit.replay p.1 with
  | none => simp [e] at h
  | some W =>
    have f := Emit.replay_exact.mp e
    simp only [Bool.and_eq_true,fits,decide_eq_true_eq] at h
    have c : p.1.length ≤ M := Nat.le_trans h.1.1.1 le
    refine ⟨c,Nat.le_trans (Nat.le_add_left _ _) h.1.2,?_,W,rfl,?_,fun _ v => f.width c v⟩
    · intro g v
      have := f.indices _ v
      omega
    rw [f.size]
    omega
end ENX.Sharing

namespace ENX.Sharing
open Pilot Pilot.Digit ENX.Scan

/-- Integer part removed from the exhaustive part of the decision problem.
The search concerns only targets below cutoff k + 1 and budgets ≤ 4A(k). -/
theorem finite_reduction {r : Rat} (lo : 0 ≤ r) (hi : r < 1) {k : Nat}
    (mesh : OnMesh r k) (n b : Nat) :
    let u := min n (cutoff k)
    let d := 2*(n-u)
    Within (r+(n:Rat)) b ↔ d ≤ b ∧ Within (r+(u:Rat)) (min (b-d) (4*allowance k)) := by
  intro u d
  have eq : r+(u:Rat)+(d:Rat)/2 = r+(n:Rat) := by
    have z : (u:Rat)+((n-u:Nat):Rat) = (n:Rat) := by
      rw [← Rat.natCast_add,show u+(n-u)=n by unfold u; omega]
    unfold d
    rw [Rat.natCast_mul,Rat.natCast_ofNat]
    grind only
  have cap := (cutoff_le k).2.1
  constructor
  · rintro ⟨Q,W,e,v,s⟩
    by_cases q : n ≤ cutoff k
    · have un : u=n := Nat.min_eq_left q
      have dz : d=0 := by unfold d; omega
      rw [dz,un]
      have f := (e.bounds v).1
      cases t : shortest (r+(n:Rat)) with
      | none => exact ((shortest_correct _).1.mp t f).elim
      | some P =>
        obtain ⟨⟨U,g,w⟩,o⟩ := (shortest_correct _).2 _ t
        have a := o.bound (mesh.add (nat_mesh n k)) (by grind only : (n:Rat) ≤ r+n) (by grind only)
        have := o.2 _ _ e v
        exact ⟨Nat.zero_le _,_,_,g,w,by omega⟩
    have uc : u=cutoff k := Nat.min_eq_right (by omega)
    obtain ⟨m,c,a⟩ := stable_grid (mesh.add (nat_mesh u k))
      (by grind only : (u:Rat) ≤ r+u) (by grind only) (Nat.le_of_eq uc.symm)
    have big := a d
    rw [eq] at big
    have := big.2 _ _ e v
    have small := a 0
    rw [show r+(u:Rat)+((0:Nat):Rat)/2=r+(u:Rat) by grind,Nat.add_zero] at small
    obtain ⟨P,V,g,w,l⟩ := small.1
    exact ⟨by omega,_,_,g,w,by omega⟩
  rintro ⟨_,P,V,g,w,l⟩
  obtain ⟨Q,W,e,t,v⟩ := g.translate w (n-u)
  rw [show r+(u:Rat)+((n-u:Nat):Rat)=r+(n:Rat) by
    rw [Rat.add_assoc,← Rat.natCast_add,show u+(n-u)=n by unfold u; omega]] at v
  refine ⟨_,_,e,v,?_⟩
  unfold d at *
  omega
end ENX.Sharing
