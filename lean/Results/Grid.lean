import Results.Certificates

/-! A fixed-denominator integer interpreter for legal shared programs.
Registers newest first. The scale is set once from the explicit length. -/
namespace ENX.Sharing.Grid
open Pilot.Digit ENX.Scan
variable {m j u v q d : Nat} {P : Code} {V : List Nat}

def value (m u : Nat) : Rat := (u:Rat)*bit m

def gate (m : Nat) (V : List Nat) (g : Nat × Nat) : Option Nat := do
  let x ← V[g.1]?
  let y ← V[g.2]?
  if x < y+2^m ∧ y < x+2^m then some ((x+y+2^m)/2) else none

def run (m : Nat) : Code → Option (List Nat)
  | [] => some [0]
  | g::P => do
    let V ← run m P
    let z ← gate m V g
    return z::V

def Safe (m j : Nat) (V : List Nat) : Prop :=
  V.length = j+1 ∧ ∀ x ∈ V, 2^(m-j) ∣ x ∧ x ≤ j*2^m

theorem total_dvd (l : j < m) (a : 2^(m-j) ∣ u) (b : 2^(m-j) ∣ v) :
    2*2^(m-(j+1)) ∣ u+v+2^m := by
  rw [← Nat.pow_succ',show (m-(j+1)).succ=m-j by omega]
  exact Nat.dvd_add (Nat.dvd_add a b) (Nat.pow_dvd_pow _ (by omega))

theorem safe (l : P.length ≤ m) (e : run m P = some V) : Safe m P.length V := by
  induction P generalizing V with
  | nil => simp [run] at e; subst V; simp [Safe]
  | cons g P ih =>
    rw [List.length_cons] at l
    cases r : run m P with
    | none => simp [run,r] at e
    | some W =>
      obtain ⟨sz,h⟩ := ih (by omega) r
      cases a : W[g.1]? with
      | none => simp [run,r,gate,a] at e
      | some x =>
        cases b : W[g.2]? with
        | none => simp [run,r,gate,a,b] at e
        | some y =>
          simp [run,r,gate,a,b] at e
          split at e <;> simp at e
          subst V
          obtain ⟨dx,bx⟩ := h x (List.mem_iff_getElem?.mpr ⟨_,a⟩)
          obtain ⟨dy,by'⟩ := h y (List.mem_iff_getElem?.mpr ⟨_,b⟩)
          rw [List.length_cons]
          refine ⟨by simp [sz],?_⟩
          intro z hz
          rw [Nat.succ_mul]
          rcases List.mem_cons.mp hz with rfl|old
          · have dv := total_dvd l dx dy
            exact ⟨(Nat.dvd_div_iff_mul_dvd (Nat.dvd_trans (Nat.dvd_mul_right 2 _) dv)).mpr dv,by omega⟩
          obtain ⟨d,t⟩ := h z old
          exact ⟨Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) d,by omega⟩

theorem scaled_one (m : Nat) : ((2^m:Nat):Rat)*bit m = 1 := by
  rw [bit_formula,← Rat.natCast_ofNat (a:=2),← Rat.natCast_pow,Rat.mul_comm]
  exact Rat.div_mul_cancel (Rat.ne_of_gt (by simpa using Rat.natCast_lt_natCast.mpr (Nat.two_pow_pos m)))

theorem legal : value m u < value m v+1 ↔ u < v+2^m := by
  unfold value
  rw [← scaled_one m,← Rat.add_mul,← Rat.natCast_add,
    Rat.mul_lt_mul_right (bit_pos m),Rat.natCast_lt_natCast]

theorem average (h : 2 ∣ u+v+2^m) :
    value m ((u+v+2^m)/2) = (value m u+value m v+1)/2 := by
  have e := congrArg (fun x : Nat => (x:Rat)*bit m) (Nat.div_mul_cancel h)
  rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_add,Rat.natCast_add,
    Rat.add_mul,Rat.add_mul,scaled_one] at e
  unfold value
  grind only

theorem gate_exact (l : j < m) (h : Safe m j V) (g : Nat × Nat) :
    candidate (V.map (value m)) g = (gate m V g).map (value m) := by
  unfold candidate gate
  rw [List.getElem?_map]
  cases a : V[g.1]? with
  | none => simp
  | some x =>
    cases b : V[g.2]? with
    | none => simp [b]
    | some y =>
      have dv := total_dvd l (h.2 x (List.mem_iff_getElem?.mpr ⟨_,a⟩)).1
        (h.2 y (List.mem_iff_getElem?.mpr ⟨_,b⟩)).1
      simp [b,legal,average (Nat.dvd_trans (Nat.dvd_mul_right 2 _) dv)]

theorem run_exact (l : P.length ≤ m) :
    Emit.replay P = (run m P).map (List.map (value m)) := by
  induction P with
  | nil => simp [Emit.replay,run,value]
  | cons g P ih =>
    rw [List.length_cons] at l
    rw [Emit.replay,ih (by omega),run]
    cases e : run m P with
    | none => rfl
    | some V =>
      have t := gate_exact l (safe (by omega) e) g
      simp only [Option.map_some,bind,Option.bind,t]
      cases gate m V g <;> rfl

theorem cancel_pos {x y t : Rat} (h : 0 < t) : x*t=y*t ↔ x=y := by
  have := Rat.mul_lt_mul_right (a:=x) (b:=y) h
  have := Rat.mul_lt_mul_right (a:=y) (b:=x) h
  grind only

theorem cross (a : Int) (h : 0 < q) (m u d : Nat) :
    (2*a*((2^m:Nat):Int) = (q:Int)*(2*(u:Int)+(d:Int)*((2^m:Nat):Int))) ↔
      value m u+(d:Rat)/2=mkRat a q := by
  have pq : (0:Rat) < (q:Rat) := by simpa using Rat.natCast_lt_natCast.mpr h
  rw [← Rat.intCast_inj]
  simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_ofNat,Rat.intCast_natCast]
  rw [← Rat.divInt_ofNat,Rat.divInt_eq_div,Rat.intCast_natCast,
    ← cancel_pos (x:=value m u+(d:Rat)/2) pq,Rat.div_mul_cancel (Rat.ne_of_gt pq)]
  have s := scaled_one m
  unfold value
  constructor
  · intro eq
    have e := congrArg (fun t => t * bit m) eq
    simp only [Rat.add_mul,Rat.mul_assoc,s,Rat.mul_one] at e
    grind only
  · intro eq
    rw [← eq]
    grind only

def verify (a : Int) (q b : Nat) (p : Code × Nat) : Bool :=
  let k := (q / q.gcd a.natAbs).log2
  q != 0 && fits p.1 (4*allowance k) && decide (p.1.length + p.2 ≤ b) &&
    match run p.1.length p.1 with
    | some (z::_) =>
      let S := ((2^p.1.length:Nat):Int)
      decide (2*a*S = (q:Int)*(2*(z:Int)+(p.2:Int)*S))
    | _ => false

theorem verify_eq (a : Int) (h : 0 < q) (b : Nat) (p : Code × Nat) :
    verify a q b p = check (mkRat a q) b p := by
  unfold verify check
  rw [run_exact (Nat.le_refl _),Rat.den_mkRat,ite_eq_right (Nat.ne_of_gt h)]
  cases run p.1.length p.1 with
  | none => simp
  | some V =>
    cases V with
    | nil => simp
    | cons z W =>
      have u : (q != 0) = true := by simp; omega
      simp only [u,Bool.true_and,Option.map_some,List.map_cons,cross a h]

theorem verify_iff (a : Int) (h : 0 < q) (b : Nat) :
    Within (mkRat a q) b ↔ ∃ p, verify a q b p = true := by
  simp only [verify_eq a h,certificate_iff]

end ENX.Sharing.Grid
