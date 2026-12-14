import Results.Quintic
import Results.Amortize

/-! Lower bounds on the same scanner and heap as in the upper bounds. -/
namespace ENX.Scan.Flat
open Pilot Pilot.Digit ENX.Sharing.Emit
variable {s : Bool} {r a : R} {i j n k f b : Nat} {H G : Heap} {t : Rat}

theorem link_drop (g : Good r) (e : Scan.append f r j = some a) :
    links r ≤ links a + 1 := by
  induction f generalizing r a j with
  | zero => cases e
  | succ f ih =>
    rw [Scan.append] at e
    cases h : r.state with
    | none => rw [links_dead h]; omega
    | some z =>
      rw [h] at e
      rw [links_live h]
      simp only at e
      split at e
      next zero => have := links_top (g.state h); omega
      next =>
        obtain ⟨u,eu,rfl⟩ := Option.map_eq_some_iff.mp e
        change links z + 1 ≤ links u + 1 + 1
        cases v : z.state with
        | none => rw [links_dead v]; omega
        | some y =>
          simp only [request,v,Plan.exec] at eu
          have := ih (g.state h) eu
          omega

theorem scan_depth (lo : ¬ meets s t (n:Rat)) (hi : meets s t ((n:Rat)+1)) (j : Nat) :
    n+1 ≤ links (scan s t n j) + j := by
  induction j with
  | zero => rw [scan,(balanced_whole _).2]; omega
  | succ j ih =>
    rw [scan,step]
    split
    · cases e : Scan.append (scan s t n j).top (scan s t n j) (j+1) with
      | none => simp only [Option.getD_none]; omega
      | some a =>
        have := link_drop (scan_ok lo hi j).1.good e
        simp only [Option.getD_some]; omega
    · omega

theorem allocation_depth (e : Ref H i r) (g : Good r) (z : add f H i j = some (G,b)) :
    H.length + links r ≤ G.length := by
  induction f generalizing r i j G b with
  | zero => cases z
  | succ f ih =>
    have v := allocation H (f+1) i j
    rw [z] at v
    obtain ⟨v,w,_⟩ := v
    by_cases l : links r ≤ 1
    · omega
    cases h : r.state with
    | none => rw [links_dead h] at l; omega
    | some t =>
      rw [links_live h] at l ⊢
      have := links_top (g.state h)
      have nz : t.top ≠ 0 := by omega
      cases u : t.state with
      | none => rw [links_dead u] at l; omega
      | some a =>
        obtain ⟨p,hp,ep⟩ := e.live h
        obtain ⟨q,hq,_⟩ := ep.live u
        simp only [add,hp,ep.fields.1,ite_eq_right nz,order,hq,Job.run] at z
        obtain ⟨⟨U,d⟩,ev,eq⟩ := Option.map_eq_some_iff.mp z
        have := ih ep (g.state h) ev
        cases eq
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega

theorem allocated_meter (f : Nat) (H : Heap) (i j : Nat) :
    allocated f H i j ≤ meter f H i j := by
  induction f generalizing i j with
  | zero => exact Nat.le_refl _
  | succ f ih =>
    rw [allocated,meter]
    dsimp only
    cases e : (read H i).state with
    | none => exact Nat.zero_le _
    | some p =>
      simp only
      split
      · exact Nat.le_refl _
      · cases v : (order H p j (read H i).shift).2 with
        | done => simp only; omega
        | ask a d =>
          have := ih a d
          simp only
          split <;> omega

theorem dense_prefix (eq : t = (n:Rat)+bit (n+1)) (le : j ≤ n+1) :
    let a := run false t.den n (seed t n) j
    2*(n+1) + 2*j*(n+1)+j ≤ 2*a.rows.length+j*j ∧
    a.rows.length ≤ cost false t.den n (seed t n) j := by
  have pos := bit_pos (n+1)
  have sm : bit (n+1) < 1 := bit_lt (Nat.succ_pos n)
  have lo : ¬ meets false t (n:Rat) := by change ¬ t ≤ _; grind only
  have hi : meets false t ((n:Rat)+1) := by change t ≤ _; grind only
  induction j with
  | zero =>
    simp only [run,(init_ok (n+1) (Nat.le_refl _)).1,cost]
    omega
  | succ j ih =>
    obtain ⟨lower,upper⟩ := ih (by omega)
    have tr := (run_ok lo hi (Nat.lt_succ_self n) (show j ≤ n+1 by omega)).1
    have d := divide_ok lo hi j
    have ref := tr.ref
    rw [d.eq] at ref
    obtain ⟨w,top⟩ := scan_ok lo hi j
    have depth := scan_depth lo hi j
    have live : (scan false t n j).state ≠ none := by
      intro h; rw [links_dead h] at depth; omega
    have take := ((d.live live).test t.den_pos false).mpr (by
      change t ≤ (scan false t n j).x - bit (j+1)
      have hx : t ≤ (scan false t n j).x := w.upper
      have nm : OnMesh (n:Rat) j := by simpa only [Rat.intCast_natCast] using OnMesh.integer (n:Int) j
      have gap := ((((w.good.info w.pos).mesh j).mpr w.last).sub nm).minimal (by grind only)
      have := bit_twice j
      have := bit_mono le
      grind only)
    obtain ⟨u,e,_⟩ := append_ok _ _ _ w.good w.pos (Nat.le_refl _) (Nat.lt_succ_of_le w.last) live
    obtain ⟨G,b,z,_⟩ := add_ok _ top tr.safe ref w.good w.pos (Nat.le_refl _)
      (Nat.lt_succ_of_le w.last) le e
    have sz := allocation_depth ref w.good z
    let A := run false t.den n (seed t n) j
    have alloc := allocation A.rows (scan false t n j).top A.ptr (j+1)
    rw [z] at alloc
    obtain ⟨ac,_,_⟩ := alloc
    have pay := allocated_meter (scan false t n j).top A.rows A.ptr (j+1)
    simp only [run,advance,cost,charge,tr.rem,take,ite_true,ref.fields.1,z]
    constructor
    · rw [show 2*(j+1)*(n+1) = 2*j*(n+1)+2*(n+1) by grind,
        show (j+1)*(j+1) = j*j+2*j+1 by grind]
      omega
    · unfold A at pay ac; omega

theorem dense_price (eq : t = (n:Rat)+bit (n+1)) (fl : t.floor.toNat = n)
    {a : Ticket} (path : a.path = some (false,n+1)) (w : Nat) :
    (n+1)^2 ≤ 2 * cost false t.den n (seed t n) (n+1) ∧
    (n+1)^5 ≤ bitCost t w a := by
  let L := (run false t.den n (seed t n) (n+1)).rows.length
  have ⟨h,c⟩ := dense_prefix eq (Nat.le_refl _)
  rw [Nat.mul_assoc 2 (n+1) (n+1)] at h
  have low : (n+1)^2 ≤ 2*L := by rw [Nat.pow_two]; unfold L; omega
  have hi : (n+1)^4 ≤ 4*(L*(L+1)) := by
    have p := Nat.mul_le_mul low low
    grind
  refine ⟨Nat.le_trans low (Nat.mul_le_mul_left _ c),?_⟩
  have b := Nat.mul_le_mul_left (n+1) hi
  rw [show (n+1)^5 = (n+1)*(n+1)^4 by grind]
  refine Nat.le_trans b ?_
  rw [← Nat.mul_assoc]
  simp only [bitCost,path,places,passes,fl,visits,writes_eq,bill]
  apply Nat.le_trans _ (Nat.le_add_left ..)
  apply Nat.mul_le_mul
  · unfold width; omega
  · unfold L; omega

def highNum (n : Nat) := 1+n*2^(n+1)

theorem dense_input (n : Nat) :
    let t := mkRat (highNum n) (2^(n+1))
    t = (n:Rat)+bit (n+1) ∧ 0 ≤ t ∧ t.floor.toNat = n ∧
    t.den = 2^(n+1) ∧ lengthIn (highNum n) (2^(n+1)) ≤ 3*(n+1)+1 := by
  intro t
  have q := Nat.two_pow_pos (n+1)
  have den : t.den = 2^(n+1) := by
    simp only [t,Rat.den_mkRat,ite_eq_right (Nat.ne_of_gt q),Int.natAbs_natCast,
      highNum,Nat.gcd_add_mul_right_right,Nat.gcd_one_right,Nat.div_one]
  have eq : t = (n:Rat)+bit (n+1) := by
    have z : ((2:Rat)^(n+1)) ≠ 0 := by
      have := Rat.natCast_pos.mpr q
      simp only [Rat.natCast_pow,Rat.natCast_ofNat] at this
      exact Rat.ne_of_gt this
    simp only [t,Rat.mkRat_eq_div,highNum,Rat.intCast_natCast,Rat.natCast_add,
      Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat,bit_formula]
    rw [Rat.div_def,Rat.div_def,Rat.add_mul,Rat.mul_assoc,Rat.mul_inv_cancel _ z,Rat.mul_one,Rat.add_comm]
  have h := bit_pos (n+1)
  have l : bit (n+1) < 1 := bit_lt (Nat.succ_pos n)
  have p : 0 ≤ t := by have : (0:Rat) ≤ n := Rat.natCast_nonneg; grind only
  refine ⟨eq,p,?_,den,?_⟩
  · obtain ⟨a,b⟩ := unit_floor p
    have u : t.floor.toNat < n+1 := Rat.natCast_lt_natCast.mp (by
      rw [Rat.natCast_add,Rat.natCast_ofNat]; grind only)
    have v : n < t.floor.toNat+1 := Rat.natCast_lt_natCast.mp (by
      rw [Rat.natCast_add,Rat.natCast_ofNat]; grind only)
    omega
  · have b : highNum n < 2^((n+1)+(n+1)) := by
      rw [Nat.pow_add]
      have z := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n:=n+1)) q
      rw [Nat.succ_mul] at z
      unfold highNum; omega
    have := (Nat.log2_lt (show highNum n ≠ 0 by unfold highNum; omega)).mpr b
    rw [lengthIn,Int.natAbs_natCast,Nat.log2_two_pow]
    omega

theorem dense_path (p : 0 ≤ t) {w : Nat} (h : Input t w) (fl : t.floor.toNat = n)
    (den : t.den = 2^(n+1)) :
    (ask .membership t w h).path = some (false,n+1) ∧
    (ask .weak t w h).path = some (false,n+1) := by
  have z : 2^(n+1) ≠ 1 := Nat.ne_of_gt (Nat.one_lt_two_pow (by omega))
  simp [ask,askGrid,Rat.num_nonneg.mpr p,den,Nat.log2_two_pow,z,finishRow,show ¬ n+1 ≤ n by omega,
    show (setup w t.num.toNat (2^(n+1))).quot = n by rw [← den,h.start p,fl]]

open Counted

/-- The degree cannot be decreased for the list implementation with this bill.
The two modes take the very same weak path on this reduced family. -/
theorem quintic_lower (n : Nat) :
    let x : Int := highNum n
    let y := 2^(n+1)
    let hy : 0 < y := Nat.two_pow_pos _
    let t := mkRat x y
    t = (n:Rat)+bit (n+1) ∧ t.den = y ∧ lengthIn x y ≤ 3*(n+1)+1 ∧
    (n+1)^2 ≤ 2 * cost false t.den n (seed t n) (n+1) ∧
    (n+1)^5 ≤ (execute .membership x y hy).price ∧
    (n+1)^5 ≤ (execute .weak x y hy).price := by
  intro x y hy t
  obtain ⟨eq,p,fl,den,len⟩ := dense_input n
  have ep : (parse x y hy).1 = t := (parse_ok x hy).1
  obtain ⟨a,b⟩ := dense_path (n:=n) (t:=(parse x y hy).1) (ep.symm ▸ p)
    (parse_ok x hy).2.1 (by rw [ep]; exact fl) (by rw [ep]; exact den)
  have u := dense_price eq fl (a:=query .membership x y hy) a (lengthIn x y)
  have v := dense_price eq fl (a:=query .weak x y hy) b (lengthIn x y)
  simp only [execute_eq]
  exact ⟨eq,den,len,u.1,u.2,v.2⟩

theorem dense_member (n : Nat) : ENX.F ((n:Rat)+bit (n+1)) := by
  apply (model_tree _).mp
  obtain ⟨i,g⟩ := gap_exists (integer_model n)
  obtain ⟨j,f⟩ := gap_exists (integer_model 0)
  have := f.later g (Nat.zero_le _)
  have h := bit_lt (show n+1 < i+2 by omega)
  have l : bit (n+1) < 1 := bit_lt (Nat.succ_pos n)
  exact g.grid (((nat_mesh n (n+1)).add (OnMesh.bit_self _)).finer (by omega))
    (by grind only) (by grind only)

/-- Bounds for every input budget, using the actual one-pass executable. -/
theorem sharp_list (N : Nat) (h : 4 ≤ N) :
    (∀ (x : Int) (y : Nat) (hy : 0 < y), lengthIn x y ≤ N →
      (execute .membership x y hy).price ≤ quintic N ∧
      (Dyadic (mkRat x y) → (execute .weak x y hy).price ≤ quintic N)) ∧
    ∃ (x : Int) (y : Nat) (hy : 0 < y), lengthIn x y ≤ N ∧
      (mkRat x y).den = y ∧ Dyadic (mkRat x y) ∧ ENX.F (mkRat x y) ∧
      (execute .membership x y hy).accepted = true ∧
      (N/4)^5 ≤ (execute .membership x y hy).price ∧
      (N/4)^5 ≤ (execute .weak x y hy).price := by
  constructor
  · intro x y hy le
    obtain ⟨⟨_,b⟩,⟨_,_,_,_,_,u,_⟩,_⟩ := algorithms_quintic x hy
    exact ⟨Nat.le_trans b (quintic_mono le),fun d => Nat.le_trans (u d) (quintic_mono le)⟩
  · let n := N/4-1
    have e : N/4 = n+1 := by unfold n; omega
    obtain ⟨eq,den,l,_,m,w⟩ := quintic_lower n
    have mem := dense_member n
    rw [← eq] at mem
    rw [e]
    exact ⟨highNum n,2^(n+1),Nat.two_pow_pos _,by omega,den,⟨_,den_mesh den⟩,mem,
      (algorithms_quintic _ (Nat.two_pow_pos _)).1.1.mpr mem,m,w⟩
end ENX.Scan.Flat
