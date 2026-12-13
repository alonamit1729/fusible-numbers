import Results.Circuits

/-! Executable compilation of symbolic fusion requests. Each register
keeps the input pairs on just one deepest path, root first. -/
namespace ENX.Sharing.Emit
open Pilot Pilot.Digit Pilot.Exchange ENX.Scan

inductive Route (H : Gates) : Rat → Gates → Prop where
  | leaf : Route H 0 []
  | step : Route H x D → Holds H y → OnMesh y D.length →
      x < y+1 → y < x+1 → Route H ((x+y+1)/2) ((x,y)::D)

variable {H D G : Gates} {x y z : Rat} {i j n : Nat}

/-- The height certificate is separate so each recorded sibling needs
only its mesh and availability in the path-copy proof. -/
def ValidPath (H : Gates) (x : Rat) (D : Gates) :=
  Route H x D ∧ Uses H x D.length

theorem Route.keep (u : Route H x D) (G : Gates) : Route (G++H) x D := by
  induction u with
  | leaf => exact .leaf
  | step _ v m a b ih => exact .step ih (v.keep G) m a b

theorem Route.mesh (u : Route H x D) : OnMesh x D.length := by
  induction u with
  | leaf => exact nat_mesh 0 0
  | step _ _ m _ _ ih => exact ((ih.add m).add (.one _)).half

abbrev Rows := List (Rat × Gates)
abbrev Table := Code × Rows

def addRow (T : Table) (x y : Rat) : Table :=
  let V := T.2.map Prod.fst
  if x ∈ V ∧ y ∈ V ∧ x < y+1 ∧ y < x+1 then
    let L := (T.2.lookup x).getD []
    let R := (T.2.lookup y).getD []
    let D := if R.length ≤ L.length then (x,y)::L else (y,x)::R
    ((V.idxOf x,V.idxOf y)::T.1, ((x+y+1)/2,D)::T.2)
  else T

def table : Gates → Table
  | [] => ([],[(0,[])])
  | (x,y)::H => addRow (table H) x y

def Correct (H : Gates) (T : Table) :=
  Exec T.1 (T.2.map Prod.fst) ∧ T.1.length ≤ H.length ∧
  (∀ x, Holds H x → x ∈ T.2.map Prod.fst) ∧
  ∀ p ∈ T.2, ValidPath H p.1 p.2

theorem seen {T : Table} (u : Correct H T) (v : x ∈ T.2.map Prod.fst) :
    ValidPath H x ((T.2.lookup x).getD []) := by
  obtain ⟨⟨a,D⟩,w,rfl⟩ := List.mem_map.mp v
  change ValidPath H a ((T.2.lookup a).getD [])
  cases h : T.2.lookup a with
  | none =>
    have t := List.lookup_eq_none_iff.mp h (a,D) w
    simp at t
  | some B =>
    obtain ⟨l,r,e,_⟩ := List.lookup_eq_some_iff.mp h
    exact u.2.2.2 (a,B) (by rw [e]; simp)

theorem address {V : List Rat} (v : x ∈ V) : V[V.idxOf x]? = some x :=
  List.getElem?_eq_some_iff.mpr ⟨List.idxOf_lt_length_iff.mpr v,List.getElem_idxOf _⟩

theorem ValidPath.old (h : ValidPath H x D) (g : Rat × Rat) :
    ValidPath (g::H) x D := ⟨h.1.keep [g],.old h.2⟩

theorem add_ok {T : Table} (u : Correct H T) (x y : Rat) :
    Correct ((x,y)::H) (addRow T x y) := by
  obtain ⟨e,l,c,v⟩ := u
  unfold addRow
  dsimp only
  split
  next h =>
    obtain ⟨a,b,p,q⟩ := h
    have r := seen ⟨e,l,c,v⟩ a
    have s := seen ⟨e,l,c,v⟩ b
    have f := e.gate (address a) (address b) p q
    refine ⟨f,Nat.succ_le_succ l,?_,?_⟩
    · rintro t ⟨i,w⟩
      cases w with
      | zero => exact f.zero
      | old o => exact .tail _ (c _ ⟨_,o⟩)
      | fuse => exact .head _
    intro t ht
    rcases List.mem_cons.mp ht with rfl|w
    · dsimp only
      have m := Uses.fuse r.2 s.2 p q
      split
      next le =>
        rw [Nat.max_eq_left le] at m
        exact ⟨.step (r.1.keep [(x,y)]) ⟨_,.old s.2⟩ (s.2.mesh.finer le) p q,m⟩
      next lt =>
        have le := Nat.le_of_not_ge lt
        rw [Nat.max_eq_right le] at m
        refine ⟨?_,m⟩
        rw [show (x+y+1)/2=(y+x+1)/2 by grind]
        exact .step (s.1.keep [(x,y)]) ⟨_,.old r.2⟩ (r.2.mesh.finer le) q p
    exact (v _ w).old _
  next h =>
    refine ⟨e,Nat.le.step l,?_,fun t m => (v _ m).old _⟩
    rintro t ⟨i,w⟩
    cases w with
    | zero => exact e.zero
    | old o => exact c _ ⟨_,o⟩
    | fuse a b p q => exact False.elim (h ⟨c _ ⟨_,a⟩,c _ ⟨_,b⟩,p,q⟩)

theorem table_ok (H : Gates) : Correct H (table H) := by
  induction H with
  | nil =>
    refine ⟨.start,Nat.le_refl _,?_,?_⟩
    · rintro x ⟨i,w⟩; cases w; exact .head _
    intro p h
    cases List.mem_singleton.mp h
    exact ⟨.leaf,.zero⟩
  | cons g _ ih => cases g; exact add_ok ih _ _

def path (H : Gates) (x : Rat) := ((table H).2.lookup x).getD []

theorem path_ok (u : Holds H x) : ValidPath H x (path H x) :=
  seen (table_ok H) ((table_ok H).2.2.1 _ u)

def Made (H G : Gates) (x : Rat) (i : Nat) :=
  G.length ≤ i ∧ Holds (G++H) x

theorem Made.mono (u : Made H G x i) (l : i ≤ j) : Made H G x j :=
  ⟨Nat.le_trans u.1 l,u.2⟩

theorem Made.next (u : Made H G x i) (v : Made (G++H) D y j) :
    Made H (D++G) y (i+j) := by
  obtain ⟨p,q⟩ := u
  obtain ⟨l,r⟩ := v
  exact ⟨by rw [List.length_append]; omega,by rwa [List.append_assoc]⟩

theorem one (u : Holds H x) (v : Holds H y) (a : x < y+1) (b : y < x+1)
    (e : 2*z=x+y+1) : Made H [(x,y)] z 1 := by
  obtain ⟨_,p⟩ := u
  obtain ⟨_,q⟩ := v
  rw [show z=(x+y+1)/2 by grind]
  exact ⟨Nat.le_refl _,_,.fuse p q a b⟩

def ladder : Nat → Gates
  | 0 => []
  | i+1 => (0,1-bit i)::ladder i

theorem ladder_ok (H : Gates) (i : Nat) : Made H (ladder i) (1-bit i) i := by
  induction i with
  | zero => rw [bit,Rat.sub_self]; exact ⟨Nat.le_refl _,_,.zero⟩
  | succ i ih =>
    have := bit_pos i
    have := below_unit i
    have := bit_twice i
    exact ih.next (one ⟨_,.zero⟩ ih.2 (by grind) (by grind) (by grind))

def copy (n : Nat) : Gates → Gates
  | [] => ladder n
  | (x,y)::D => (x+bit D.length-bit (D.length+n),y)::copy n D

theorem Route.copy_ok (u : Route H x D) (n : Nat) :
    Made H (copy n D) (x+bit D.length-bit (D.length+n)) (D.length+n) := by
  induction u with
  | leaf =>
    simp only [List.length_nil,Nat.zero_add,bit,Rat.zero_add,copy]
    exact ladder_ok H n
  | @step x D y u v m a b ih =>
    have := (((m.add (OnMesh.one D.length)).sub u.mesh).minimal (by grind only))
    have := bit_mono (Nat.le_add_right D.length n)
    have := bit_pos (D.length+n)
    have := bit_twice D.length
    have := bit_twice (D.length+n)
    rw [List.length_cons,show D.length+1+n=D.length+n+1 by omega]
    exact ih.next (one ih.2 (v.keep _) (by grind only) (by grind only) (by grind only))

def prepare (H : Gates) (x : Rat) (j : Nat) :=
  let D := path H x
  copy (j-D.length) D

theorem prepare_ok (u : Holds H x) (iso : Isolated Model x) (p : 0 < x)
    (l : exponent x ≤ j) : Made H (prepare H x j) (x+bit (exponent x)-bit j) j := by
  have v := path_ok u
  have e := v.2.isolated iso p
  have a := v.1.copy_ok (j-(path H x).length)
  rw [show (path H x).length+(j-(path H x).length)=j by omega,e] at a
  simpa only [prepare,e] using a
end ENX.Sharing.Emit
