import Results.Interpolation
import Results.Records

/-! A list of gates in reverse topological order. A gate names its two
inputs by value. Zero is free. Uses requires both inputs to be available
strictly earlier and checks the strict distance. -/
namespace ENX.Sharing
open Pilot Pilot.Digit Pilot.Exchange

abbrev Gates := List (Rat × Rat)
inductive Uses : Gates → Rat → Nat → Prop where
  | zero : Uses H 0 0
  | old : Uses H x h → Uses (g::H) x h
  | fuse : Uses H x i → Uses H y j → x < y+1 → y < x+1 →
      Uses ((x,y)::H) ((x+y+1)/2) (max i j+1)

variable {H : Gates} {x y z : Rat} {h i j k n : Nat}

theorem Uses.keep (u : Uses H x h) (G : Gates) : Uses (G++H) x h := by
  induction G with
  | nil => exact u
  | cons _ _ ih => exact .old ih

theorem Uses.tree (u : Uses H x h) : Attains x h := by
  induction u with
  | zero => exact ⟨.leaf,trivial,rfl,rfl⟩
  | old _ ih => exact ih
  | fuse _ _ a b ih jh => exact join_at ih jh a b (by grind) rfl

theorem Uses.mesh (u : Uses H x h) : OnMesh x h := by
  obtain ⟨t,_,rfl,rfl⟩ := u.tree
  exact (tree_bounds t).1

theorem Uses.isolated (u : Uses H x h) (iso : Isolated Model x) (pos : 0 < x) :
    h = exponent x := by
  have d := ((isolated_mesh iso pos).2.1 _).mp u.mesh
  obtain ⟨t,l,rfl,rfl⟩ := u.tree
  exact Nat.le_antisymm (height_upper l) d

def Holds (H : Gates) (x : Rat) := ∃ h, Uses H x h

theorem Holds.keep (u : Holds H x) (G : Gates) : Holds (G++H) x := by
  obtain ⟨h,v⟩ := u
  exact ⟨_,v.keep G⟩

theorem raised_fits (u : Uses H x i) (v : Uses H y j)
    (l : x < y+1) (e : j ≤ i) : x+bit (i+1) < y+1 := by
  have := (((v.mesh.finer e).add (OnMesh.one i)).sub u.mesh).minimal (by grind only)
  have := bit_twice i
  have := bit_pos (i+1)
  grind only

theorem insertGate {g : Rat × Rat} {J : Gates} {a : Rat} {b : Nat} :
        Uses (J++H) a b → Uses (J++g::H) a b := by
      induction J generalizing a b with
      | nil => exact fun u => .old u
      | cons w J ih =>
        intro e
        cases e with
        | zero => exact .zero
        | old t => exact .old (ih t)
        | fuse v w p q => exact .fuse (ih v) (ih w) p q

/-- Copy just a longest path and share all other branches. -/
theorem Uses.raiseOne (u : Uses H x h) :
    ∃ G : Gates, G.length = h+1 ∧ Uses (G++H) (x+bit (h+1)) (h+1) := by
  induction u with
  | @zero H =>
    refine ⟨[(0,0)],rfl,?_⟩
    rw [show (0:Rat)+bit (0+1)=(0+0+1)/2 by simp [bit]; grind]
    exact .fuse .zero .zero (by grind) (by grind)
  | @old H x h g u ih =>
    obtain ⟨G,l,v⟩ := ih
    -- Insert the unused old gate below all new gates.
    exact ⟨G,l,insertGate v⟩
  | @fuse H x i y j u v a b ih jh =>
    by_cases le : j ≤ i
    · rw [Nat.max_eq_left le]
      obtain ⟨G,l,t⟩ := ih
      have f := raised_fits u v a le
      have p := bit_pos (i+1)
      have q := bit_twice (i+1)
      have w := Uses.fuse t (v.keep G) f (by grind only)
      rw [Nat.max_eq_left (show j ≤ i+1 by omega)] at w
      rw [show (x+y+1)/2+bit (i+1+1)=(x+bit (i+1)+y+1)/2 by grind]
      exact ⟨(x+bit (i+1),y)::G,by simp [l],insertGate w⟩
    · have le' : i ≤ j := by omega
      rw [Nat.max_eq_right le']
      obtain ⟨G,l,t⟩ := jh
      have f := raised_fits v u b le'
      have p := bit_pos (j+1)
      have q := bit_twice (j+1)
      have w := Uses.fuse t (u.keep G) f (by grind only)
      rw [Nat.max_eq_left (show i ≤ j+1 by omega)] at w
      rw [show (x+y+1)/2+bit (j+1+1)=(y+bit (j+1)+x+1)/2 by grind]
      exact ⟨(y+bit (j+1),x)::G,by simp [l],insertGate w⟩


/-- The height of each newly raised result is the next precision.
The i-th increment thus uses exactly i gates. -/
theorem Uses.successors (u : Uses H x h) (l : h ≤ j) :
    ∃ G : Gates, G.length ≤ (j-h)*j ∧
      Uses (G++H) (x+bit h-bit j) j := by
  induction l with
  | refl =>
    refine ⟨[],by simp,?_⟩
    rwa [show x+bit h-bit h=x by grind only]
  | @step j l ih =>
    obtain ⟨G,g,v⟩ := ih
    obtain ⟨P,a,t⟩ := v.raiseOne
    refine ⟨P++G,?_,?_⟩
    · change h ≤ j at l
      rw [List.length_append,a,show j+1-h=j-h+1 by omega,Nat.add_mul,Nat.mul_succ]
      omega
    · rw [List.append_assoc,show x+bit h-bit (j+1)=x+bit h-bit j+bit (j+1) by
        have := bit_twice j; grind only]
      exact t

def Build (H : Gates) (x : Rat) (n : Nat) :=
  ∃ G : Gates, G.length ≤ n ∧ Holds (G++H) x

theorem Build.mono (u : Build H x i) (l : i ≤ j) : Build H x j := by
  obtain ⟨G,b,v⟩ := u
  exact ⟨G,Nat.le_trans b l,v⟩

theorem Build.thenDo (u : Build H x i)
    (v : ∀ G : Gates, Holds (G++H) x → Build (G++H) y j) :
    Build H y (i+j) := by
  obtain ⟨G,b,r⟩ := u
  obtain ⟨P,a,q⟩ := v G r
  exact ⟨P++G,by rw [List.length_append]; omega,by rwa [List.append_assoc]⟩

theorem Holds.fusion (u : Holds H x) (v : Holds H y) (a : x < y+1) (b : y < x+1)
    (e : 2*z=x+y+1) : Build H z 1 := by
  obtain ⟨i,l⟩ := u
  obtain ⟨j,r⟩ := v
  rw [show z=(x+y+1)/2 by grind]
  exact ⟨[(x,y)],Nat.le_refl _,_,.fuse l r a b⟩

theorem Holds.wall (u : Holds H x) : Build H (x+1) 2 := by
  have a := u.fusion u (z:=x+1/2) (by grind) (by grind) (by grind)
  exact a.thenDo (j:=1) fun _ v => v.fusion v (by grind) (by grind) (by grind)

theorem single (H : Gates) (j : Nat) : Build H (1-bit j) j := by
  induction j with
  | zero =>
    rw [bit,Rat.sub_self]
    exact ⟨[],Nat.le_refl _,_,.zero⟩
  | succ j ih =>
    apply ih.thenDo
    intro G v
    have z : Holds (G++H) 0 := ⟨0,.zero⟩
    have := bit_pos j
    have := below_unit j
    have := bit_twice j
    exact z.fusion v (by grind only) (by grind only) (by grind only)

/-- Reconstruct the previous target at an isolated digit transition.
The new state is y = x - L(x). The incoming digit has weight bit (j+1)
and the unread suffix has value s before doubling. -/
theorem isolated_back {s : Rat} (a : Holds H x) (iso : Isolated Model x) (pos : 0 < x)
    (l : exponent x ≤ j) (lo : 0 ≤ s) (hi : s ≤ bit (j+1))
    (child : Holds H (x-bit (exponent x)+1-2*s)) :
    Build H (x+1-(bit (j+1)+s)) (j*j+1) := by
  obtain ⟨h,u⟩ := a
  have e := u.isolated iso pos
  subst h
  obtain ⟨G,b,c⟩ := u.successors l
  have cost := Nat.le_trans b (Nat.mul_le_mul_right j (Nat.sub_le _ _))
  have d : Build H (x+bit (exponent x)-bit j) (j*j) := ⟨G,cost,_,c⟩
  have p := bit_pos (j+1)
  have m := bit_mono l
  have q := bit_lt (isolated_mesh iso pos).1
  rw [bit] at q
  have t := bit_twice j
  exact d.thenDo fun P f =>
    f.fusion (child.keep P) (by grind only) (by grind only) (by grind only)


/-- Replace the deepest zero just once by 1 - bit n. The one-sided
margin at every ancestor exceeds the scaled increment. -/
theorem Uses.direct (u : Uses H x h) (n : Nat) :
    Build H (x+bit h-bit (h+n)) (h+n) := by
  induction u with
  | @zero H =>
    rw [Nat.zero_add,bit,Rat.zero_add]
    exact single H n
  | @old H x h g u ih =>
    obtain ⟨G,l,i,v⟩ := ih
    exact ⟨G,l,i,insertGate v⟩
  | @fuse H x i y j u v a b ih jh =>
    by_cases le : j ≤ i
    · rw [Nat.max_eq_left le,show i+1+n=i+n+1 by omega]
      have := (((v.mesh.finer le).add (OnMesh.one i)).sub u.mesh).minimal (by grind only)
      have := bit_mono (Nat.le_add_right i n)
      have := bit_pos (i+n)
      have := bit_twice i
      have := bit_twice (i+n)
      obtain ⟨G,d,k,t⟩ := ih
      have f := Holds.fusion (H:=G++H) (x:=x+bit i-bit (i+n))
        (z:=(x+y+1)/2+bit (i+1)-bit (i+n+1))
        ⟨k,t⟩ ⟨_,v.keep G⟩ (by grind only) (by grind only) (by grind only)
      obtain ⟨P,c,r,o⟩ := f
      exact ⟨P++G,by rw [List.length_append]; omega,r,by rw [← List.append_assoc] at o; exact insertGate o⟩
    · have le' : i ≤ j := by omega
      rw [Nat.max_eq_right le',show j+1+n=j+n+1 by omega]
      have := (((u.mesh.finer le').add (OnMesh.one j)).sub v.mesh).minimal (by grind only)
      have := bit_mono (Nat.le_add_right j n)
      have := bit_pos (j+n)
      have := bit_twice j
      have := bit_twice (j+n)
      obtain ⟨G,d,k,t⟩ := jh
      have f := Holds.fusion (H:=G++H) (x:=y+bit j-bit (j+n))
        (z:=(x+y+1)/2+bit (j+1)-bit (j+n+1))
        ⟨k,t⟩ ⟨_,u.keep G⟩ (by grind only) (by grind only) (by grind only)
      obtain ⟨P,c,r,o⟩ := f
      exact ⟨P++G,by rw [List.length_append]; omega,r,by rw [← List.append_assoc] at o; exact insertGate o⟩

theorem prepare (u : Holds H x) (iso : Isolated Model x) (pos : 0 < x)
    (l : exponent x ≤ j) :
    Build H (x+bit (exponent x)-bit j) j := by
  obtain ⟨i,v⟩ := u
  have e := v.isolated iso pos
  have a := v.direct (j-i)
  rwa [show i+(j-i)=j by omega,e] at a

end ENX.Sharing
