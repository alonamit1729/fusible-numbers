import Results.Interpolation
/-! Quantitative lower bounds from tree constructions.
Here exponent x is the maximum *height*, one less than the
denominator exponent of the gap. -/
namespace ENX.Stretch
open Pilot Pilot.Digit

variable {x y a b t : Rat} {k j n : Nat}

theorem edge (ma : Model a) (mb : Model b) (ab : a < b+1) (ba : b < a+1)
    (eq : 2*x = a+b+1) : Model x ∧ exponent b+1 ≤ exponent x := by
  obtain ⟨l,hl,_,el,il⟩ := canonical_exists ma
  obtain ⟨r,hr,_,er,ir⟩ := canonical_exists mb
  obtain ⟨u,m,e,v⟩ := join_at (z:=x) ⟨l,hl,el,il⟩ ⟨r,hr,er,ir⟩ ab ba eq rfl
  have h := height_upper m
  rw [e,v] at h
  exact ⟨e ▸ tree_model m,by omega⟩

/-- If x = a ~ b then x+1 = (a ~ x) ~ (x ~ (b+1)).
Both inner operations are strict even when a = b. -/
theorem double_edge (ma : Model a) (mb : Model b) (ab : a < b+1) (ba : b < a+1)
    (eq : 2*x = a+b+1) : exponent (b+1)+2 ≤ exponent (x+1) := by
  have m := (edge ma mb ab ba eq).1
  have l := (edge ma m (by grind only) (by grind only)
    (x:=(a+x+1)/2) (by grind)).1
  obtain ⟨r,h⟩ := edge m (model_add_one mb) (by grind only) (by grind only)
    (x:=(x+(b+1)+1)/2) (by grind)
  have u := (edge l r (by grind) (by grind) (x:=x+1) (by grind)).2
  omega

theorem wall_double (mx : Model x) : 2*(exponent x+1) ≤ exponent (x+1) := by
  induction e : exponent x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases z : x = 0
    · subst x
      rw [exponent_zero] at e
      have p := (edge zero_model zero_model (by grind) (by grind)
        (x:=1/2) (by grind))
      have q := (edge p.1 p.1 (by grind) (by grind) (x:=0+1) (by grind)).2
      omega
    have pos : 0 < x := by have := nonneg mx; grind only
    obtain ⟨a,m,u,l,r,v⟩ := splitA mx pos
    have step := height_step mx pos
    have d := double_edge m u (by grind only) r v
    have g := ih (exponent (A x)) (by omega) u rfl
    omega


/-- A mesh neighbour above a model point exists up to and including
its gap precision. -/
theorem up (mx : Model x) (m : OnMesh x k) (l : k ≤ exponent x + 1) :
    Model (x+bit k) := by
  have h := gap_exp mx
  have := bit_mono l
  have := bit_pos (exponent x+1)
  have := nonneg mx
  exact round_near h.1.1 (m.add (OnMesh.bit_self _))
    (by grind only) (by grind only) (by grind only)

noncomputable def fuel (x : Rat) := exponent (x+1+1)

/-- This extra translation lets the doubled height finance a long jump.
The pair in the proof is strictly legal for j positive. -/
theorem spend (mx : Model x) (my : Model (x-bit j)) (m : OnMesh x j)
    (p : 0 < j) (l : j ≤ 2*(exponent x+1)) :
    fuel (x-bit j) < fuel x := by
  have g := up (model_add_one mx) (m.add (OnMesh.one _))
    (Nat.le_trans l (Nat.le.step (wall_double mx)))
  have a := bit_pos j
  have b : bit j < 1 := by simpa only [bit] using bit_lt p
  exact (edge g (model_add_one (model_add_one my)) (by grind only)
    (by grind only) (x:=x+1+1) (by grind only)).2

theorem fuel_ge (mx : Model x) : 2*(exponent x+1) ≤ fuel x := by
  have := wall_double mx
  have := wall_double (model_add_one mx)
  unfold fuel
  omega

/-- At a finer displaced point the new digit cannot cancel. -/
theorem fresh (h : OnMesh x k) (lt : k < j) (m : Model (x-bit j)) :
    j ≤ exponent (x-bit j) := by
  by_cases l : j ≤ exponent (x-bit j)
  · exact l
  have g := (gap_exp m).2
  let b := max k (exponent (x-bit j))
  have u := (h.finer (Nat.le_max_left k (exponent (x-bit j)))).sub
    (g.finer (Nat.le_max_right k (exponent (x-bit j))))
  have := bit_pos j
  have := u.minimal (by grind only)
  have := bit_lt (show max k (exponent (x-bit j)) < j by omega)
  grind only

theorem bit_mul (k j : Nat) : bit (k+j) = bit k * bit j := by
  induction j with
  | zero => simp [bit]
  | succ j ih => rw [Nat.add_succ]; change bit (k+j)/2 = bit k * (bit j/2); rw [ih]; grind

/-- A copy of the last bit-r interval below x+1, scaled by 2^-s,
whose right endpoint is X. -/
structure Copy (x : Rat) (r s : Nat) (X : Rat) : Prop where
  top : Model X
  mesh : OnMesh X (r+s)
  room : r+s ≤ exponent X
  maps : ∀ d, 0 ≤ d → d ≤ bit r → Model (x+1-d) → Model (X-d*bit s)

variable {r s : Nat} {X : Rat}

theorem Copy.point (h : Copy x r s X) (mx : Model x) (m : OnMesh x r)
    (l : r ≤ j) : Model (X-bit (j+s)) := by
  rw [bit_mul]
  exact h.maps _ (Rat.le_of_lt (bit_pos _)) (bit_mono l)
    (one_bit_below mx (m.finer l))

theorem shrinkWide (mx : Model x) (l : 0 ≤ t) (u : t ≤ 2)
    (g : Model (x+1-t)) (n : Nat) : Model (x+1-t*bit n) := by
  induction n with
  | zero => rwa [bit,Rat.mul_one]
  | succ n ih =>
    have v := Rat.mul_nonneg l (Rat.le_of_lt (bit_pos n))
    have le := Rat.mul_le_mul_of_nonneg_left (below_unit n) l
    rw [Rat.mul_one] at le
    rw [show bit (n+1)=bit n/2 by rfl,show t*(bit n/2)=t*bit n/2 by grind]
    by_cases a : t*bit n = 0
    · rw [a,show x+1-(0:Rat)/2=x+1 by grind]; exact model_add_one mx
    by_cases b : t*bit n = 2
    · rw [b,show x+1-(2:Rat)/2=x by grind]; exact mx
    exact (edge mx ih (by grind only) (by grind only) (by grind)).1

theorem Copy.child (h : Copy x r s X) (mx : Model x) (m : OnMesh x k)
    (kr : k ≤ j) (lt : r < j) :
    Copy (x-bit k) k (j-k+s) (X-bit (j+s)) := by
  have a : bit (j+s) = bit k * bit (j-k+s) := by
    rw [← bit_mul,show k+(j-k+s)=j+s by omega]
  have top : Model (X-bit (j+s)) := by
    rw [bit_mul]
    exact h.maps _ (Rat.le_of_lt (bit_pos _)) (bit_mono (by omega))
      (one_bit_below mx (m.finer kr))
  refine ⟨top,?_,?_,?_⟩
  · rw [show k+(j-k+s)=j+s by omega]
    exact (h.mesh.finer (by omega)).sub (OnMesh.bit_self _)
  · rw [show k+(j-k+s)=j+s by omega]
    exact fresh h.mesh (by omega) top
  intro d dl du md
  rw [show x-bit k+1-d=x+1-(bit k+d) by grind only] at md
  have p := bit_pos k
  have v : 0 ≤ bit k+d := by grind only
  have q := Rat.le_of_lt (bit_pos (j-k))
  have z : (bit k+d)*bit (j-k) ≤ bit r := by
    have u := Rat.mul_le_mul_of_nonneg_right (show bit k+d ≤ bit k+bit k by grind only) q
    rw [Rat.add_mul (bit k) (bit k),← bit_mul,show k+(j-k)=j by omega] at u
    have := bit_mono (show r+1 ≤ j by omega)
    have := bit_twice r
    grind only
  have b : Model (x+1-(bit k+d)*bit (j-k)) := by
    apply shrinkWide mx v _ md
    have := below_unit k
    grind only
  have out := h.maps _ (Rat.mul_nonneg v q) z b
  rwa [a,bit_mul (j-k) s,show X-bit k*(bit (j-k)*bit s)-d*(bit (j-k)*bit s) =
    X-(bit k+d)*bit (j-k)*bit s by grind]

end ENX.Stretch
