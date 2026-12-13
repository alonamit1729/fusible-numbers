import Results.Heights

/-! Height interpolation. Bounds are expressed without any partial
logarithm or ceiling: grid h means the denominator divides 2^h. -/
namespace ENX
open Pilot Pilot.Digit

theorem join_at {a b z : Rat} {i j h : Nat}
    (u : Attains a i) (v : Attains b j) (ab : a < b+1) (ba : b < a+1)
    (sum : 2*z = a+b+1) (he : max i j + 1 = h) : Attains z h := by
  obtain ⟨l,hl,el,il⟩ := u
  obtain ⟨r,hr,er,ir⟩ := v
  refine ⟨.join l r,⟨hl,hr,(strict_distance _ _).mpr ⟨by grind only,by grind only⟩⟩,?_,?_⟩
  · rw [ENX.value,el,er]; grind
  · rw [height,il,ir,he]

theorem half_nat (n : Nat) : Attains ((n:Rat)/2) n := by
  induction n with
  | zero => exact ⟨.leaf,trivial,by rw [ENX.value]; grind,rfl⟩
  | succ n ih => exact join_at ih ih (by grind only) (by grind only) (by grind) (by omega)

theorem half_mesh (k : Nat) : OnMesh (((k+1:Nat):Rat)/2) (k+1) :=
  ((nat_mesh (k+1) 0).half).finer (by omega)

theorem grid_floor (x : Rat) (k : Nat) :
    ∃ a, OnMesh a k ∧ a ≤ x ∧ x < a+bit k := by
  let z := (x / bit k).floor
  refine ⟨(z:Rat)*bit k,⟨z,rfl⟩,?_,?_⟩
  · have h := Rat.floor_le (x / bit k)
    apply Classical.byContradiction
    intro n
    have l : x / bit k < (z:Rat) := (Rat.div_lt_iff (bit_pos k)).mpr (Rat.not_le.mp n)
    exact Rat.not_le.mpr l h
  · have l := (Rat.div_lt_iff (bit_pos k)).mp (Rat.lt_floor_add_one (x / bit k))
    rw [Rat.intCast_add,Rat.intCast_one,Rat.add_mul,Rat.one_mul] at l
    exact l

theorem top_strip {z : Rat} {k : Nat} (mesh : OnMesh z (k+1))
    (lo : (k:Rat) < 2*z) (hi : 2*z ≤ ((k+1:Nat):Rat)) : Attains z (k+1) := by
  induction k generalizing z with
  | zero =>
    have := mesh.minimal (by grind)
    have := bit_twice 0
    rw [bit] at this
    rw [show z = ((1:Nat):Rat)/2 by grind]
    exact half_nat 1
  | succ k ih =>
    obtain ⟨a,ma,al,au⟩ := grid_floor (z-1/2) (k+1)
    let b := 2*z-1-a
    have mb : OnMesh b (k+1) := (mesh.twice.sub (OnMesh.one _)).sub ma
    have sum : 2*z = a+b+1 := by unfold b; grind only
    have diff : b-a ≤ bit (k+1) := by
      by_cases h : b-a ≤ bit (k+1)
      · exact h
      have := ((mb.sub ma).sub (OnMesh.bit_self _)).minimal (by grind only)
      grind
    have ab : a ≤ b := by grind
    have lb : (k:Rat) < 2*b := by grind
    have ub : 2*b ≤ ((k+1:Nat):Rat) := by
      by_cases le : b ≤ ((k+1:Nat):Rat)/2
      · grind
      have := (mb.sub (half_mesh k)).minimal (by grind only)
      grind
    have la : (k:Rat) ≤ 2*a := by
      by_cases le : (k:Rat)/2 ≤ a
      · grind
      have mk := (nat_mesh k k).half
      have := (mk.sub ma).minimal (by grind only)
      grind
    have ra : ∃ i, i ≤ k+1 ∧ Attains a i := by
      by_cases e : (k:Rat) = 2*a
      · rw [show a = (k:Rat)/2 by grind]
        exact ⟨k,by omega,half_nat _⟩
      exact ⟨_,Nat.le_refl _,ih ma (by grind only) (by grind only)⟩
    obtain ⟨i,ii,ai⟩ := ra
    have := bit_lt (show 0 < k+1 by omega)
    rw [bit] at this
    exact join_at ai (ih mb lb ub) (by grind only) (by grind only) sum (by omega)

/-- A long branch based at a. No numerical bound on the tree for a. -/
theorem rising_branch {a : Rat} (ma : Model a) (k : Nat) :
    ∃ i, k ≤ i ∧ Attains (a+1-bit k) i := by
  obtain ⟨t,ht,et⟩ := (tree_iff _).mpr (model_subset_fusible ma)
  have at0 : Attains a (height t) := ⟨t,ht,et,rfl⟩
  induction k with
  | zero =>
    rw [bit,show a+1-1=a by grind only]
    exact ⟨_,Nat.zero_le _,at0⟩
  | succ k ih =>
    obtain ⟨i,le,p⟩ := ih
    have := bit_pos k
    have := below_unit k
    have := bit_twice k
    exact ⟨max (height t) i+1,by omega,
      join_at at0 p (by grind only) (by grind only) (by grind only) rfl⟩

theorem force_height {a : Rat} {k : Nat} (ma : Model a) (off : ¬ OnMesh a k) :
    k+1 ≤ exponent a := by
  by_cases e : exponent a ≤ k
  · exact False.elim (off ((gap_exp ma).2.finer e))
  omega

/-- One child must be tall enough. The other can always be shortened. -/
def Interpolate (h : Nat) : Prop :=
  ∀ x : Rat, Model x → OnMesh x h → 2*x ≤ (h:Rat) → h ≤ exponent x → Attains x h

theorem shorter {x : Rat} {h : Nat} (ih : Interpolate h) (m : Model x)
    (mx : OnMesh x h) (ub : 2*x ≤ (h:Rat)) :
    ∃ i, i ≤ h ∧ Attains x i := by
  by_cases le : h ≤ exponent x
  · exact ⟨h,Nat.le_refl _,ih _ m mx ub le⟩
  obtain ⟨t,ht,_,et,eq⟩ := canonical_exists m
  exact ⟨exponent x,by omega,_,ht,et,eq⟩

theorem combine {a b z : Rat} {h : Nat} (ih : Interpolate h)
    (ma : Model a) (mb : Model b) (aa : OnMesh a h) (bb : OnMesh b h)
    (la : 2*a ≤ (h:Rat)) (lb : 2*b ≤ (h:Rat)) (ab : a < b+1) (ba : b < a+1)
    (eq : 2*z = a+b+1) (large : h ≤ exponent a ∨ h ≤ exponent b) :
    Attains z (h+1) := by
  rcases large with ha|hb
  · obtain ⟨i,le,hi⟩ := shorter ih mb bb lb
    exact join_at (ih _ ma aa la ha) hi ab ba eq (by omega)
  · obtain ⟨i,le,hi⟩ := shorter ih ma aa la
    exact join_at hi (ih _ mb bb lb hb) ab ba eq (by omega)


theorem adjust {z a b : Rat} {k : Nat} (ih : Interpolate (k+1))
    (mz : OnMesh z (k+2)) (ub : 2*z ≤ ((k+1:Nat):Rat))
    (ma : Model a) (mb : Model b) (ab : a ≤ b) (ba : b < a+1)
    (sum : 2*z = a+b+1) (large : k+1 ≤ exponent b) :
    Attains z (k+2) := by
  have ms := mz.twice.sub (OnMesh.one _)
  have a0 := nonneg ma
  by_cases al : OnMesh a (k+1)
  · have bl := ms.sub al
    rw [show 2*z-1-a=b by grind only] at bl
    exact combine ih ma mb al bl (by grind only) (by grind only)
      (by grind only) ba sum (.inr large)
  obtain ⟨u,v,um,vm,mu,mv,ua,au,va,av,_⟩ := mesh_rounding ma (k+1)
  have ut : u < a := by
    have ne : u ≠ a := fun e => al (e ▸ um)
    grind only
  have vt : a < v := by
    have ne : v ≠ a := fun e => al (e ▸ vm)
    grind only
  let w := 2*z-1-u
  have wm : OnMesh w (k+1) := ms.sub um
  have ew : 2*z=u+w+1 := by unfold w; grind only
  have d := bit_pos (k+1)
  have dv := (vm.sub um).minimal (by grind only)
  have ev : v = u+bit (k+1) := by
    by_cases t : u+bit (k+1) < v
    · have := (vm.sub (um.add (OnMesh.bit_self _))).minimal (by grind only)
      grind only
    grind only
  have uw := (wm.sub um).minimal (by grind only)
  have u0 := nonneg mu
  have mw := round_near mb wm (by grind only) (by grind only) (by grind only)
  let t := w-bit (k+1)
  have tm : OnMesh t (k+1) := wm.sub (OnMesh.bit_self _)
  have et : t = w-bit (k+1) := rfl
  have mt := round_near mb tm (by grind only) (by grind only) (by grind only)
  have hw : 2*w ≤ ((k+1:Nat):Rat) := by
    by_cases l : w ≤ ((k+1:Nat):Rat)/2
    · grind
    have := (wm.sub (half_mesh k)).minimal (by grind only)
    grind
  have a1 := bit_lt (show 0 < k+1 by omega)
  rw [bit] at a1
  have inward : k+1 ≤ exponent v ∨ k+1 ≤ exponent t → Attains z (k+2) := by
    intro big
    exact combine ih mv mt vm tm (by grind only) (by grind only)
      (by grind only) (by grind only) (by grind only) big
  by_cases cv : OnMesh v k
  · by_cases ct : OnMesh t k
    · have twice := bit_twice k
      by_cases legalOut : w < u+1
      · have off : ¬ OnMesh u k := by
          intro cu
          have := (cv.sub cu).minimal (by grind only)
          grind only
        exact combine ih mu mw um wm (by grind only) hw (by grind only)
          legalOut ew (.inl (force_height mu off))
      have wEq : w = u+1 := by
        by_cases gt : u+1 < w
        · have coarse := ((ct.sub cv).add (OnMesh.bit_self k)).sub (OnMesh.one k)
          have := coarse.minimal (by grind only)
          grind only
        grind only
      obtain ⟨i,le,s,hs,es,hh⟩ := rising_branch mu (k+1)
      have eq : ENX.value s = t := by grind only
      have := height_upper hs
      rw [eq,hh] at this
      exact inward (.inr (Nat.le_trans le this))
    · exact inward (.inr (force_height mt ct))
  · exact inward (.inl (force_height mv cv))

theorem interpolate (h : Nat) : Interpolate h := by
  induction h with
  | zero =>
    intro x mx _ ub _
    have := nonneg mx
    exact ⟨.leaf,trivial,by rw [ENX.value]; grind,rfl⟩
  | succ k ih =>
    intro x mx m ub tall
    by_cases hi : (k:Rat) < 2*x
    · exact top_strip m hi ub
    have pos : 0 < x := by
      have := nonneg mx
      by_cases zero : x = 0
      · rw [zero,exponent_zero] at tall
        omega
      grind only
    cases k with
    | zero => grind
    | succ k =>
      obtain ⟨c,mc,ma,ca,ac,eq⟩ := splitA mx pos
      rw [height_step mx pos] at tall
      exact adjust ih m (by grind only) mc ma ca ac eq (by omega)

/-- The conjunction on the right is precisely
max(denominator exponent, ceiling(2x)) ≤ h ≤ maximum height. -/
theorem height_interval (x : Point) (h : Nat) :
    Attains x.val h ↔ OnMesh x.val h ∧ 2*x.val ≤ (h:Rat) ∧ h ≤ exponent x.val := by
  constructor
  · rintro ⟨t,ht,e,rfl⟩
    rw [←e]
    exact ⟨(tree_bounds t).1,(tree_bounds t).2,height_upper ht⟩
  · rintro ⟨m,u,b⟩
    exact interpolate h x.val ((model_eq_fusible _).mpr (ordinary x)) m u b

/-- A statement entirely about legal trees, without model terminology. -/
theorem intermediate_heights (l r : Tree) (hl : legal l) (hr : legal r)
    (same : ENX.value l = ENX.value r) (h : Nat)
    (lo : height l ≤ h) (hi : h ≤ height r) :
    ∃ t, legal t ∧ ENX.value t = ENX.value l ∧ height t = h := by
  have upper := height_upper hr
  rw [←same] at upper
  exact interpolate h _ (tree_model hl) ((tree_bounds l).1.finer lo)
    (Rat.le_trans (tree_bounds l).2 (Rat.natCast_le_natCast.mpr lo))
    (Nat.le_trans hi upper)

end ENX
