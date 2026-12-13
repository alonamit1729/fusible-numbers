import Pilot.Order

/-!
# The greatest model point below a rational bound

Inside a unit the problem becomes a ceiling problem for deficits. Above a
positive threshold only finitely many leading exponents are possible.
Choose the largest available one and solve the tail problem lower down.
-/
namespace Pilot.Digit

private theorem lastNat (Q : Nat → Prop) (ne : ∃ i, Q i) (n : Nat)
    (bound : ∀ i, Q i → i ≤ n) : ∃ i, Q i ∧ ∀ j, Q j → j ≤ i := by
  induction n with
  | zero =>
    obtain ⟨i,hi⟩ := ne
    exact ⟨i,hi,fun j hj => Nat.le_trans (bound j hj) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases hn : Q (n+1)
    · exact ⟨_, hn, bound⟩
    apply ih
    intro i hi
    have := bound i hi
    have : i ≠ n+1 := fun eq => hn (eq ▸ hi)
    omega

private theorem tailState {x : Rat} {d p : Nat} {ds : List Nat}
    (hne : ds ≠ []) (hr : Run Model x p (d::ds)) :
    ∃ b q, Model b ∧ b < x ∧
      ∀ v, Run Model x p (d::v) ↔ Run Model b q v := by
  rw [Run] at hr
  rcases hr with h | ⟨hx, (⟨hl,hm,_⟩ | ⟨b,hb,_⟩)⟩
  · contradiction
  · have := bit_pos (d-p)
    exact ⟨_,p,hm,by grind only,fun v => run_limit hl hx p d v hm⟩
  · exact ⟨_,p+1,hb.1,hb.2.1,run_pred hb hx p d⟩

def Eligible (x : Rat) (p k : Nat) (t : Rat) (w : List Nat) : Prop :=
  Valid k w ∧ Run Model x p w ∧ t ≤ value w

def WordCeiling (x : Rat) : Prop :=
  ∀ (p k : Nat) (t : Rat), (∃ w, Eligible x p k t w) →
    ∃ w, Eligible x p k t w ∧ ∀ v, Eligible x p k t v → value w ≤ value v

private theorem bestHead {x t : Rat} {p k : Nat} (ht : 0 < t)
    (ne : ∃ w, Eligible x p k t w) :
    ∃ d, (∃ ds, Eligible x p k t (d::ds)) ∧
      ∀ e es, Eligible x p k t (e::es) → e ≤ d := by
  obtain ⟨m,_,lt⟩ := fine_bit ht 0
  let Q := fun d => ∃ ds, Eligible x p k t (d::ds)
  have ex : ∃ d, Q d := by
    obtain ⟨w,hw⟩ := ne
    cases w with
    | nil => have := hw.2.2; rw [value] at this; grind only
    | cons d ds => exact ⟨d,ds,hw⟩
  have bound : ∀ d, Q d → d ≤ m := by
    rintro d ⟨ds,hv,_,hle⟩
    rw [Valid] at hv
    by_cases le : d ≤ m
    · exact le
    have := bit_mono (d := m+1) (e := d) (by omega)
    have := bit_twice m
    have := first_interval hv.2
    grind only
  obtain ⟨d,hd,best⟩ := lastNat Q ex m bound
  exact ⟨d,hd,fun e es h => best e ⟨es,h⟩⟩

private theorem bestTail {x t : Rat} {p k d : Nat}
    (ih : ∀ b, Model b → b < x → WordCeiling b)
    (ne : ∃ ds, Eligible x p k t (d::ds)) :
    ∃ ds, Eligible x p k t (d::ds) ∧
      ∀ vs, Eligible x p k t (d::vs) → value ds ≤ value vs := by
  obtain ⟨ds,hv,hr,ht⟩ := ne
  rw [Valid] at hv
  rw [value] at ht
  by_cases empty : ds = []
  · subst ds
    exact ⟨[],⟨hv,hr,ht⟩,fun vs _ => value_nonneg vs⟩
  obtain ⟨b,q,hb,lt,step⟩ := tailState empty hr
  obtain ⟨ws,⟨hw,rw',tw⟩,best⟩ :=
    ih b hb lt q (d+1) (t-bit d) ⟨ds,hv.2,(step ds).mp hr,by grind only⟩
  refine ⟨ws,⟨⟨hv.1, hw⟩,(step ws).mpr rw',by rw [value]; grind only⟩,?_⟩
  rintro vs ⟨vv,rv,tv⟩
  rw [Valid] at vv
  rw [value] at tv
  exact best vs ⟨vv.2,(step vs).mp rv,by grind only⟩

theorem wordCeiling {a : Rat} (ha : Model a) : WordCeiling a := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨x,_,bad,low⟩ := modelOrdered (fun x => ¬ WordCeiling x) ⟨a,ha,fail⟩
  have ih : ∀ b, Model b → b < x → WordCeiling b := by
    intro b hb lt
    apply Classical.byContradiction
    intro f
    have := low b hb f
    grind only
  apply bad
  intro p k t ne
  by_cases ht : 0 < t
  · obtain ⟨d,ex,top⟩ := bestHead ht ne
    obtain ⟨ds,hd,best⟩ := bestTail ih ex
    refine ⟨d::ds,hd,?_⟩
    intro v hv
    cases v with
    | nil => have := hv.2.2; rw [value] at this; grind only
    | cons e es =>
      have le := top e es hv
      by_cases eq : d = e
      · subst e
        have := best es hv
        simp only [value]
        grind only
      · have h1 := hd.1
        have h2 := hv.1
        rw [Valid] at h1 h2
        apply Classical.byContradiction
        intro f
        have := head_forced h2.2 h1.2 (Rat.le_of_lt (Rat.not_le.mp f))
        omega
  · exact ⟨[],⟨True.intro,True.intro,by rw [value]; grind only⟩,
      fun v _ => value_nonneg v⟩

/-- Rational floor in the model, including the possibility that the
integer at the left endpoint is the only available point of the unit. -/
theorem modelFloor {x : Rat} (hx : 0 ≤ x) :
    ∃ y, Model y ∧ y ≤ x ∧ ∀ z, Model z → z ≤ x → z ≤ y := by
  let n := x.floor.toNat
  have hn : (n : Int) = x.floor := by
    have : (0 : Int) ≤ x.floor := Rat.le_floor_iff.mpr (by simpa using hx)
    exact Int.toNat_of_nonneg this
  have left : (n : Rat) ≤ x := by simpa [← hn, Rat.intCast_natCast] using Rat.floor_le x
  have right : x ≤ (n : Rat) + 1 := by
    apply Rat.le_of_lt
    simpa [← hn, Rat.intCast_natCast] using Rat.lt_floor_add_one x
  let t := (n : Rat) + 1 - x
  have candidates : ∀ z, Model z → z ≤ x → (n : Rat) < z →
      ∃ w, Eligible n 0 1 t w ∧ z = (n : Rat) + 1 - value w := by
    intro z mz zx nz
    obtain ⟨w,hv,hr,eq⟩ := (unit_iff (n := n)).mpr ⟨mz,nz,Rat.le_trans zx right⟩
    exact ⟨w,⟨hv,hr,by unfold t; grind only⟩,eq⟩
  by_cases ne : ∃ w, Eligible n 0 1 t w
  · obtain ⟨w,⟨hv,hr,ht⟩,best⟩ := wordCeiling (integer_model n) 0 1 t ne
    have hw := (integer_test n hv).mpr hr
    have bound := value_lt (k := 0) hv
    rw [bit] at bound
    refine ⟨_,hw,by unfold t at ht; grind only,?_⟩
    intro z mz zx
    by_cases nz : (n : Rat) < z
    · obtain ⟨v,ev,eq⟩ := candidates z mz zx nz
      have := best v ev
      grind only
    · grind only
  · refine ⟨n,integer_model n,left,?_⟩
    intro z mz zx
    apply Classical.byContradiction
    intro f
    obtain ⟨w,hw,_⟩ := candidates z mz zx (Rat.not_le.mp f)
    exact ne ⟨w,hw⟩

/-- A rational approached from strictly below by model points belongs
to the model. This conclusion does not assume fusion closure. -/
theorem modelClosed {x : Rat} (h : Limit Model x) : Model x := by
  obtain ⟨b,⟨n,hb⟩,_,lt⟩ := h (x-1) (by grind only)
  have := (stage_bounds hb).1
  obtain ⟨y,hy,le,best⟩ := modelFloor (x := x) (by grind only)
  by_cases eq : y = x
  · exact eq ▸ hy
  obtain ⟨z,hz,yz,zx⟩ := h y (by grind only)
  have := best z hz (Rat.le_of_lt zx)
  grind only

end Pilot.Digit
