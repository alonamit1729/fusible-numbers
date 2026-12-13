import Results.Weak

/-! Termination for arbitrary rational inputs. For strict search use
two least-counterexample arguments over model points. No recursion
on a dense rational interval or assumption of ENX Lemma 2.18. -/
namespace ENX.Search
open Pilot Pilot.Digit Scan
variable {r y x b u : Rat} {a : Option Rat}

def Halts (f : Frame) := ∃ z c, Run true f z c

theorem strict_step (h : Inv true r y a)
    (children : ∀ u t, Model t → u < t → t ≤ r → Halts (.call u))
    (rest : ∀ q d, Model q → q < y → Inv true r q d → Halts (.loop r q d)) :
    Halts (.loop r y a) := by
  obtain ⟨t,m,l,g⟩ := half_witness h.nonneg
  have lo := ((meet ..).mp h.low).1
  obtain ⟨x,c,rx⟩ := children (query r y) t m (by unfold query; grind only) g
  have f := rx.correct
  have n : ¬ Hit true (query r y) x := by simp [Hit]
  obtain ⟨ll,uu,v,vy⟩ := h.middle f n
  obtain ⟨w,mw,vw,wr⟩ := second_witness f.1 ll uu
  obtain ⟨b,d,rb⟩ := children _ _ mw vw wr
  have f' := rb.correct
  have n' : ¬ Hit true (query r x) b := by simp [Hit]
  by_cases ag : Again true r b
  · have next := (h.advance f n f' n').1 ag
    obtain ⟨q,_,mq,_⟩ := reset_info f' (strict_of_miss f' n') v (by simp)
    have low : r-1/2 < reset b := ag
    have := h.nonneg
    obtain ⟨z,e,re⟩ := rest _ _ (mq.resolve_left (by grind only)) (by grind only) next
    exact ⟨_,_,.left rx (.right n rb (.more n' ag re))⟩
  · exact ⟨_,_,.left rx (.right n rb (.stop n' ag))⟩

theorem strict_frame (r : Rat)
    (children : ∀ u t, Model t → u < t → t ≤ r → Halts (.call u)) :
    Halts (.call r) := by
  by_cases e : Done true r
  · exact ⟨_,_,.base e⟩
  have loops : ∀ y a, Model y → Inv true r y a → Halts (.loop r y a) := by
    intro y a my h
    apply Classical.byContradiction
    intro bad
    obtain ⟨t,_,⟨d,inv,fail⟩,minim⟩ := modelOrdered
      (fun t => ∃ d, Inv true r t d ∧ ¬ Halts (.loop r t d)) ⟨y,my,a,h,bad⟩
    refine fail (strict_step inv children ?_)
    intro q a mq qt iq
    exact Classical.byContradiction fun no =>
      Rat.not_le.mpr qt (minim q mq ⟨a,iq,no⟩)
  obtain ⟨z,c,run⟩ := strict_step (Inv.initial e) children
    (fun q d m _ i => loops q d m i)
  exact ⟨_,_,.start e run⟩

theorem strict_halts (r : Rat) : Halts (.call r) := by
  apply Classical.byContradiction
  intro bad
  have f := strict_ok r
  obtain ⟨t,_,⟨v,vt,fail⟩,minim⟩ := modelOrdered
    (fun t => ∃ v, v < t ∧ ¬ Halts (.call v))
    ⟨_,f.1,r,f.2.1,bad⟩
  refine fail (strict_frame v ?_)
  intro u w mw uw wv
  exact Classical.byContradiction fun no =>
    Rat.not_le.mpr (show w < t by grind only) (minim w mw ⟨u,uw,no⟩)

theorem nd_query (nr : ¬ Dyadic r) (e : y = r ∨ Dyadic y) :
    ¬ Dyadic (query r y) := by
  intro d
  have one : Dyadic 1 := ⟨0,OnMesh.one 0⟩
  rcases e with e|dy
  · exact nr (by rw [show r = query r y + 1 by unfold query; grind only]; exact d.add one)
  · obtain ⟨k,m⟩ := (d.add one).add dy
    rw [show query r y + 1 + y = 2*r by unfold query; grind only] at m
    have half := m.half
    rw [show (2*r)/2 = r by grind only] at half
    exact nr ⟨_,half⟩

theorem dy_reset (m : Model b) : Dyadic (reset b) := by
  obtain ⟨k,mb⟩ := model_dyadic m
  exact ⟨k,mesh_reset m mb⟩

theorem nd_guard (nr : ¬ Dyadic r) (m : Model b) :
    Again true r b ↔ Again false r b := by
  have ne : reset b ≠ r-1/2 := by
    intro e
    have bit1 : Dyadic (1/2) := ⟨1,OnMesh.bit_self 1⟩
    have h := (dy_reset m).add bit1
    rw [show reset b + 1/2 = r by grind only] at h
    exact nr h
  change r-1/2 < reset b ↔ r-1/2 ≤ reset b
  grind only

def OffGrid : Frame → Prop
  | .call r => ¬ Dyadic r
  | .loop r y _ => ¬ Dyadic r ∧ (y = r ∨ Dyadic y)
  | .first r y _ x => ¬ Dyadic r ∧ (y = r ∨ Dyadic y) ∧ Model x
  | .second r x _ b => ¬ Dyadic r ∧ Model x ∧ Model b

theorem off_miss (nr : ¬ Dyadic r) (e : y = r ∨ Dyadic y) (m : Model x) :
    ¬ Hit false (query r y) x := by
  rintro ⟨_,eq⟩
  exact nd_query nr e (eq ▸ model_dyadic m)

theorem Run.copy {f z c} (h : Run true f z c) :
    OffGrid f → Run false f z c := by
  induction h with
  | base e =>
    intro _
    exact .base (Rat.le_of_lt e)
  | @start r z c e _ ih =>
    intro nr
    have ne : r ≠ 0 := fun eq => nr (eq.symm ▸ model_dyadic zero_model)
    change ¬ r < 0 at e
    exact .start (show ¬ r ≤ 0 by grind only) (ih ⟨nr,.inl rfl⟩)
  | left h _ il ir =>
    rintro ⟨nr,e⟩
    exact .left (il (nd_query nr e)) (ir ⟨nr,e,h.correct.1⟩)
  | exactL e => simp [Hit] at e
  | right _ h _ il ir =>
    rintro ⟨nr,e,m⟩
    exact .right (off_miss nr e m) (il (nd_query nr (.inr (model_dyadic m))))
      (ir ⟨nr,m,h.correct.1⟩)
  | exactR e => simp [Hit] at e
  | stop _ no =>
    rintro ⟨nr,m,mb⟩
    exact .stop (off_miss nr (.inr (model_dyadic m)) mb) (fun g => no ((nd_guard nr mb).mpr g))
  | more _ ag _ ih =>
    rintro ⟨nr,m,mb⟩
    exact .more (off_miss nr (.inr (model_dyadic m)) mb)
      ((nd_guard nr mb).mp ag) (ih ⟨nr,.inr (dy_reset mb)⟩)


theorem nondyadic_runs (nr : ¬ Dyadic r) (z : Rat) (c : Nat) :
    Run false (.call r) z c ↔ Run true (.call r) z c := by
  constructor
  · intro h
    obtain ⟨w,d,run⟩ := strict_halts r
    obtain ⟨rfl,rfl⟩ := h.unique (run.copy nr)
    exact run
  · exact fun h => h.copy nr

/-- Agreement of the original searches with the verified digit algorithms,
including termination and a unique call count on every rational input. -/
theorem searches (r : Rat) :
    ∃ i j, (∀ z c, Run true (.call r) z c ↔ z = strict r ∧ c = i) ∧
      (∀ z c, Run false (.call r) z c ↔ z = weak r ∧ c = j) ∧
      (¬ Dyadic r → i = j) := by
  obtain ⟨w,i,h⟩ := strict_halts r
  have ex : ∃ y j, Run false (.call r) y j := by
    by_cases d : Dyadic r
    · obtain ⟨_,m⟩ := d
      obtain ⟨_,_,run,_⟩ := weak_bound m
      exact ⟨_,_,run⟩
    · exact ⟨_,_,h.copy d⟩
  obtain ⟨y,j,g⟩ := ex
  have e := h.correct.unique (strict_ok r)
  have l := g.correct.unique (weak_ok r)
  subst w y
  exact ⟨i,j,fun z c => ⟨fun p => p.unique h,by rintro ⟨rfl,rfl⟩; exact h⟩,
    fun z c => ⟨fun p => p.unique g,by rintro ⟨rfl,rfl⟩; exact g⟩,
    fun d => ((h.copy d).unique g).2⟩
end ENX.Search
