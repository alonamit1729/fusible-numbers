import Results.Bounds

/-! Big-step semantics of ENX Table 1. A frame carries the running
minimum (none = infinity). Count procedure entries, not loop iterations.
The flag is true for Algorithm 1 and false for Algorithm 3. -/
namespace ENX.Search
open Pilot Pilot.Digit Scan

def query (r y : Rat) := 2*r-y-1
def reset (b : Rat) := b - 1/(b.den : Rat)
def update (a : Option Rat) (x b : Rat) :=
  let z := (x+b+1)/2
  match a with
  | none => z
  | some t => if z < t then z else t

inductive Frame where
  | call (r : Rat)
  | loop (r y : Rat) (a : Option Rat)
  | first (r y : Rat) (a : Option Rat) (x : Rat)
  | second (r x : Rat) (a : Option Rat) (b : Rat)
open Frame

def Done (s : Bool) (r : Rat) := meets s r 0
def Hit (s : Bool) (u x : Rat) := s = false ∧ x = u
def Again (s : Bool) (r b : Rat) := meets s (r-1/2) (reset b)

inductive Run (s : Bool) : Frame → Rat → Nat → Prop where
  | base : Done s r → Run s (.call r) 0 1
  | start : ¬ Done s r → Run s (.loop r r none) z c → Run s (.call r) z (1+c)
  | left : Run s (.call (query r y)) x i → Run s (.first r y a x) z j →
      Run s (.loop r y a) z (i+j)
  | exactL : Hit s (query r y) x → Run s (.first r y a x) r 0
  | right : ¬ Hit s (query r y) x → Run s (.call (query r x)) b i →
      Run s (.second r x a b) z j → Run s (.first r y a x) z (i+j)
  | exactR : Hit s (query r x) b → Run s (.second r x a b) r 0
  | stop : ¬ Hit s (query r x) b → ¬ Again s r b →
      Run s (.second r x a b) (update a x b) 0
  | more : ¬ Hit s (query r x) b → Again s r b →
      Run s (.loop r (reset b) (some (update a x b))) z c → Run s (.second r x a b) z c

theorem Run.unique {s f z c} (h : Run s f z c) :
    ∀ {w d}, Run s f w d → z = w ∧ c = d := by
  induction h <;> intro w d g <;> cases g <;> grind


variable {s : Bool} {r u x y t b w : Rat} {a : Option Rat} {k : Nat}

theorem meet (s : Bool) (r x : Rat) :
    meets s r x ↔ r ≤ x ∧ (s = true → r < x) := by
  cases s <;> simp [meets] <;> grind only

theorem join (mx : Model x) (my : Model y) (xy : x < y+1) (yx : y < x+1) :
    Model ((x+y+1)/2) :=
  (model_eq_fusible _).mpr (.fuse _ _ (model_subset_fusible mx)
    (model_subset_fusible my) xy yx)

theorem shift (mx : Model x) (d : Nat) : Model (x+1-bit d) := by
  induction d with
  | zero => rw [bit,show x+1-1=x by grind only]; exact mx
  | succ d ih =>
    have := bit_pos d
    have := below_unit d
    rw [bit, show x+1-bit d/2 = (x+(x+1-bit d)+1)/2 by grind only]
    exact join mx ih (by grind only) (by grind only)

theorem reset_eq (m : Model b) : reset b = b-bit b.den.log2 := by
  have e := congrArg (fun d : Nat => (d:Rat)) (den_power (model_dyadic m))
  simp only [Rat.natCast_pow,Rat.natCast_ofNat] at e
  unfold reset
  rw [bit_formula,e]

theorem reset_pred (h : Best s u b) (lt : u < b) (p : 0 < b) :
    Pred Model b (reset b) := by
  have iso : Exchange.Isolated Model b := by
    refine ⟨h.1,fun lim => ?_⟩
    obtain ⟨c,mc,uc,cb⟩ := lim u lt
    have := h.2.2 c mc ((meet ..).mpr (by grind only))
    grind only
  obtain ⟨_,align,pred,_⟩ := isolated_mesh iso p
  have l := (align _).mp (den_mesh (den_power (model_dyadic h.1)))
  have g := precision_le ((align _).mpr (Nat.le_refl _))
  rwa [reset_eq h.1,show b.den.log2 = exponent b by omega]

theorem reset_info (h : Best s u b) (lt : u < b) (lo : -1 ≤ u) (sl : s = false → -1 < u) :
    reset b ≤ u ∧ (s = false → reset b < u) ∧
    (reset b = -1 ∨ Model (reset b)) ∧
    (∀ z, Model z → z < b → z ≤ reset b) := by
  have nb := nonneg h.1
  by_cases pb : 0 < b
  · obtain ⟨m,l,pre⟩ := reset_pred h lt pb
    have n : ¬ meets s u (reset b) := fun g => Rat.not_le.mpr l (h.2.2 _ m g)
    rw [meet] at n
    exact ⟨by grind,by grind,.inr m,pre⟩
  · have e : b = 0 := by grind only
    have q : reset b = -1 := by rw [e, reset_eq zero_model, show (0:Rat).den.log2 = 0 by rfl, bit]; grind only
    exact ⟨by grind only,by grind only,.inl q,fun z m _ => by
      have := nonneg m; grind only⟩

theorem half_witness (p : 0 ≤ r) : ∃ t, Model t ∧ r-1/2 < t ∧ t ≤ r := by
  obtain ⟨l,h⟩ := unit_floor p
  have m := integer_model r.floor.toNat
  by_cases e : (r.floor.toNat:Rat)+1/2 ≤ r
  · exact ⟨_,join m m (by grind only) (by grind only),by grind only,by grind only⟩
  · exact ⟨_,m,by grind only,l⟩

theorem second_witness (m : Model x) (lo : r-1 < x) (hi : x ≤ r) :
    ∃ t, Model t ∧ query r x < t ∧ t ≤ r := by
  obtain ⟨d,_,l,h⟩ := band (k:=0) (f:=x+1-r) (by grind only) (by rw [bit]; grind only)
  have := bit_twice d
  unfold query
  exact ⟨_,shift m d, by grind only,by grind only⟩



/-- For each eligible output, either the running minimum already suffices
or some ordered split is still accessible to the first child. -/
structure Inv (s : Bool) (r y : Rat) (a : Option Rat) : Prop where
  live : ¬ Done s r
  high : y ≤ r
  low : meets s (r-1/2) y
  point : y = r ∨ Model y
  valid : ∀ v, a = some v → Model v ∧ meets s r v
  cover : ∀ w, Model w → meets s r w →
    (∃ v, a = some v ∧ v ≤ w) ∨
    ∃ i j, Model i ∧ Model j ∧ meets s (query r y) i ∧ i ≤ j ∧ 2*w = i+j+1

theorem Inv.nonneg (h : Inv s r y a) : 0 ≤ r := by
  have e := h.live
  unfold Done at e
  rw [meet] at e
  grind

theorem Inv.initial (e : ¬ Done s r) : Inv s r r none := by
  refine ⟨e,Rat.le_refl,(meet ..).mpr (by grind only),Or.inl rfl,by simp,?_⟩
  intro w mw ok
  have pw : 0 < w := by
    unfold Done at e
    rw [meet] at e ok
    grind
  obtain ⟨i,j,mi,mj,ij,ji,eq⟩ := positive_split w mw pw
  rw [meet] at ok
  right
  unfold query
  by_cases l : i ≤ j
  · exact ⟨i,j,mi,mj,(meet ..).mpr (by grind only),l,eq⟩
  · exact ⟨j,i,mj,mi,(meet ..).mpr (by grind only),by grind only,by grind only⟩

theorem Inv.left_le (h : Inv s r y a) (f : Best s (query r y) x) : x ≤ r := by
  obtain ⟨t,m,l,g⟩ := half_witness h.nonneg
  have lo := ((meet ..).mp h.low).1
  exact Rat.le_trans (f.2.2 t m ((meet ..).mpr (by unfold query; grind only))) g

theorem strict_of_miss (f : Best s u x) (n : ¬ Hit s u x) : u < x := by
  have := (meet ..).mp f.2.1
  unfold Hit at n
  grind

theorem Inv.middle (h : Inv s r y a) (f : Best s (query r y) x)
    (n : ¬ Hit s (query r y) x) :
    r-1 < x ∧ x ≤ r ∧ -1 ≤ query r x ∧ query r x < y := by
  have := h.nonneg
  have := h.left_le f
  have := h.high
  have lt := strict_of_miss f n
  unfold query at *
  grind only

theorem Inv.right_le (h : Inv s r y a) (f : Best s (query r y) x)
    (n : ¬ Hit s (query r y) x) (g : Best s (query r x) b) : b ≤ r := by
  obtain ⟨l,u,_⟩ := h.middle f n
  obtain ⟨t,m,lo,hi⟩ := second_witness f.1 l u
  exact Rat.le_trans (g.2.2 t m ((meet ..).mpr (by grind only))) hi

theorem Inv.hitL (h : Inv s r y a) (f : Best s (query r y) x)
    (e : Hit s (query r y) x) : Best s r r := by
  have hi := h.high
  have lo := h.left_le f
  have lower := ((meet ..).mp h.low).1
  obtain ⟨es,ex⟩ := e
  subst s
  refine ⟨?_,Rat.le_refl,fun _ _ g => g⟩
  unfold query at ex
  by_cases eq : y = r
  · rw [show r=x+1 by grind only]; exact model_add_one f.1
  · have my := h.point.resolve_left eq
    rw [show r=(x+y+1)/2 by grind only]
    exact join f.1 my (by grind only) (by grind only)

theorem Inv.hitR (h : Inv s r y a) (f : Best s (query r y) x)
    (n : ¬ Hit s (query r y) x) (g : Best s (query r x) b)
    (e : Hit s (query r x) b) : Best s r r := by
  have hi := h.right_le f n g
  obtain ⟨l,u,_⟩ := h.middle f n
  obtain ⟨es,ex⟩ := e
  subst s
  refine ⟨?_,Rat.le_refl,fun _ _ p => p⟩
  unfold query at ex
  by_cases eq : x = r
  · rw [show r=b+1 by grind only]; exact model_add_one g.1
  · rw [show r=(x+b+1)/2 by grind only]
    exact join f.1 g.1 (by grind only) (by grind only)


theorem Inv.advance (h : Inv s r y a) (f : Best s (query r y) x)
    (n : ¬ Hit s (query r y) x) (g : Best s (query r x) b)
    (d : ¬ Hit s (query r x) b) :
    (Again s r b → Inv s r (reset b) (some (update a x b))) ∧
    (¬ Again s r b → Best s r (update a x b)) := by
  obtain ⟨l,u,v,vy⟩ := h.middle f n
  have byle := h.right_le f n g
  have hy := h.high
  have lt := strict_of_miss g d
  have pos : s = false → -1 < query r x := by
    intro es
    have e := h.live
    subst s
    change ¬ r ≤ 0 at e
    unfold query
    grind only
  obtain ⟨q,_,mq,pre⟩ := reset_info g lt v pos
  have cand : Model ((x+b+1)/2) ∧ meets s r ((x+b+1)/2) := by
    unfold query at lt
    exact ⟨join f.1 g.1 (by grind only) (by grind only),(meet ..).mpr (by grind only)⟩
  have up : (Model (update a x b) ∧ meets s r (update a x b)) ∧
      update a x b ≤ (x+b+1)/2 ∧ (∀ t, a = some t → update a x b ≤ t) := by
    cases a with
    | none => exact ⟨cand,Rat.le_refl,by simp⟩
    | some t =>
      have := h.valid t rfl
      simp only [update,Option.some.injEq]
      split <;> grind only
  have cover : ∀ w, Model w → meets s r w → update a x b ≤ w ∨
      (Again s r b ∧ ∃ i j, Model i ∧ Model j ∧ meets s (query r (reset b)) i ∧
        i ≤ j ∧ 2*w = i+j+1) := by
    intro w mw ok
    rcases h.cover w mw ok with ⟨t,et,tw⟩|⟨i,j,mi,mj,oi,ij,ew⟩
    · exact .inl (Rat.le_trans (up.2.2 _ et) tw)
    have xi := f.2.2 _ mi oi
    by_cases jb : j < b
    · have := pre j mj jb
      rw [meet] at ok
      exact .inr ⟨(meet ..).mpr (by grind only),i,j,mi,mj,
        (meet ..).mpr (by unfold query; grind only),ij,ew⟩
    · exact .inl (Rat.le_trans up.2.1 (by grind only))
  constructor
  · intro ag
    have lower := (meet ..).mp ag
    have := h.nonneg
    have mm : Model (reset b) := mq.resolve_left (by grind only)
    refine ⟨h.live,by grind only,ag,.inr mm,?_,?_⟩
    · intro t et
      cases et
      exact up.1
    · intro w mw ok
      rcases cover w mw ok with le|⟨_,pair⟩
      · exact .inl ⟨_,rfl,le⟩
      · exact .inr pair
  · intro endLoop
    exact ⟨up.1.1,up.1.2,fun w mw ok =>
      (cover w mw ok).resolve_right (fun p => endLoop p.1)⟩

def Spec (s : Bool) (z : Rat) : Frame → Prop
  | .call r => Best s r z
  | .loop r y a => Inv s r y a → Best s r z
  | .first r y a x => Inv s r y a → Best s (query r y) x → Best s r z
  | .second r x a b => ∀ y, Inv s r y a → Best s (query r y) x →
      ¬ Hit s (query r y) x → Best s (query r x) b → Best s r z

theorem Run.spec {f z c} (h : Run s f z c) : Spec s z f := by
  induction h with
  | base e => exact ⟨zero_model,e,fun _ mw _ => nonneg mw⟩
  | start e _ ih => exact ih (Inv.initial e)
  | left _ _ il ir => exact fun h => ir h il
  | exactL e => exact fun h f => h.hitL f e
  | right n _ _ il ir => exact fun h f => ir _ h f n il
  | exactR e => exact fun _ h f n g => h.hitR f n g e
  | stop d endLoop => exact fun _ h f n g => (h.advance f n g d).2 endLoop
  | more d ag _ ih => exact fun _ h f n g => ih ((h.advance f n g d).1 ag)

theorem Run.correct {z c} (h : Run s (.call r) z c) : Best s r z := h.spec

end ENX.Search
