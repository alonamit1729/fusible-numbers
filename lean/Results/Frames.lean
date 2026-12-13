import Results.Clock

/-! Local budgets for Algorithm 1. The first exponent a bounds ranks
of all points at most r. At a restart, rank(reset b) < a, so it can
serve as the second exponent without ordinal multiplication. -/
namespace ENX.Search
open Pilot Pilot.Digit Scan Pay Rank ENX.Ord

structure Cap (h L q j : Nat) (r : Rat) (a : ENX.Ord) : Prop where
  pos : 0 < q
  den : q ≤ 2^L
  grid : OnMesh (r*(q:Rat)) j
  le : r ≤ h
  ok : OK a
  nz : Ord.z < a
  sm : norm a < L+5+j
  above : ∀ t, Model t → t ≤ r → rank h t < a

structure Live (h L q j : Nat) (r y : Rat) (m : Option Rat)
    (a : ENX.Ord) (u : Option ENX.Ord) : Prop extends Cap h L q j r a where
  inv : Inv true r y m
  gy : OnMesh (y*(q:Rat)) j
  fit : Proper a (L+5+j) u
  label : ∀ v, u = some v → Model y ∧ v = rank h y

variable {h L q j i n : Nat} {r y x b t w : Rat} {m : Option Rat}
  {a d : ENX.Ord} {u : Option ENX.Ord}

theorem Cap.later (c : Cap h L q j r a) (l : j ≤ i) : Cap h L q i r a :=
  { c with grid := c.grid.finer l, sm := by have := c.sm; omega }

theorem Live.later (s : Live h L q j r y m a u) (l : j ≤ i) :
    Live h L q i r y m a u :=
  ⟨s.toCap.later l,s.inv,s.gy.finer l,s.fit.later (by omega),s.label⟩

theorem Cap.initial (c : Cap h L q j r a) (p : ¬ Done true r) :
    Live h L q j r r none a none :=
  ⟨c,Inv.initial p,c.grid,True.intro,by simp⟩

theorem Cap.down (c : Cap h L q j r a) (g : OnMesh (w*(q:Rat)) j)
    (mt : Model t) (wt : w < t) (tr : t ≤ r) (mesh : OnMesh t i) (le : i+1 < L+5+j) :
    Cap h L q j w (rank h t) ∧ rank h t < a := by
  have th := Rat.le_trans tr c.le
  obtain ⟨ok,nz⟩ := (profile h).sound _ mt th
  have sm := (profile h).mesh _ _ mt th mesh
  exact ⟨⟨c.pos,c.den,g,by grind only,ok,nz,by omega,
    fun z mz zw => (profile h).mono _ _ mz mt (by grind only) th⟩,c.above _ mt tr⟩

theorem Live.first (s : Live h L q j r y m a u) :
    ∃ d, Cap h L q j (query r y) d ∧ d < a := by
  obtain ⟨t,mt,l,b,g⟩ := first_cap s.inv.nonneg (show r-1/2 < y from s.inv.low)
  exact ⟨_,s.down (query_grid s.grid s.gy) mt l b g (by omega)⟩

theorem Live.second (s : Live h L q j r y m a u) (f : Best true (query r y) x)
    (mx : OnMesh x j) : ∃ d, Cap h L q j (query r x) d ∧ d < a := by
  obtain ⟨l,b,_⟩ := s.inv.middle f (by simp [Hit])
  obtain ⟨t,mt,lt,tr,g⟩ := second_cap f.1 l b s.grid mx s.pos s.den
  exact ⟨_,s.down (query_grid s.grid (scale_mesh mx q)) mt lt tr g (by omega)⟩

theorem Live.again (s : Live h L q j r y m a u) (f : Best true (query r y) x)
    (g : Best true (query r x) b) (mb : OnMesh b j) (ag : Again true r b) :
    ∃ v, Live h L q j r (reset b) (some (update m x b)) a v ∧
      code a v 2 < code a u 0 := by
  have n : ¬ Hit true (query r y) x := by simp [Hit]
  have inv := (s.inv.advance f n g (by simp [Hit])).1 ag
  obtain ⟨_,_,l,vy⟩ := s.inv.middle f n
  obtain ⟨le,_,p,_⟩ := reset_info g g.2.1 l (by simp)
  have pr := s.inv.nonneg
  have low : r-1/2 < reset b := ag
  have mq := p.resolve_left (by grind only)
  have lt : reset b < y := by grind only
  have yh := Rat.le_trans s.inv.high s.le
  have qh := Rat.le_trans inv.high s.le
  have mesh := mesh_reset g.1 mb
  obtain ⟨ok,nz⟩ := (profile h).sound _ mq qh
  have sm := (profile h).mesh _ _ mq qh mesh
  refine ⟨some (rank h (reset b)),⟨s.toCap,inv,scale_mesh mesh _,
    ⟨ok,nz,s.above _ mq inv.high,by omega⟩,?_⟩,restart ?_⟩
  · intro v eq
    cases eq
    exact ⟨mq,rfl⟩
  · intro v e
    obtain ⟨my,eq⟩ := s.label v e
    rw [eq]
    exact (profile h).mono _ _ mq my lt yh

theorem Live.compose (s : Live h L q j r y m a u)
    (c : Cap h L q j t d) (lt : d < a) {k : Nat} (step : k ≤ 1)
    (childCost : Pays (code d none 3) (L+5+j) i)
    (waiting : Pays (code a u k) (L+5+(j+i)) n) :
    Pays (code a u (k+1)) (L+5+j) (i+n) := by
  rw [← Nat.add_assoc] at waiting
  exact Pay.sequence (normal s.ok s.nz s.fit _) (normal c.ok c.nz (u:=none) (t:=L+5+j) True.intro _)
    (normal s.ok s.nz s.fit _) (child lt) (phase (Nat.lt_succ_self _))
    (small c.sm True.intro (by omega) (by omega)) (small s.sm s.fit (by omega) (by omega)) (by omega)
    childCost waiting

end ENX.Search
