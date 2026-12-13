import Pilot.Precision

/-! Applying interval exchange to the digit model. The cutoff is
retained explicitly. There are no abstract block or precision inputs. -/
namespace Pilot.Digit
open Pilot.Exchange
variable {r u v : Rat}

theorem Cell.fixed_data (B : Cell) :
    Isolated Model B.fixed ∧ exponent B.fixed = B.d ∧
    NextLimit Model B.base (B.fixed + bit (exponent B.fixed)) := by
  have kd := B.kd
  let j := B.d-(B.k+1)
  have dj : B.k+(j+1) = B.d := by unfold j; omega
  have f : chain B.base B.k (j+1) = B.fixed := by unfold chain Cell.fixed; rw [dj]
  have s := B.g.chain_succ j
  have g := B.g.chain_gap (j+1)
  rw [f] at s
  rw [f,dj] at g
  have e := (gap_exp B.fixed_mem).unique g
  refine ⟨⟨B.fixed_mem,pred_not_limit s.2⟩,e,?_⟩
  rw [e,show B.fixed + bit B.d = B.base+bit B.k by unfold fixed; grind only]
  exact B.g.nextLimit

theorem limit_ge_one (lim : Limit Model u) : 1 ≤ u := by
  by_cases h : u < 1
  · obtain ⟨j,e⟩ := (first_unit h).mp (modelClosed lim)
    rw [e] at lim
    cases j with
    | zero =>
      rw [bit] at lim
      obtain ⟨z,mz,_,_⟩ := lim (-1) (by grind only)
      have := nonneg mz
      grind only
    | succ j => exact False.elim (pred_not_limit (first_pred j) lim)
  · grind only

theorem small_fusion (s : Split Model r u v) (ord : u ≤ v) (le : r ≤ 1) :
    Model r := by
  obtain ⟨mu,mv,uv,vu,eq⟩ := s
  by_cases h : r = 1
  · rw [h]; exact integer_model 1
  have z : u = 0 := by
    obtain ⟨j,e⟩ := (first_unit (show u < 1 by grind only)).mp mu
    cases j with
    | zero => rw [bit] at e; grind only
    | succ j =>
      have := bit_mono (show 0+1 ≤ j+1 by omega)
      have b := bit_twice 0
      rw [show bit 0 = 1 by rfl] at b
      grind only
  obtain ⟨j,e⟩ := (first_unit (show v < 1 by grind only)).mp mv
  have := bit_twice j
  exact (first_unit (by grind only)).mpr ⟨j+1,by grind only⟩

theorem missing_cell (H : Minimal Model r u v) :
    ∃ B : Cell, B.Contains r ∧ B.left < r ∧ ¬ Model (A r) ∧ B.base < u := by
  have big : 1 < r := by
    by_cases h : r ≤ 1
    · exact False.elim (H.missing (small_fusion H.pair H.ordered h))
    · grind only
  obtain ⟨B,hr⟩ := Cell.exists_cell (show 1 ≤ r by grind only)
  have ne : B.left ≠ r := fun e => H.missing (e ▸ B.left_mem)
  have := hr.1
  have := (B.bounds hr).1
  have := H.pair.2.2.2.1
  have := H.pair.2.2.2.2
  refine ⟨B,hr,by grind only,?_,by grind only⟩
  rw [A_on B hr]
  exact fun h => H.missing ((B.affine hr).mpr h)

theorem concreteExchange (H : Minimal Model r u v) (B : Cell)
    (hr : B.Contains r) (cutoff : B.base + bit B.k < u) :
    ∃ D : Cell, D.Contains v ∧ D.fixed < u ∧
      (∀ n, path A (n+1) u ≤ path A n D.fixed) ∧ bit (D.d+1) < bit (exponent u) := by
  have iu := missing_isolated modelClosed H.missing H.earlier H.pair
  have nx := B.g.nextLimit
  have := limit_ge_one nx.2.2.1
  have := H.ordered
  obtain ⟨D,hv⟩ := Cell.exists_cell (show 1 ≤ v by grind only)
  have upper : v < B.base+1 := by
    have := (B.bounds hr).2
    unfold Cell.top at this
    have := H.pair.2.2.2.2
    have := bit_twice B.k
    grind only
  have right : Split Model v D.fixed (D.child v) := by
    have := (D.strict hv).1
    exact ⟨D.fixed_mem,(D.affine hv).mp H.pair.2.1,by grind only,
      (D.strict hv).2,by unfold Cell.child; grind only⟩
  obtain ⟨ib,e,nz⟩ := D.fixed_data
  obtain ⟨lt,paths,bound⟩ := intervalExchange modelBlocks modelPrecision H iu ib
    D.fixed_pos right (D.strict hv).1 (D.bounds hv).1 upper cutoff nx nz
  rw [e] at bound
  have := bit_twice D.d
  exact ⟨D,hv,lt,paths,by grind⟩

/-- With no cutoff hypothesis, only a chain case or the exchange case
can survive. Equality with the fixed child is already impossible. -/
theorem alternatives (H : Minimal Model r u v) :
    ∃ B : Cell, B.Contains r ∧ B.left < r ∧ ¬ Model (A r) ∧
     ((∃ j, u = chain B.base B.k (j+1) ∧ B.k+(j+1) ≠ B.d) ∨
      (B.base + bit B.k < u ∧ ∃ D : Cell, D.Contains v ∧ D.fixed < u ∧
       (∀ n, path A (n+1) u ≤ path A n D.fixed) ∧ bit (D.d+1) < bit (exponent u))) := by
  obtain ⟨B,hr,lt,bad,lo⟩ := missing_cell H
  refine ⟨B,hr,lt,bad,?_⟩
  by_cases cut : B.base + bit B.k < u
  · exact .inr ⟨cut,concreteExchange H B hr cut⟩
  have iu := missing_isolated modelClosed H.missing H.earlier H.pair
  have ne : B.base+bit B.k ≠ u := fun e => iu.2 (e ▸ B.g.nextLimit.2.2.1)
  obtain ⟨j,eq⟩ := B.g.exhaust iu.1 (by grind only) (by grind only)
  cases j with
  | zero => rw [chain_zero] at eq; grind only
  | succ j =>
    refine .inl ⟨j,eq,?_⟩
    intro same
    unfold chain at eq
    rw [same] at eq
    have e := H.pair.2.2.2.2
    have av : A r = v := by rw [A_on B hr]; unfold Cell.child Cell.fixed; grind only
    exact bad (av.symm ▸ H.pair.2.1)

end Pilot.Digit
