import Pilot.Support

/-! Projection onto the grid of the missing fusion. The actual
carry is represented by its value c, either zero or the mesh step.
The deficits are Q-u and y+1-v, respectively. -/
namespace Pilot.Digit
open Pilot.Exchange

variable {Q y u v r c : Rat} {B D : Cell} {d : Nat}

def Cell.deficit (B : Cell) (r : Rat) := B.cap - B.child r

theorem Cell.base_mesh (B : Cell) : OnMesh B.base B.d :=
  B.g.2.finer (show B.k ≤ B.d by have := B.kd; omega)

theorem Cell.missing_deficit (B : Cell) (h : B.Contains r) (miss : ¬ Model r) :
    0 < B.deficit r ∧ B.deficit r < bit B.d ∧ ¬ Model (B.cap-B.deficit r) := by
  have a : B.left ≠ r := fun e => miss (e ▸ B.left_mem)
  have b := h.1
  unfold left at a b
  have := B.formula r
  have := B.range h
  unfold deficit
  refine ⟨by grind only,by grind only,?_⟩
  rw [show B.cap-(B.cap-B.child r)=B.child r by grind only]
  exact fun m => miss ((B.affine h).mpr m)

theorem Cell.split_sum (B : Cell) (pair : Split Model r u v) :
    u+v = 2*B.base+1+bit B.k-bit B.d-B.deficit r := by
  have := pair.2.2.2.2
  unfold deficit cap child fixed
  grind only

theorem Cell.upper_round (B : Cell) (mt : Model u) (lt : u < B.cap) :
    ∃ q, OnMesh q B.d ∧ q ≤ B.cap ∧ 0 ≤ q-u ∧ q-u < bit B.d ∧
      Model (B.cap-(q-u)) := by
  obtain ⟨_,q,_,mq,_,_,_,_,lo,hi,_⟩ := mesh_rounding mt B.d
  have le : q ≤ B.cap := by
    by_cases h : 0 < q-B.cap
    · have := (mq.sub B.cap_mesh).minimal h
      grind only
    · grind only
  exact ⟨q,mq,le,by grind only,by grind only,
    rounded_transfer B.base_mem B.base_mesh mq le (by grind only) (by grind only)
      (by rw [show q-(q-u)=u by grind only]; exact mt)⟩

theorem one_carry (m : OnMesh c d) (lo : -bit d < c) (hi : c < 2*bit d) :
    c = 0 ∨ c = bit d := by
  have z : OnMesh 0 d := OnMesh.integer 0 d
  by_cases h : c < 0
  · have := (z.sub m).minimal (by grind only); grind only
  by_cases p : 0 < c
  · have := m.minimal p
    by_cases w : bit d < c
    · have := (m.sub (OnMesh.bit_self d)).minimal (by grind only); grind only
    · exact .inr (by grind only)
  · exact .inl (by grind only)

structure Projection (B D : Cell) (r u v Q y c : Rat) : Prop where
  pair : Minimal Model r u v
  outBlock : B.Contains r
  inBlock : D.Contains v
  paths : ∀ n, path A (n+1) u ≤ path A n D.fixed
  mq : OnMesh Q B.d
  my : OnMesh y B.d
  lq : Limit Model Q
  sy : Model y
  yx : y ≤ B.base
  qlo : B.base+bit B.k+bit B.d ≤ Q
  qhi : Q ≤ B.cap
  sep : 0 < Q-y ∧ Q-y ≤ 1
  first : 0 < Q-u ∧ Q-u < bit B.d
  second : 0 < y+1-v ∧ y+1-v < bit B.d
  carry : c = 0 ∨ c = bit B.d
  sum : Q+y = 2*B.base+bit B.k-bit B.d+c
  deficits : Q-u+(y+1-v) = B.deficit r+c
  carried : c = bit B.d → Limit Model y ∧ ∀ i, Q-u ≠ bit i
  isolated : ¬ Limit Model y → y = D.base+bit (D.k+1) ∧
    y ≤ D.fixed ∧ ∀ t, y < t → t ≤ D.fixed → ¬ Limit Model t

theorem projection (H : Minimal Model r u v) (B : Cell) (hr : B.Contains r) :
    ∃ D Q y c, Projection B D r u v Q y c := by
  obtain ⟨cut,one,vc,D,hv,_,paths,omegaLe⟩ := after_cutoff H B hr
  obtain ⟨pf,sf,bad⟩ := B.missing_deficit hr H.missing
  have eq := B.split_sum H.pair
  have ord := H.ordered
  have iu := missing_isolated modelClosed H.missing H.earlier H.pair
  have iv : Isolated Model v := by
    obtain ⟨mu,mv,uv,vu,e⟩ := H.pair
    exact missing_isolated modelClosed H.missing H.earlier
      (show Split Model r v u from ⟨mv,mu,vu,uv,by grind only⟩)
  obtain ⟨Q,mq,qhi,nb,sb,ab⟩ := B.upper_round iu.1 (by grind only)
  obtain ⟨R,mr,rhi,nj,sj,aj⟩ := B.upper_round iv.1 vc
  let y := R-1
  have yr : y+1 = R := by unfold y; grind only
  have my : OnMesh y B.d := mr.sub (OnMesh.one _)
  have yx : y ≤ B.base := by unfold Cell.cap at rhi; grind only
  have kd := B.kd
  have mp := (OnMesh.bit_self B.k).finer (show B.k ≤ B.d by omega)
  have qlo : B.base+bit B.k+bit B.d ≤ Q := by
    have := (mq.sub (B.base_mesh.add mp)).minimal (by grind only)
    grind only
  have sep : 0 < Q-y ∧ Q-y ≤ 1 := by
    have := bit_pos B.k
    have := bit_pos B.d
    by_cases a : R < Q
    · have := (mq.sub mr).minimal (by grind only); grind only
    · grind only
  let c := Q+y-(2*B.base+bit B.k-bit B.d)
  have sum : Q+y = 2*B.base+bit B.k-bit B.d+c := by unfold c; grind only
  have mc : OnMesh c B.d := by
    unfold c
    rw [show 2*B.base = B.base+B.base by grind only]
    exact (mq.add my).sub (((B.base_mesh.add B.base_mesh).add mp).sub (OnMesh.bit_self _))
  have ds : Q-u+(R-v) = B.deficit r+c := by grind only
  have carry := one_carry mc (by grind only) (by grind only)
  have pb : 0 < Q-u := by
    by_cases l : 0 < Q-u
    · exact l
    exact False.elim (bad (by rwa [show B.deficit r = R-v by grind only]))
  have pj : 0 < R-v := by
    by_cases l : 0 < R-v
    · exact l
    exact False.elim (bad (by rwa [show B.deficit r = Q-u by grind only]))
  have lq := round_up_limit iu.1 mq (by grind only) (by grind only)
  have exp := (isolated_mesh iu (by grind only)).2.1
  have fine : B.d < exponent u := by
    by_cases a : exponent u ≤ B.d
    · have := (mq.sub ((exp _).mpr a)).minimal pb; grind only
    · omega
  have half := bit_mono (show B.d+1 ≤ exponent u from fine)
  have := bit_twice B.d
  have interior : D.left < v := by
    have ne : D.left ≠ v := fun e => iv.2 (e ▸ D.left_limit)
    have := hv.1
    grind only
  have top := (D.bounds hv).2
  unfold Cell.left Cell.top at interior
  unfold Cell.top at top
  have sy := round_near D.g.1.1 my (by grind only) (by grind only) (by grind only)
  have before := (D.bounds hv).1
  have le := D.g.1.le sy (by grind only)
  have exactY : ¬ Limit Model y → y = D.base+bit (D.k+1) := by
    intro iso
    by_cases a : D.base+bit (D.k+1) < y
    · exact False.elim (iso (round_up_limit D.g.1.1 my (by grind only) a))
    · grind only
  refine ⟨D,Q,y,c,H,hr,hv,paths,mq,my,lq,sy,yx,qlo,qhi,sep,⟨pb,sb⟩,
    by rw [yr]; exact ⟨pj,sj⟩,carry,sum,by rw [yr]; exact ds,?_,?_⟩
  · intro e
    constructor
    · apply Classical.byContradiction
      intro iso
      have := exactY iso
      have align := (OnMesh.bit_self B.d).finer (show B.d ≤ exponent u by omega)
      have grid := align.sub ((mq.finer (by omega)).sub ((exp _).mpr (Nat.le_refl _)))
      have := grid.minimal (by grind only)
      grind only
    · intro i ei
      have di : B.d ≤ i := by
        by_cases a : i ≤ B.d
        · have := bit_mono a; grind only
        · omega
      have mk := ((OnMesh.bit_self B.d).finer di).sub (OnMesh.bit_self i)
      have aj' : Model (B.cap-(bit B.d-bit i+B.deficit r)) := by
        rwa [show bit B.d-bit i+B.deficit r = R-v by grind only]
      exact bad (trim_prefix B.base_mem B.g.2 mk (by grind only)
        (by grind only : 0 ≤ B.deficit r) (by grind only)
        (by have := bit_mono kd; have := bit_twice B.k; grind only) aj').1
  · intro iso
    have ey := exactY iso
    have := bit_twice D.k
    have := bit_mono D.kd
    refine ⟨ey,by unfold Cell.fixed; grind only,?_⟩
    intro t yt tb lim
    have := D.g.nextLimit.2.2.2 t (by have := bit_pos (D.k+1); grind only) (modelClosed lim) lim
    have := bit_pos D.d
    unfold Cell.fixed at tb
    grind only

end Pilot.Digit
