import Pilot.Transfer

/-! A local version of the descent. Instead of following the base x,
track two forbidden points: the midpoint (no carry), or one half
step below it (carry). Their locations commute with affine doubling. -/
namespace Pilot.Digit
open Pilot.Exchange

variable {q a G r t u v y Q c : Rat} {d : Nat} {B D : Cell}

def Anchor (q a G : Rat) (d : Nat) (t : Rat) : Prop :=
  OnMesh t d ∧ a < t ∧ t < q ∧ Model (t-G)

structure Restrictions (q a G : Rat) (d : Nat) : Prop where
  off : ∀ {t}, Anchor q a G d t → ¬ OnMesh (q-t) (d-1)
  room : ∀ {t}, Anchor q a G d t → OnMesh t (d-1) → 3*bit d ≤ t-a
  spacing : ∀ {t z}, Anchor q a G d t → Anchor q a G d z → z < t → 4*bit d ≤ t-z

def Midpoint (q a G : Rat) (d : Nat) : Prop :=
  ¬ Model ((q+a)/2) ∨
    (Limit Model a ∧ ¬ Limit Model ((q+a)/2) ∧
      ¬ Model ((q+a)/2-bit d/2) ∧ ∀ i, G ≠ bit i)

def PathBound (q a G : Rat) : Prop :=
  ¬ Limit Model a → ∃ b, a ≤ b ∧
    (∀ t, a < t → t ≤ b → ¬ Limit Model t) ∧
    ∀ n, path A (n+1) (q-G) ≤ path A n b

structure Descent (r q a G : Rat) (d : Nat) : Prop where
  early : Earlier Model r
  upper : q < r
  high : Limit Model q
  low : Model a
  mq : OnMesh q d
  ma : OnMesh a d
  sep : 3*bit d ≤ q-a
  dist : q-a ≤ 1
  pos : 0 < G
  small : G < bit d
  supp : Model (q-G)
  mid : Midpoint q a G d
  rules : Restrictions q a G d
  paths : PathBound q a G

theorem Projection.rules (P : Projection B D r u v Q y c) :
    Restrictions Q y (Q-u) B.d := by
  have kd := B.kd
  have db := double_bit (d := B.d) (by omega)
  have ca := P.carry
  have := bit_pos B.d
  constructor
  · rintro t ⟨mt,lo,hi,s⟩
    exact (P.transfer mt lo hi s).off
  · rintro t ⟨mt,lo,hi,s⟩ m
    have R := P.transfer mt lo hi s
    have h := (m.sub R.align).minimal (by grind)
    grind
  · rintro t z ⟨mt,lt,ht,st⟩ ⟨mz,lz,hz,sz⟩ zt
    have T := P.transfer mt lt ht st
    have Z := P.transfer mz lz hz sz
    have h := (T.align.sub Z.align).minimal (by grind)
    grind

theorem Projection.midpoint (P : Projection B D r u v Q y c) :
    Midpoint Q y (Q-u) B.d := by
  have eq := P.sum
  have := bit_twice B.k
  have := bit_mono B.kd
  have := bit_pos B.d
  have gap : ¬ Model (B.base+bit (B.k+1)-bit B.d/2) := by
    intro m
    have := B.g.1.le m (by grind)
    grind
  rcases P.carry with z|w
  · left
    rwa [show (Q+y)/2 = B.base+bit (B.k+1)-bit B.d/2 by grind]
  · right
    rw [show (Q+y)/2 = B.base+bit (B.k+1) by grind]
    exact ⟨(P.carried w).1,pred_not_limit B.g.1.2,gap,(P.carried w).2⟩

theorem Projection.start (P : Projection B D r u v Q y c) :
    Descent r Q y (Q-u) B.d := by
  have lo := P.qlo
  have hi := P.qhi
  have := P.yx
  have := bit_twice B.k
  have := bit_mono B.kd
  have qr : Q < r := by
    have ne : B.left ≠ r := fun e => P.pair.missing (e ▸ B.left_mem)
    have h := P.outBlock.1
    unfold Cell.left Cell.top at ne h
    unfold Cell.cap at hi
    grind only
  refine ⟨P.pair.earlier,qr,P.lq,P.sy,P.mq,P.my,by grind only,P.sep.2,
    P.first.1,P.first.2,?_,P.midpoint,P.rules,?_⟩
  · rw [show Q-(Q-u)=u by grind only]; exact P.pair.pair.1
  · intro iso
    rw [show Q-(Q-u)=u by grind only]
    exact ⟨D.fixed,(P.isolated iso).2.1,(P.isolated iso).2.2,P.paths⟩

/-- At a wall the midpoint is an earlier fusion. If the lower point
is a limit, approximate it strictly from below, preserving legality. -/
theorem midpoint_no_wall (early : Earlier Model r) (qr : q < r)
    (ma : Model a) (aq : a < q) (dist : q-a ≤ 1) (mid : Midpoint q a G d) :
    ¬ Wall q := by
  intro wall
  have mw : Model (q-1) := wall
  rcases mid with miss|⟨la,nl,_⟩
  · exact miss (early mw ma (by grind only) (by grind only) (by grind) (by grind))
  apply nl
  intro z lt
  obtain ⟨b,mb,lb,ba⟩ := la (max (q-2) (2*z-q)) (by grind)
  exact ⟨(q+b)/2,early mw mb (by grind) (by grind) (by grind) (by grind),
    by grind,by grind⟩

theorem Descent.nonwall (S : Descent r q a G d) : ¬ Wall q :=
  midpoint_no_wall S.early S.upper S.low
    (by have := S.sep; have := bit_pos d; grind only) S.dist S.mid

end Pilot.Digit
