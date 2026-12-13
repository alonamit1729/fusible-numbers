import Pilot.Propagation

/-! The first block that omits the lower endpoint. Spacing excludes
both an interior upper point and a preceding block at the same base. -/
namespace Pilot.Digit
open Pilot.Exchange
variable {r q a G : Rat} {d : Nat} {B : Cell}

theorem Descent.terminal_shape (S : Descent r q a G d) (h : B.EndsAt q)
    (lo : a < B.left) :
    B.d+1=d ∧ B.d=B.k+1 ∧ q=B.edge ∧ 3*bit d ≤ B.left-a := by
  have L := B.support h S.mq S.pos S.small S.supp
  have := S.pos
  have := S.small
  have := bit_pos d
  have wd := L.width
  have bw := bit_mono (show B.d ≤ d by omega)
  have an : Anchor q a G d B.left :=
    ⟨L.left.finer (by omega),lo,h.1,B.edge_support (H := G) (by grind only) (by grind only) L.base⟩
  have room := S.rules.room an L.left
  have lt := h.1
  have e : q=B.edge := by
    by_cases eq : q=B.edge
    · exact eq
    have hi := h.2
    have extra := (L.extra (by grind only)).2
    have := bit_mono wd
    have := bit_twice B.d
    have m := B.edge_support (H := bit d+G) (by grind only) (by grind only)
      (by rwa [show 2*(bit d+G)=2*bit d+2*G by grind only])
    have az : Anchor q a G d (B.left-bit d) :=
      ⟨an.1.sub (OnMesh.bit_self d),by grind only,by grind only,
       by rwa [show B.left-bit d-G=B.left-(bit d+G) by grind only]⟩
    have := S.rules.spacing an az (by grind only)
    grind only
  have idx : B.d+1=d := by
    by_cases eq : B.d+1=d
    · exact eq
    apply False.elim
    apply S.rules.off an
    rw [e,B.length_eq]
    exact (OnMesh.bit_self _).finer (by omega)
  refine ⟨idx,?_,e,room⟩
  have kd := B.kd
  by_cases first : B.d=B.k+1
  · exact first
  let C : Cell := ⟨B.base,B.k,B.d-1,B.g,by omega⟩
  have dbl := double_bit (d := B.d) (by omega)
  have w := bit_twice B.d
  rw [idx] at w
  have eq : C.left = B.left-bit B.d := by
    change B.top-bit (B.d-1) = B.top-bit B.d-bit B.d
    grind only
  have mc := C.edge_support (H := G) (by grind only)
    (by change G ≤ bit (B.d-1); grind only) L.base
  have az : Anchor q a G d C.left :=
    ⟨C.left_mesh.finer (by change B.d-1 ≤ d; omega),by grind only,by grind only,mc⟩
  have := S.rules.spacing an az (by grind only)
  grind only

/-- At the initial base the forced interval for a contains only
one quarter, which does not occur in the first unit. -/
theorem terminal_positive (B : Cell) (idx : B.d+1=d) (first : B.d=B.k+1)
    (ma : Model a) (lo : B.base+bit d ≤ a) (hi : a ≤ B.cap-3*bit d) :
    0 < B.base := by
  have nn := nonneg B.base_mem
  by_cases z : B.base = 0
  · have ek := B.g.unique (show Gap B.base 0 by
      rw [z]
      have g := gap_exp zero_model
      rwa [exponent_zero] at g)
    have ed : d = 2 := by omega
    have cap : B.cap = B.base+1 := rfl
    have two := bit_twice 1
    have one := bit_twice 0
    rw [show bit 0=1 by rfl] at one
    rw [ed] at lo hi
    obtain ⟨j,ej⟩ := (first_unit (show a<1 by grind only)).mp ma
    cases j with
    | zero => rw [bit] at ej; grind only
    | succ j =>
      have := bit_mono (show 1≤j+1 by omega)
      grind only
  · grind only

theorem Descent.terminal (S : Descent r q a G d) (h : B.EndsAt q)
    (lo : a < B.left) : False := by
  obtain ⟨idx,first,e,room⟩ := S.terminal_shape h lo
  have w : bit B.d=2*bit d := by
    have dbl := bit_twice B.d
    rw [idx] at dbl
    grind only
  have left : B.left=B.cap := by
    unfold Cell.left Cell.top Cell.cap
    rw [first]
    grind only
  have len := B.length_eq
  rw [idx] at len
  have cap : B.cap=B.base+1 := rfl
  have := bit_pos d
  have := S.dist
  have := S.upper
  have pos := terminal_positive B idx first S.low (by grind only) (by grind only)
  have iso : ¬ Limit Model a := by
    intro lim
    rcases S.mid with miss|⟨_,_,hole,_⟩
    · have m : bit (B.k+1) = 2*bit d := by rwa [← first]
      apply miss
      exact S.early B.g.1.1 (limit_sub_bit lim S.ma)
        (by grind only) (by grind only) (by grind) (by grind)
    · apply hole
      exact S.early B.base_mem S.low (by grind only) (by grind only) (by grind) (by grind)
  obtain ⟨b,ab,free,p⟩ := S.paths iso
  have cmp : A (q-G) ≤ b := p 0
  have below : b < B.cap-bit B.d := by
    by_cases h' : B.cap-bit B.d ≤ b
    · exact False.elim (free _ (by grind only) h' (B.cap_sub_limit pos))
    · grind only
  have := S.pos
  have := S.small
  have inside : B.Contains (q-G) := ⟨by grind only,by grind only⟩
  rw [A_on B inside] at cmp
  have := B.slope (q-G) B.left
  have := B.at_left
  grind only

/-- Each nonterminal step lowers the exponent of the grid by one. -/
theorem Descent.impossible (S : Descent r q a G d) : False := by
  induction d generalizing q a G with
  | zero =>
    obtain ⟨B,h⟩ := Cell.end_exists S.high S.nonwall
    have := B.end_index h S.mq
    omega
  | succ d ih =>
    obtain ⟨B,h⟩ := Cell.end_exists S.high S.nonwall
    by_cases lo : B.left ≤ a
    · exact ih (S.step h lo)
    · exact S.terminal h (by grind only)

end Pilot.Digit
