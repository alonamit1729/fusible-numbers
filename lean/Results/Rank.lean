import Results.States
import Results.Hardy
namespace ENX.Rank
open Pilot.Digit
open ENX.Ord

structure Profile (n : Nat) (R : Rat → ENX.Ord) : Prop where
  sound : ∀ a, Model a → a ≤ n → OK (R a) ∧ z < R a
  mono : ∀ a b, Model a → Model b → a < b → b ≤ n → R a < R b
  mesh : ∀ a k, Model a → a ≤ n → OnMesh a k → norm (R a) ≤ k+1
  ints : ∀ i : Nat, i ≤ n → R i = tower i

variable {n i k p d e : Nat} {R : Rat → ENX.Ord} {a b : Rat} {w v : List Nat}

open Classical in
noncomputable def dest (a : Rat) (p d : Nat) :=
  if Limit Model a then a - bit (d-p) else a - bit (exponent a)
open Classical in
noncomputable def shift (a : Rat) (p : Nat) :=
  if Limit Model a then p else p+1

structure State (n : Nat) (a : Rat) (i p : Nat) : Prop where
  mem : Model a
  le : a ≤ n
  pi : p ≤ i
  align : OnMesh a (i-p)

theorem State.advance (h : State n a i p) (pos : 0 < a) (id : i < d) :
    State n (dest a p d) d (shift a p) ∧ dest a p d < a ∧
    ∀ w, Run Model a p (d::w) ↔ Run Model (dest a p d) (shift a p) w := by
  obtain ⟨b,q,mb,lt,qd,al,how,t⟩ := safeStep h.mem pos h.pi id h.align
  have eq : dest a p d = b ∧ shift a p = q := by
    unfold dest shift
    rcases how with ⟨lim,rfl,rfl⟩ | ⟨pr,rfl⟩
    · simp [lim]
    · have ne := pred_not_limit pr
      simp only [ite_eq_right ne]
      exact ⟨pred_unique (isolated_mesh ⟨h.mem,ne⟩ pos).2.2.1 pr,True.intro⟩
  rw [eq.1,eq.2]
  exact ⟨⟨mb,Rat.le_trans (Rat.le_of_lt lt) h.le,qd,al⟩,lt,t⟩

def attach (a : ENX.Ord) (j : Nat) (w : List Nat) (u : ENX.Ord) :=
  match w with
  | [] => node a j z
  | _::_ => node a (j-1) u

/-- The bottom-state singleton uses j+1 throughout, including the
first unit. This harmless uniform choice keeps the same norm bound. -/
noncomputable def B (R : Rat → ENX.Ord) (a : Rat) (p : Nat) : List Nat → ENX.Ord
  | [] => pow (R a)
  | d::ds =>
    if a = 0 then node z (d-p) z else
    attach (R (dest a p d)) (d-p) ds (B R (dest a p d) (shift a p) ds)

theorem shape (pr : Profile n R) (s : State n a i p)
    (hw : Valid (i+1) (d::w)) :
    z < B R a p (d::w) ∧ Below (R a) (B R a p (d::w)) := by
  rw [B]
  split
  · exact ⟨zero_lt,(pr.sound _ s.mem s.le).2⟩
  next ne =>
    have pos : 0 < a := by have := nonneg s.mem; grind only
    obtain ⟨sb,l,_⟩ := s.advance pos hw.1
    have e := pr.mono _ _ sb.mem s.mem l s.le
    cases w <;> exact ⟨zero_lt,e⟩

theorem sound (pr : Profile n R) (s : State n a i p) (hw : Valid (i+1) w)
    (h : Run Model a p w) (ik : i ≤ k) (bd : ∀ j ∈ w, j ≤ k) :
    OK (B R a p w) ∧ norm (B R a p w) ≤ k+1 := by
  induction w generalizing a i p with
  | nil =>
    have m := pr.mesh _ k s.mem s.le (s.align.finer (by omega))
    exact ⟨pow_ok (pr.sound _ s.mem s.le).1,by simp [B,pow,norm]; omega⟩
  | cons d w ih =>
    have dk := bd d (by simp)
    rw [B]
    split
    · exact ⟨⟨True.intro,True.intro,True.intro⟩,by rw [norm,norm]; omega⟩
    next ne =>
      have pos : 0 < a := by have := nonneg s.mem; grind only
      obtain ⟨sb,_,t⟩ := s.advance pos hw.1
      obtain ⟨ok,m⟩ := ih sb hw.2 ((t _).mp h) dk (fun j jh => bd j (by simp [jh]))
      have ob := (pr.sound _ sb.mem sb.le).1
      have mb := pr.mesh _ k sb.mem sb.le (sb.align.finer (by omega))
      cases w with
      | nil => exact ⟨⟨ob,True.intro,True.intro⟩,by rw [attach,norm,norm]; omega⟩
      | cons e v => exact ⟨⟨ob,ok,(shape pr sb hw.2).2⟩,by rw [attach,norm]; omega⟩

theorem head_index (vw : Valid (i+1) (d::w)) (vv : Valid (i+1) (e::v))
    (lt : Pilot.Digit.value (e::v) < Pilot.Digit.value (d::w)) : d ≤ e := by
  by_cases h : d ≤ e
  · exact h
  have := bit_mono (show e+1 ≤ d by omega)
  have := bit_twice e
  have := (first_interval vw.2).2
  have := (first_interval vv.2).1
  grind only

theorem attach_lt {u y x b : ENX.Ord} (l : x < b ∨ x = b ∧ i < k)
    (ii : 0 < i) (pos : z < y) : attach x i w u < attach b k v y := by
  cases w <;> cases v <;> simp only [attach,lex] <;> grind


theorem B_pos (pr : Profile n R) (s : State n a i p) (v : Valid (i+1) w) :
    z < B R a p w := by
  cases w with
  | nil => exact zero_lt
  | cons => exact (shape pr s v).1

theorem decreasing (pr : Profile n R) (s : State n a i p)
    (hw : Valid (i+1) w) (hv : Valid (i+1) v)
    (rw : Run Model a p w) (rv : Run Model a p v)
    (lt : Pilot.Digit.value v < Pilot.Digit.value w) : B R a p w < B R a p v := by
  induction w generalizing a i p v with
  | nil => rw [Pilot.Digit.value] at lt; have := value_nonneg v; grind only
  | cons d w ih =>
    cases v with
    | nil => exact (shape pr s hw).2.lt
    | cons e v =>
      have de := head_index hw hv lt
      have ip := s.pi
      have id : i < d := hw.1
      by_cases az : a = 0
      · subst a
        have empty {j : Nat} {u : List Nat} (h : Run Model 0 p (j::u)) : u = [] := by
          rw [Run] at h
          exact h.resolve_right (fun q => Rat.lt_irrefl q.1)
        have ne : d ≠ e := by intro eq; rw [empty rw,empty rv,eq] at lt; exact Rat.lt_irrefl lt
        rw [B,B,ite_eq_left rfl,ite_eq_left rfl]
        exact lex.mpr (.inr ⟨rfl,.inl (by omega)⟩)
      have pos : 0 < a := by have := nonneg s.mem; grind only
      obtain ⟨sb,_,t⟩ := s.advance pos id
      rw [B,B,ite_eq_right az,ite_eq_right az]
      by_cases eq : d = e
      · subst e
        rw [Pilot.Digit.value,Pilot.Digit.value] at lt
        have l : Pilot.Digit.value v < Pilot.Digit.value w := by grind only
        have h := ih sb hw.2 hv.2 ((t w).mp rw) ((t v).mp rv) l
        cases w with
        | nil => rw [Pilot.Digit.value] at l; have := value_nonneg v; grind only
        | cons =>
          cases v with
          | nil => exact lex.mpr (.inr ⟨rfl,.inl (by omega)⟩)
          | cons => exact lex.mpr (.inr ⟨rfl,.inr ⟨rfl,h⟩⟩)
      obtain ⟨sc,_,_⟩ := s.advance pos (show i < e by omega)
      refine attach_lt ?_ (by omega) (B_pos pr sc hv.2)
      by_cases lim : Limit Model a
      · have q := bit_lt (show d-p < e-p by omega)
        exact .inl (pr.mono _ _ sb.mem sc.mem (by simp only [dest,ite_eq_left lim]; grind only) sc.le)
      · exact .inr ⟨by simp [dest,lim],by omega⟩

theorem bound_word (h : Valid 1 w) (m : OnMesh ((n:Rat)+1-Pilot.Digit.value w) k) :
    ∀ j ∈ w, j ≤ k := by
  rcases last_cases w with rfl|⟨u,d,rfl⟩
  · simp
  have le := last_index h m
  suffices ∀ i u, Valid i (u++[d]) → ∀ j ∈ u++[d], j ≤ d from
    fun j jh => Nat.le_trans (this 1 u h j jh) le
  intro i u
  induction u generalizing i with
  | nil => simp
  | cons e u ih =>
    intro v j hj
    rw [List.cons_append,List.mem_cons] at hj
    rcases hj with rfl|hj
    · have := (valid_last v.2).1; omega
    · exact ih _ v.2 _ hj

theorem initial (n : Nat) : State n n 0 0 :=
  ⟨integer_model _,Rat.le_refl,Nat.le_refl _,nat_mesh _ _⟩

theorem tower_lt (n : Nat) : tower n < tower (n+1) := by
  induction n with
  | zero => exact lex.mpr (.inl zero_lt)
  | succ n ih => exact lex.mpr (.inl ih)

theorem initial_lower (pr : Profile n R) (hw : Valid 1 w) :
    tower n < B R n 0 w := by
  cases w with
  | nil => rw [B,pr.ints n (Nat.le_refl _)]; exact tower_lt n
  | cons d w =>
    have dd : 0 < d := hw.1
    cases n with
    | zero =>
      rw [B,ite_eq_left (show ((0:Nat):Rat)=0 from rfl)]
      exact lex.mpr (.inr ⟨rfl,.inl (by omega)⟩)
    | succ n =>
      have lim : Limit Model ((n+1:Nat):Rat) := by simpa using integer_limit n
      have pos : 0 < ((n+1:Nat):Rat) := by simp; have := nonneg (integer_model n); grind only
      obtain ⟨b,_,_⟩ := (initial (n+1)).advance pos dd
      have l : (n:Rat) < dest ((n+1:Nat):Rat) 0 d := by
        have q := bit_lt dd
        rw [bit] at q
        rw [dest,ite_eq_left lim,Nat.sub_zero]; simp; grind only
      have c := pr.mono _ _ (integer_model n) b.mem l b.le
      rw [pr.ints n (by omega)] at c
      rw [B,ite_eq_right (show ((n+1:Nat):Rat) ≠ 0 by grind only)]
      cases w <;> exact lex.mpr (.inl c)


noncomputable def word (n : Nat) (x : Rat) : List Nat :=
  Classical.epsilon (fun w => Valid 1 w ∧ x = (n:Rat)+1-Pilot.Digit.value w)

noncomputable def extend (n : Nat) (R : Rat → ENX.Ord) (x : Rat) :=
  if (n:Rat) < x then B R n 0 (word n x) else R x

theorem on_word (R : Rat → ENX.Ord) (n : Nat) (hv : Valid 1 w) :
    extend n R ((n:Rat)+1-Pilot.Digit.value w) = B R n 0 w := by
  have l := value_lt (k:=0) hv
  rw [bit] at l
  rw [extend,ite_eq_left (by grind only : (n:Rat) < (n:Rat)+1-Pilot.Digit.value w)]
  have q : Valid 1 (word n ((n:Rat)+1-Pilot.Digit.value w)) ∧
      (n:Rat)+1-Pilot.Digit.value w =
        (n:Rat)+1-Pilot.Digit.value (word n ((n:Rat)+1-Pilot.Digit.value w)) :=
    Classical.epsilon_spec (p:=fun v => Valid 1 v ∧ (n:Rat)+1-Pilot.Digit.value w =
      (n:Rat)+1-Pilot.Digit.value v) ⟨w,hv,rfl⟩
  rw [unique_word q.1 hv (by have := q.2; grind only)]

theorem on_unit (ma : Model a) (lo : (n:Rat) < a) (hi : a ≤ ((n+1:Nat):Rat)) :
    ∃ v, Valid 1 v ∧ Accept Model n v ∧ a = (n:Rat)+1-Pilot.Digit.value v :=
  (unit_iff (n:=n)).mpr ⟨ma,lo,by simpa using hi⟩

theorem extend_ok (pr : Profile n R) : Profile (n+1) (extend n R) := by
  have old (x : Rat) (h : ¬ (n:Rat) < x) : extend n R x = R x := by
    rw [extend,ite_eq_right h]
  constructor
  · intro x m h
    by_cases l : (n:Rat) < x
    · obtain ⟨w,hv,ha,rfl⟩ := on_unit m l h
      rw [on_word R n hv]
      obtain ⟨k,mk⟩ := model_dyadic m
      exact ⟨(sound pr (initial n) hv ha (Nat.zero_le k) (bound_word hv mk)).1,
        B_pos pr (initial n) hv⟩
    · rw [old x l]; exact pr.sound x m (Rat.not_lt.mp l)
  · intro x y mx my l h
    by_cases u : (n:Rat) < y
    · obtain ⟨v,hv,av,rfl⟩ := on_unit my u h
      rw [on_word R n hv]
      by_cases z : (n:Rat) < x
      · obtain ⟨w,hw,aw,rfl⟩ := on_unit mx z (Rat.le_trans (Rat.le_of_lt l) h)
        rw [on_word R n hw]
        exact decreasing pr (initial n) hw hv aw av (by grind only)
      · rw [old x z]
        have q := initial_lower pr hv
        by_cases e : x = n
        · rwa [e,pr.ints n (Nat.le_refl _)]
        · have lt : x < (n:Rat) := by grind only
          have z' := pr.mono _ _ mx (integer_model n) lt Rat.le_refl
          rw [pr.ints n (Nat.le_refl _)] at z'
          exact trans z' q
    · rw [old _ u,old _ (by grind only)]
      exact pr.mono x y mx my l (Rat.not_lt.mp u)
  · intro x k m h mesh
    by_cases l : (n:Rat) < x
    · obtain ⟨w,hv,ha,rfl⟩ := on_unit m l h
      rw [on_word R n hv]
      exact (sound pr (initial n) hv ha (Nat.zero_le k) (bound_word hv mesh)).2
    · rw [old _ l]; exact pr.mesh _ _ m (Rat.not_lt.mp l) mesh
  · intro j le
    by_cases e : j = n+1
    · subst j
      have h := on_word R n (w:=[]) True.intro
      rw [Pilot.Digit.value,show (n:Rat)+1-0 = (n:Rat)+1 by grind,B,pr.ints n (Nat.le_refl _)] at h
      simpa [tower] using h
    · have h := Rat.natCast_le_natCast.mpr (show j ≤ n by omega)
      rw [old _ (Rat.not_lt.mpr h),pr.ints _ (by omega)]

noncomputable def rank : Nat → Rat → ENX.Ord
  | 0 => fun _ => tower 0
  | n+1 => extend n (rank n)

theorem profile (n : Nat) : Profile n (rank n) := by
  induction n with
  | zero =>
    constructor
    · exact fun _ _ _ => ⟨tower_ok _,zero_lt⟩
    · intro x y m _ l h
      have := nonneg m
      simp at h
      grind only
    · intro x k _ _ _
      rw [rank,tower_norm]; omega
    · intro i le
      rw [show i=0 by omega]; rfl
  | succ n ih => exact extend_ok ih

theorem half (n : Nat) (hn : 0 < n) :
    rank (n+1) ((n:Rat)+1-1/2) = node (rank n ((n:Rat)-1/2)) 1 z := by
  have pos : 0 < (n:Rat) := by simpa using Rat.natCast_lt_natCast.mpr hn
  have lim : Limit Model (n:Rat) := by
    cases n with
    | zero => omega
    | succ n => simpa using integer_limit n
  have h := on_word (rank n) n (w:=[1]) ⟨Nat.le_refl _,True.intro⟩
  rw [Pilot.Digit.value,Pilot.Digit.value,Rat.add_zero,B,ite_eq_right
    (show (n:Rat) ≠ 0 by grind only),attach,dest,ite_eq_left lim] at h
  exact h

end ENX.Rank

