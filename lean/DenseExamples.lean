import Results.Dense
/-! Small executable checks on the lower-bound family. -/
open ENX.Scan ENX.Scan.Flat
def denseExample (n : Nat) : Nat × Nat × Nat × Nat × Nat × Bool :=
  let x := highNum n
  let k := n+1
  let y := 2^k
  let t := mkRat x y
  let m := Counted.execute .membership x y (Nat.two_pow_pos _)
  let w := Counted.execute .weak x y (Nat.two_pow_pos _)
  let r := run false y n (seed t n) k
  let c := cost false y n (seed t n) k
  let b := lengthIn x y
  (k,b,r.rows.length,c,m.price,
    m.accepted && w.ticket.matches t && w.price == m.price &&
    2*r.rows.length >= k*k+3*k && r.rows.length <= c && c <= square k &&
    k^5 <= m.price && m.price <= quintic b)
#eval (List.range 12).map denseExample
#guard (List.range 12).all (fun n => (denseExample n).2.2.2.2.2)
