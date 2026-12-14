import Results.Receipt
import Results.LogFloor
open ENX.Scan.Flat ENX.Binary

def sample (j : Nat) (mode : Mode) :=
  let d := 2*j+3
  let y := 2^d
  let x : Nat := 2*y-2^(j+3)+1
  let hy : 0 < y := Nat.two_pow_pos _
  let w := lengthIn x y
  let t := mkRat x y
  let z := Quick.run mode x y hy
  let s := match mode with | .strict => true | _ => false
  let k := if s then d+1 else d
  let f := Jump.walk s w x y k
  let count := Stein.rounds w (2*w) y x+Quick.scanRounds t w z.ticket.path
  let ok := (z.ticket.path == some (s,k)) &&
    (z.ticket.top == if s then 2*x+1 else x) &&
    (z.ticket.bottom == if s then 2*y else y) &&
    (z.accepted == !s) && (j+2 ≤ f.db.rows.length) &&
    (24*count+Star.extra w+16*(k+1) ≤ Quick.wide w k) &&
    (32*(idxWidth d*(8*(j+2)^2)) ≤ z.price)
  (j,k,f.db.rows.length,f.ticks,z.price,ok)

def suite := (List.range 12).flatMap fun i =>
  [Mode.membership,.weak,.strict].map fun m => sample (i+1) m

#eval suite
#guard suite.all fun r => r.2.2.2.2.2
