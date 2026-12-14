import Results.JumpAudit
import Results.Dense
open ENX.Scan.Flat

def jumpCheck (m : Mode) (x : Int) (y : Nat) (p : 0 < y) : Bool :=
  let a := Counted.execute m x y p
  let b := Fast.runFast m x y p
  let c := Jump.cached m x y p
  let n := size m (mkRat x y) (lengthIn x y)
  [b,c].all (fun z => z.accepted == a.accepted &&
    z.ticket.top == a.ticket.top && z.ticket.bottom == a.ticket.bottom) &&
    b.price <= Fast.bound n && c.price <= Jump.bound n

-- Tests include unreduced inputs, both signs, strict equality at binary
-- midpoints, and nondyadic weak queries. Keep strict outputs small.
def jumpSuite : Bool :=
  [Mode.membership,.weak,.strict].all (fun m =>
    (List.range 12).all (fun y =>
      (List.range (2*y+4)).all (fun x =>
        jumpCheck m ((x:Int)-2) (y+1) (Nat.succ_pos _))))

#eval jumpSuite
#guard jumpSuite
def jumpDense (n : Nat) :=
  let y := 2^(n+1)
  let x := highNum n
  let p : 0 < y := Nat.two_pow_pos _
  let a := Counted.execute .membership x y p
  let b := Jump.cached .membership x y p
  (n+1,a.price,b.price,b.ticket.path.isNone && b.accepted)
#eval (List.range 12).map jumpDense
#guard (List.range 12).all fun n => (jumpDense n).2.2.2
#guard (List.range 12).all fun n =>
  jumpCheck .membership (highNum n) (2^(n+1)) (Nat.two_pow_pos _) &&
  jumpCheck .weak (highNum n) (2^(n+1)) (Nat.two_pow_pos _)
