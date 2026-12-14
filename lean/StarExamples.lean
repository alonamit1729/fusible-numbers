import Results.ReductionCost
import Results.Star
import Results.Packed

open ENX.Scan.Flat
def compareScan (m : Mode) (x : Int) (y : Nat) (p : 0 < y) : Bool :=
  let a := Counted.execute m x y p
  let b := Star.cached m x y p
  let c := Packed.runPacked m x y p
  let n := size m (mkRat x y) (lengthIn x y)
  [b,c].all (fun z => z.accepted == a.accepted &&
    z.ticket.top == a.ticket.top && z.ticket.bottom == a.ticket.bottom) &&
    b.price <= Star.bound n && c.price <= Packed.bound n

def compareAll : Bool :=
  [Mode.membership,.weak,.strict].all (fun m =>
    (List.range 16).all (fun y =>
      (List.range (2*y+4)).all (fun x =>
        compareScan m ((x:Int)-2) (y+1) (Nat.succ_pos _))))
#eval compareAll
#guard compareAll

-- At 256 places the two guards have different thresholds, 8 and 6.
def pretest (n : Nat) :=
  let y := 2^256
  let x := n*y+1
  let p : 0 < y := Nat.two_pow_pos _
  let a := Jump.cached .membership x y p
  let b := Star.cached .membership x y p
  (n,a.ticket.path.isNone,b.ticket.path.isNone,a.accepted == b.accepted)

#eval ([5,6,7,8].map pretest)
#guard ([5,6,7,8].map pretest) ==
  [(5,false,false,true),(6,false,true,true),(7,false,true,true),(8,true,true,true)]
#guard [0,1,2,3,4,15,16,65535,65536].map ENX.Mesh.depth == [0,0,1,1,2,2,3,3,4]

def fibCases (n : Nat) :=
  let x := Packed.fib (2*n+2)
  let y := Packed.fib (2*n+3)
  let hy := (Packed.fib_bounds (2*n+3)).1
  [Mode.membership,.weak,.strict].all fun m =>
    let a := Packed.runPacked m x y hy
    x.gcd y == 1 && Packed.budget m x y ≤ 4*n+12 &&
      32*n^3 ≤ a.price && a.price ≤ Packed.bound (Packed.budget m x y) &&
      (match m with
       | .membership => !a.accepted
       | _ => a.ticket.top == 3 && a.ticket.bottom == 4)
#guard (List.range 10).all fibCases
