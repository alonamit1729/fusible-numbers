import Results.Separation
open ENX.Scan.Flat ENX.Binary

def checkOne (m : Mode) (x : Int) (y : Nat) (p : 0 < y) : Bool :=
  let a := Star.cached m x y p
  let b := Quick.run m x y p
  let w := lengthIn x y
  let k := places b.ticket.path
  let n := size m (mkRat x y) w
  b.accepted == a.accepted && b.ticket.top == a.ticket.top &&
    b.ticket.bottom == a.ticket.bottom && b.ticket.path == a.ticket.path &&
    b.price <= Quick.bound n && b.price <= 12288*(w+k+2)^2 + Quick.lists k &&
    128*(w+1)^2 <= b.price

def checkQueries : Bool :=
  [Mode.membership,.weak,.strict].all (fun m =>
    (List.range 16).all (fun y =>
      (List.range (2*y+4)).all (fun x =>
        checkOne m ((x:Int)-2) (y+1) (Nat.succ_pos _))))
#eval checkQueries
#guard checkQueries

def checkGCD : Bool := (List.range 32).all fun x =>
  (List.range 32).all fun y =>
    let z := Stein.loop 5 10 x y
    z.1 == x.gcd y && z.2 ≤ 100
#eval checkGCD
#guard checkGCD

def pair (j : Nat) : Nat × Nat :=
  (List.range (6*j+2)).foldl (fun (a,b) _ => (b,a+b)) (1,2)
def comparePairs (j : Nat) :=
  let (x,d) := pair j
  let y := d-1+1
  let p := Nat.succ_pos (d-1)
  let r := Quick.run .strict x y p
  (j,lengthIn x y,r.ticket.top,r.ticket.bottom,r.price,(Packed.runPacked .strict x y p).price)
#eval [0,1,3,6,9].map comparePairs
#guard [0,1,3,6,9].all fun j =>
  let (x,d) := pair j
  let y := d-1+1
  let p := Nat.succ_pos (d-1)
  [Mode.membership,.weak,.strict].all fun m =>
    let z := Quick.run m x y p
    z.ticket.path == Quick.shortPath m && checkOne m x y p
