import Results.SinglePass
open ENX.Scan.Flat

def main : IO Unit := do
  for (x,y) in ([(-2,6),(0,1),(1,2),(17,16),(99,96),(2,3),(7,8),(9,8),(3,2)] : List (Int × Nat)) do
    if h : 0 < y then
      for (m,label) in [(Mode.membership,"membership"),(.weak,"weak"),(.strict,"strict")] do
        let r := Counted.execute m x y h
        let value := match m with
          | .membership => toString r.accepted
          | _ => s!"{r.ticket.top}/{r.ticket.bottom}"
        IO.println s!"{x}/{y} {label} {value} digits={places r.ticket.path} cells={r.ticket.cells} events={r.events} price={r.price}"
