import Results.SinglePass
import Results.Cursor
import Results.Division
import Results.Flat
import Results.BitCost
open ENX.Scan

def main : IO Unit := do
  for d in [1, 2, 3, 5, 7, 16, 31, 63, 127, 1024] do
    for i in [:2*d+2] do
      let t := mkRat ((i:Int)-1) d
      let w := weak t
      let z := strict t
      unless binaryMember t == member t && binaryWeak t == w && binaryStrict t == z do
        throw (IO.userError s!"binary mismatch on {t}")
      unless Flat.test t == member t && Flat.ceiling t == w && Flat.next t == z do
        throw (IO.userError s!"flat mismatch on {t}")
      if h : 0 < d then
        let x := (i:Int)-1
        let u := Flat.query .weak x d h
        let v := Flat.query .strict x d h
        unless Flat.accepts x d h == member t && u.matches w && v.matches z do
          throw (IO.userError s!"binary register mismatch on {x}/{d}")
        for mode in [Flat.Mode.weak,.strict,.membership] do
          let j := Flat.lengthIn x d
          let b := Flat.bitCost t j (Flat.query mode x d h)
          let recpt := Flat.Counted.execute mode x d h
          let ref := Flat.query mode x d h
          unless recpt.price == b && recpt.events == Flat.passes t ref.path &&
            recpt.ticket.top == ref.top && recpt.ticket.bottom == ref.bottom &&
            recpt.ticket.cells == ref.cells && recpt.ticket.path == ref.path &&
            recpt.accepted == ref.matches t do
            throw (IO.userError s!"single pass mismatch on {x}/{d}")
          unless b ≤ Flat.polynomial (Flat.size mode t j) do
            throw (IO.userError s!"bit accounting mismatch on {x}/{d}")
      else throw (IO.userError "bad denominator")
      IO.println s!"{t.num} {t.den} {member t} {w.num} {w.den} {z.num} {z.den}"
