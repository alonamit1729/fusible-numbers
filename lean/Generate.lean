import Results.Trim
open ENX.Sharing ENX.Sharing.Emit

/-- One signed numerator and positive denominator per line. Print the
output address followed by instructions in execution order. -/
def main (args : List String) : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    let [a,b] := line.trimAscii.toString.splitOn " " | throw (IO.userError "need p q")
    let q := b.toNat!
    if q == 0 then throw (IO.userError "positive denominator required")
    let t := mkRat a.toInt! q
    let out := if args == ["raw"] then generate t else (code t).map fun P => (P,0)
    match out with
    | none => IO.println "none"
    | some p =>
      unless evaluate p == some t do throw (IO.userError "bad result")
      let pairs := p.1.reverse.map fun (i,j) => s!"{i},{j}"
      IO.println (String.intercalate " " (toString p.2 :: pairs))
