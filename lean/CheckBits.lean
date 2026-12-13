import Results.GridBudget

open ENX.Sharing.Grid

/-- Driver for external witnesses. A dash represents an empty list. -/
def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    let [num,den,budget,payload] := line.trimAscii.toString.splitOn " " |
      throw (IO.userError "need numerator denominator budget bits")
    let a := num.toInt!
    let q := den.toNat!
    let b := budget.toNat!
    unless payload == "-" || payload.toList.all (fun c => c == '0' || c == '1') do
      throw (IO.userError "expected a 0/1 string or dash")
    let L := if payload == "-" then [] else payload.toList.map (· == '1')
    let t := meter a q b L
    let n := inputSize a q b
    unless charge a q b t ≤ polynomial n do throw (IO.userError "cost")
    unless t.reads ≤ readCap a q b && t.probes ≤ maxProbes n do throw (IO.userError "visits")
    if t.answer && L.length > limit a q b then throw (IO.userError "excess")
    IO.println s!"{t.answer} {t.length} {t.reads} {t.probes} {t.cells}"
