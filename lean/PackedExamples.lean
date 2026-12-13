import Results.Certificates
open ENX.Sharing

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    let [a,q] := line.trimAscii.toString.splitOn " " | throw (IO.userError "need numerator and denominator")
    if q.toNat! = 0 then throw (IO.userError "positive denominator required")
    let x := mkRat a.toInt! q.toNat!
    match packed x with
    | none => IO.println "none"
    | some (P,d) =>
      let m := P.length + d
      unless check x m (P,d) do throw (IO.userError "certificate failed")
      if m > 0 && check x (m-1) (P,d) then throw (IO.userError "underbudget accepted")
      if check x m (P,d+1) || check (x+1) m (P,d) || check x (m+1) ((P.length+1,0)::P,d) then
        throw (IO.userError "tampering accepted")
      IO.println s!"{d} {repr P |>.pretty 1000000}"
