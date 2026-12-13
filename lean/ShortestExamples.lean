import Results.Shortest
open ENX.Sharing

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    let [p,q,n] := line.trimAscii.toString.splitOn " " | throw (IO.userError "need p q n")
    let x := mkRat p.toInt! q.toNat!
    let out := if n == "-" then shortest x else trySize x n.toNat!
    match out with
    | none => IO.println "none"
    | some gates => IO.println (repr gates |>.pretty 1000000)
