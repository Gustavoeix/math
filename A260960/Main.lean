import Certificates.Witness

def main : IO Unit := do
  let h ← IO.FS.Handle.mk "Certificates/witnesses.txt" .read
  let mut n := 0
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    match (line.trim.splitOn " ").mapM String.toNat? with
    | some (p::a::b::c::qs) =>
      unless p > 7 && Sun.checkWitness p a b c qs do
        throw (IO.userError s!"invalid witness at {p}")
      n := n + 1
    | _ => throw (IO.userError "bad record")
  unless n == 317284 do throw (IO.userError s!"unexpected count {n}")
  IO.println s!"{n} records passed checkWitness (soundness assumes prime p)"
