import LeanGo
open Go

/-! Micro-benchmarks for the compiled solver primitives (`lake exe gobench`). -/

def timeIt (label : String) (k : Nat) (f : Nat → Nat) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let mut acc := 0
  for i in [0:k] do
    acc := acc + f i
  let t1 ← IO.monoNanosNow
  IO.println s!"{label}: {(t1 - t0) / k} ns per call (checksum {acc % 1000})"

def main : IO Unit := do
  let k := 200000
  timeIt "placeStone 4x4 (model)" k fun i => (placeStone 4 ⟨i % 65536 &&& 0x5a5a, (i * 7) % 65536 &&& 0xa5a5⟩ .black (i % 16)).black
  timeIt "placeStone 4x4 (Fast)" k fun i => (Fast.placeStone 4 ⟨i % 65536 &&& 0x5a5a, (i * 7) % 65536 &&& 0xa5a5⟩ .black (i % 16)).black
  timeIt "full 4" k fun i => full 4 + i
  timeIt "nhbrs 4" k fun i => nhbrs 4 i
  timeIt "col0 4" k fun i => col0 4 + i
  timeIt "compl" k fun i => compl 4 i
  timeIt "land" k fun i => i &&& 12345
  timeIt "xor" k fun i => i ^^^ 12345
  timeIt "shiftRight" k fun i => i >>> 3
  timeIt "shiftLeft" k fun i => i <<< 3
  timeIt "div" k fun i => 65535 / (i % 7 + 1)
  timeIt "pow" k fun i => 2 ^ (i % 16)
  timeIt "shiftW" k fun i => shiftW 4 i
  timeIt "shiftE" k fun i => shiftE 4 i
  let hs : Std.HashSet Board := (List.range 30).foldl (fun s j => s.insert ⟨j, j * 3⟩) {}
  timeIt "HashSet.contains" k fun i => if hs.contains ⟨i % 40, (i % 40) * 3⟩ then 1 else 0
