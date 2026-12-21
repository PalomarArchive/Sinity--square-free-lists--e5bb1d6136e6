module

public import SquareFree.DAG

@[expose] public section

namespace SquareFreeLists
open Lean Elab Term

/-- Convert literal hex digits to an ordinary Nat constant using grouped arithmetic.
The bytes are part of the term and no external files are read. -/
elab "blockHex " n:num : term => do
  let digits := (n.raw[0].getAtomVal.replace "_" "").toUTF8
  unless digits.size > 2 && digits[0]! == 48 && digits[1]! == 120 do throwError "expected 0x..."
  let mut i := 2
  let mut value := 0
  while i < digits.size do
    let j := min digits.size (i+128)
    let s := String.fromUTF8! (digits.extract i j)
    let some v := Syntax.decodeNatLitVal? ("0x" ++ s) | throwError "expected hex digits"
    value := (value <<< ((j-i)*4)) + v
    i := j
  return mkRawNatLit value

end SquareFreeLists
