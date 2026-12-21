import SquareFree.AlphaTools
import SquareFree.Values
import SquareFree.RowCap

namespace SquareFreeLists.Bank

noncomputable def mixedTest (b : ℕ) : Bool :=
  let n := pageCount b
  Lanes.check 15 (n*23) (values (128*b) n) (RowCap.reader (128*b) n)

end SquareFreeLists.Bank
