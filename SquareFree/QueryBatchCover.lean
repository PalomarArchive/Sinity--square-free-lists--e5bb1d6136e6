module

public import SquareFree.QueryBatchT2
public import SquareFree.QueryBatchT3
public import SquareFree.QueryBatchT4
public import SquareFree.QueryBatchT5
public import SquareFree.QueryBatchT6
public import SquareFree.QueryBatchT7
public import SquareFree.QueryBatchT8
public import SquareFree.QueryBatchT9

@[expose] public section

namespace SquareFreeLists.QueryBatch
theorem covered10 : Covers level10 8 := by
  have base3 : Covers level3 1 := promote base2 tests2
  have base4 : Covers level4 2 := promote base3 tests3
  have base5 : Covers level5 3 := promote base4 tests4
  have base6 : Covers level6 4 := promote base5 tests5
  have base7 : Covers level7 5 := promote base6 tests6
  have base8 : Covers level8 6 := promote base7 tests7
  have base9 : Covers level9 7 := promote base8 tests8
  have base10 : Covers level10 8 := promote base9 tests9
  exact base10
theorem final {S : Bank.Store} (hp : Passed S level10 10) : Covered S GraphDag.simple GraphDag.width 10 := checked covered10 hp
end SquareFreeLists.QueryBatch
