module

public import SquareFree.QueryBatchL2
public import SquareFree.QueryBatchL3

@[expose] public section

namespace SquareFreeLists.QueryBatch
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem base2 : Covers level2 0 := initial (by decide +kernel)
theorem tests2 : Tests level2 level3 2 0 30 := (Tests.prove (L:=level2) (U:=level3) (q:=2) (a:=0) (n:=30) (by decide +kernel))
end SquareFreeLists.QueryBatch
