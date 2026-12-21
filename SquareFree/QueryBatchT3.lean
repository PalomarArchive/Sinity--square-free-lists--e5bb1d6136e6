module

public import SquareFree.QueryBatchL3
public import SquareFree.QueryBatchL4

@[expose] public section

namespace SquareFreeLists.QueryBatch
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem tests3 : Tests level3 level4 3 0 57 := (Tests.join
(Tests.prove (L:=level3) (U:=level4) (q:=3) (a:=0) (n:=28) (by decide +kernel))
(Tests.prove (L:=level3) (U:=level4) (q:=3) (a:=28) (n:=29) (by decide +kernel)))
end SquareFreeLists.QueryBatch
