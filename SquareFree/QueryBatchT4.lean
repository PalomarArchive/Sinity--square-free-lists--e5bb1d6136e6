module

public import SquareFree.QueryBatchL4
public import SquareFree.QueryBatchL5

@[expose] public section

namespace SquareFreeLists.QueryBatch
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem tests4 : Tests level4 level5 4 0 145 := (Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level4) (U:=level5) (q:=4) (a:=0) (n:=18) (by decide +kernel))
(Tests.prove (L:=level4) (U:=level5) (q:=4) (a:=18) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level4) (U:=level5) (q:=4) (a:=36) (n:=18) (by decide +kernel))
(Tests.prove (L:=level4) (U:=level5) (q:=4) (a:=54) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level4) (U:=level5) (q:=4) (a:=72) (n:=18) (by decide +kernel))
(Tests.prove (L:=level4) (U:=level5) (q:=4) (a:=90) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level4) (U:=level5) (q:=4) (a:=108) (n:=18) (by decide +kernel))
(Tests.prove (L:=level4) (U:=level5) (q:=4) (a:=126) (n:=19) (by decide +kernel)))))
end SquareFreeLists.QueryBatch
