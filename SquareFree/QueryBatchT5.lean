module

public import SquareFree.QueryBatchL5
public import SquareFree.QueryBatchL6

@[expose] public section

namespace SquareFreeLists.QueryBatch
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem test5_0 : Tests level5 level6 5 0 509 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level5) (U:=level6) (q:=5) (a:=0) (n:=31) (by decide +kernel))
(Tests.prove (L:=level5) (U:=level6) (q:=5) (a:=31) (n:=32) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level5) (U:=level6) (q:=5) (a:=63) (n:=32) (by decide +kernel))
(Tests.prove (L:=level5) (U:=level6) (q:=5) (a:=95) (n:=32) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level5) (U:=level6) (q:=5) (a:=127) (n:=31) (by decide +kernel))
(Tests.prove (L:=level5) (U:=level6) (q:=5) (a:=158) (n:=32) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level5) (U:=level6) (q:=5) (a:=190) (n:=32) (by decide +kernel))
(Tests.prove (L:=level5) (U:=level6) (q:=5) (a:=222) (n:=32) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level5) (U:=level6) (q:=5) (a:=254) (n:=31) (by decide +kernel))
(Tests.prove (L:=level5) (U:=level6) (q:=5) (a:=285) (n:=32) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level5) (U:=level6) (q:=5) (a:=317) (n:=32) (by decide +kernel))
(Tests.prove (L:=level5) (U:=level6) (q:=5) (a:=349) (n:=32) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level5) (U:=level6) (q:=5) (a:=381) (n:=32) (by decide +kernel))
(Tests.prove (L:=level5) (U:=level6) (q:=5) (a:=413) (n:=32) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level5) (U:=level6) (q:=5) (a:=445) (n:=32) (by decide +kernel))
(Tests.prove (L:=level5) (U:=level6) (q:=5) (a:=477) (n:=32) (by decide +kernel))))))
theorem tests5 : Tests level5 level6 5 0 509 := test5_0
end SquareFreeLists.QueryBatch
