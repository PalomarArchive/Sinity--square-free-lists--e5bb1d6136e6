module

public import SquareFree.QueryBatchL6
public import SquareFree.QueryBatchL7

@[expose] public section

namespace SquareFreeLists.QueryBatch
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem test6_0 : Tests level6 level7 6 0 335 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=0) (n:=20) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=20) (n:=21) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=41) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=62) (n:=21) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=83) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=104) (n:=21) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=125) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=146) (n:=21) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=167) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=188) (n:=21) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=209) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=230) (n:=21) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=251) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=272) (n:=21) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=293) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=314) (n:=21) (by decide +kernel))))))
private theorem test6_335 : Tests level6 level7 6 335 336 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=335) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=356) (n:=21) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=377) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=398) (n:=21) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=419) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=440) (n:=21) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=461) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=482) (n:=21) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=503) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=524) (n:=21) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=545) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=566) (n:=21) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=587) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=608) (n:=21) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=629) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=650) (n:=21) (by decide +kernel))))))
private theorem test6_671 : Tests level6 level7 6 671 336 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=671) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=692) (n:=21) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=713) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=734) (n:=21) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=755) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=776) (n:=21) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=797) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=818) (n:=21) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=839) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=860) (n:=21) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=881) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=902) (n:=21) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=923) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=944) (n:=21) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=965) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=986) (n:=21) (by decide +kernel))))))
private theorem test6_1007 : Tests level6 level7 6 1007 336 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=1007) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=1028) (n:=21) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=1049) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=1070) (n:=21) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=1091) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=1112) (n:=21) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=1133) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=1154) (n:=21) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=1175) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=1196) (n:=21) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=1217) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=1238) (n:=21) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=1259) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=1280) (n:=21) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=1301) (n:=21) (by decide +kernel))
(Tests.prove (L:=level6) (U:=level7) (q:=6) (a:=1322) (n:=21) (by decide +kernel))))))
theorem tests6 : Tests level6 level7 6 0 1343 := (Tests.join
(Tests.join
test6_0
test6_335)
(Tests.join
test6_671
test6_1007))
end SquareFreeLists.QueryBatch
