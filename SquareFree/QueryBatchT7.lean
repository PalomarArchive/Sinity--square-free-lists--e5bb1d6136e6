module

public import SquareFree.QueryBatchL7
public import SquareFree.QueryBatchL8

@[expose] public section

namespace SquareFreeLists.QueryBatch
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem test7_0 : Tests level7 level8 7 0 367 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=0) (n:=22) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=22) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=45) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=68) (n:=23) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=91) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=114) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=137) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=160) (n:=23) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=183) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=206) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=229) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=252) (n:=23) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=275) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=298) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=321) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=344) (n:=23) (by decide +kernel))))))
private theorem test7_367 : Tests level7 level8 7 367 367 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=367) (n:=22) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=389) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=412) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=435) (n:=23) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=458) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=481) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=504) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=527) (n:=23) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=550) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=573) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=596) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=619) (n:=23) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=642) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=665) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=688) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=711) (n:=23) (by decide +kernel))))))
private theorem test7_734 : Tests level7 level8 7 734 367 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=734) (n:=22) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=756) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=779) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=802) (n:=23) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=825) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=848) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=871) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=894) (n:=23) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=917) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=940) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=963) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=986) (n:=23) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1009) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1032) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1055) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1078) (n:=23) (by decide +kernel))))))
private theorem test7_1101 : Tests level7 level8 7 1101 367 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1101) (n:=22) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1123) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1146) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1169) (n:=23) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1192) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1215) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1238) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1261) (n:=23) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1284) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1307) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1330) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1353) (n:=23) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1376) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1399) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1422) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1445) (n:=23) (by decide +kernel))))))
private theorem test7_1468 : Tests level7 level8 7 1468 367 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1468) (n:=22) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1490) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1513) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1536) (n:=23) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1559) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1582) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1605) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1628) (n:=23) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1651) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1674) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1697) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1720) (n:=23) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1743) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1766) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1789) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1812) (n:=23) (by decide +kernel))))))
private theorem test7_1835 : Tests level7 level8 7 1835 367 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1835) (n:=22) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1857) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1880) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1903) (n:=23) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1926) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1949) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1972) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=1995) (n:=23) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2018) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2041) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2064) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2087) (n:=23) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2110) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2133) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2156) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2179) (n:=23) (by decide +kernel))))))
private theorem test7_2202 : Tests level7 level8 7 2202 367 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2202) (n:=22) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2224) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2247) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2270) (n:=23) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2293) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2316) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2339) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2362) (n:=23) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2385) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2408) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2431) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2454) (n:=23) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2477) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2500) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2523) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2546) (n:=23) (by decide +kernel))))))
private theorem test7_2569 : Tests level7 level8 7 2569 367 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2569) (n:=22) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2591) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2614) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2637) (n:=23) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2660) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2683) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2706) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2729) (n:=23) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2752) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2775) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2798) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2821) (n:=23) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2844) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2867) (n:=23) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2890) (n:=23) (by decide +kernel))
(Tests.prove (L:=level7) (U:=level8) (q:=7) (a:=2913) (n:=23) (by decide +kernel))))))
theorem tests7 : Tests level7 level8 7 0 2936 := (Tests.join
(Tests.join
(Tests.join
test7_0
test7_367)
(Tests.join
test7_734
test7_1101))
(Tests.join
(Tests.join
test7_1468
test7_1835)
(Tests.join
test7_2202
test7_2569)))
end SquareFreeLists.QueryBatch
