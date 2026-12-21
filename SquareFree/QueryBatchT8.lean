module

public import SquareFree.QueryBatchL8
public import SquareFree.QueryBatchL9

@[expose] public section

namespace SquareFreeLists.QueryBatch
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem test8_0 : Tests level8 level9 8 0 281 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=0) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=17) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=35) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=52) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=70) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=87) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=105) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=122) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=140) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=157) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=175) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=192) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=210) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=227) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=245) (n:=18) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=263) (n:=18) (by decide +kernel))))))
private theorem test8_281 : Tests level8 level9 8 281 281 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=281) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=298) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=316) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=333) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=351) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=368) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=386) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=403) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=421) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=438) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=456) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=473) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=491) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=508) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=526) (n:=18) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=544) (n:=18) (by decide +kernel))))))
private theorem test8_562 : Tests level8 level9 8 562 281 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=562) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=579) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=597) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=614) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=632) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=649) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=667) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=684) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=702) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=719) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=737) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=754) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=772) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=789) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=807) (n:=18) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=825) (n:=18) (by decide +kernel))))))
private theorem test8_843 : Tests level8 level9 8 843 281 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=843) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=860) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=878) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=895) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=913) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=930) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=948) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=965) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=983) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1000) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1018) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1035) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1053) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1070) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1088) (n:=18) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1106) (n:=18) (by decide +kernel))))))
private theorem test8_1124 : Tests level8 level9 8 1124 281 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1124) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1141) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1159) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1176) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1194) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1211) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1229) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1246) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1264) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1281) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1299) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1316) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1334) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1351) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1369) (n:=18) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1387) (n:=18) (by decide +kernel))))))
private theorem test8_1405 : Tests level8 level9 8 1405 281 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1405) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1422) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1440) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1457) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1475) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1492) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1510) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1527) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1545) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1562) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1580) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1597) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1615) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1632) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1650) (n:=18) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1668) (n:=18) (by decide +kernel))))))
private theorem test8_1686 : Tests level8 level9 8 1686 281 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1686) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1703) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1721) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1738) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1756) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1773) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1791) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1808) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1826) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1843) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1861) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1878) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1896) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1913) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1931) (n:=18) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1949) (n:=18) (by decide +kernel))))))
private theorem test8_1967 : Tests level8 level9 8 1967 281 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1967) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=1984) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2002) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2019) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2037) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2054) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2072) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2089) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2107) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2124) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2142) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2159) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2177) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2194) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2212) (n:=18) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2230) (n:=18) (by decide +kernel))))))
private theorem test8_2248 : Tests level8 level9 8 2248 281 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2248) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2265) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2283) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2300) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2318) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2335) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2353) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2370) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2388) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2405) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2423) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2440) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2458) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2475) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2493) (n:=18) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2511) (n:=18) (by decide +kernel))))))
private theorem test8_2529 : Tests level8 level9 8 2529 281 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2529) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2546) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2564) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2581) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2599) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2616) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2634) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2651) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2669) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2686) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2704) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2721) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2739) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2756) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2774) (n:=18) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2792) (n:=18) (by decide +kernel))))))
private theorem test8_2810 : Tests level8 level9 8 2810 281 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2810) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2827) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2845) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2862) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2880) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2897) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2915) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2932) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2950) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2967) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=2985) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3002) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3020) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3037) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3055) (n:=18) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3073) (n:=18) (by decide +kernel))))))
private theorem test8_3091 : Tests level8 level9 8 3091 281 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3091) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3108) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3126) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3143) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3161) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3178) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3196) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3213) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3231) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3248) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3266) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3283) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3301) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3318) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3336) (n:=18) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3354) (n:=18) (by decide +kernel))))))
private theorem test8_3372 : Tests level8 level9 8 3372 281 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3372) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3389) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3407) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3424) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3442) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3459) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3477) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3494) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3512) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3529) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3547) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3564) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3582) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3599) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3617) (n:=18) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3635) (n:=18) (by decide +kernel))))))
private theorem test8_3653 : Tests level8 level9 8 3653 281 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3653) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3670) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3688) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3705) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3723) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3740) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3758) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3775) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3793) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3810) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3828) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3845) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3863) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3880) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3898) (n:=18) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3916) (n:=18) (by decide +kernel))))))
private theorem test8_3934 : Tests level8 level9 8 3934 281 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3934) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3951) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3969) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=3986) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4004) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4021) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4039) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4056) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4074) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4091) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4109) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4126) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4144) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4161) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4179) (n:=18) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4197) (n:=18) (by decide +kernel))))))
private theorem test8_4215 : Tests level8 level9 8 4215 281 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4215) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4232) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4250) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4267) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4285) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4302) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4320) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4337) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4355) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4372) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4390) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4407) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4425) (n:=17) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4442) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4460) (n:=18) (by decide +kernel))
(Tests.prove (L:=level8) (U:=level9) (q:=8) (a:=4478) (n:=18) (by decide +kernel))))))
theorem tests8 : Tests level8 level9 8 0 4496 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
test8_0
test8_281)
(Tests.join
test8_562
test8_843))
(Tests.join
(Tests.join
test8_1124
test8_1405)
(Tests.join
test8_1686
test8_1967)))
(Tests.join
(Tests.join
(Tests.join
test8_2248
test8_2529)
(Tests.join
test8_2810
test8_3091))
(Tests.join
(Tests.join
test8_3372
test8_3653)
(Tests.join
test8_3934
test8_4215))))
end SquareFreeLists.QueryBatch
