module

public import SquareFree.QueryBatchL9
public import SquareFree.QueryBatchL10

@[expose] public section

namespace SquareFreeLists.QueryBatch
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem test9_0 : Tests level9 level10 9 0 277 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=0) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=17) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=34) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=51) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=69) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=86) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=103) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=120) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=138) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=155) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=172) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=189) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=207) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=224) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=242) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=259) (n:=18) (by decide +kernel))))))
private theorem test9_277 : Tests level9 level10 9 277 277 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=277) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=294) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=311) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=328) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=346) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=363) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=380) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=397) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=415) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=432) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=449) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=466) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=484) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=501) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=519) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=536) (n:=18) (by decide +kernel))))))
private theorem test9_554 : Tests level9 level10 9 554 277 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=554) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=571) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=588) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=605) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=623) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=640) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=657) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=674) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=692) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=709) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=726) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=743) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=761) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=778) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=796) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=813) (n:=18) (by decide +kernel))))))
private theorem test9_831 : Tests level9 level10 9 831 277 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=831) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=848) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=865) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=882) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=900) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=917) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=934) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=951) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=969) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=986) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1003) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1020) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1038) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1055) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1073) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1090) (n:=18) (by decide +kernel))))))
private theorem test9_1108 : Tests level9 level10 9 1108 277 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1108) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1125) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1142) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1159) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1177) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1194) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1211) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1228) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1246) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1263) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1280) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1297) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1315) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1332) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1350) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1367) (n:=18) (by decide +kernel))))))
private theorem test9_1385 : Tests level9 level10 9 1385 277 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1385) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1402) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1419) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1436) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1454) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1471) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1488) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1505) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1523) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1540) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1557) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1574) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1592) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1609) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1627) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1644) (n:=18) (by decide +kernel))))))
private theorem test9_1662 : Tests level9 level10 9 1662 277 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1662) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1679) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1696) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1713) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1731) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1748) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1765) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1782) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1800) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1817) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1834) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1851) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1869) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1886) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1904) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1921) (n:=18) (by decide +kernel))))))
private theorem test9_1939 : Tests level9 level10 9 1939 278 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1939) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1956) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1973) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=1990) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2008) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2025) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2043) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2060) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2078) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2095) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2112) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2129) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2147) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2164) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2182) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2199) (n:=18) (by decide +kernel))))))
private theorem test9_2217 : Tests level9 level10 9 2217 277 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2217) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2234) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2251) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2268) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2286) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2303) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2320) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2337) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2355) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2372) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2389) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2406) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2424) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2441) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2459) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2476) (n:=18) (by decide +kernel))))))
private theorem test9_2494 : Tests level9 level10 9 2494 277 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2494) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2511) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2528) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2545) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2563) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2580) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2597) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2614) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2632) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2649) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2666) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2683) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2701) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2718) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2736) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2753) (n:=18) (by decide +kernel))))))
private theorem test9_2771 : Tests level9 level10 9 2771 277 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2771) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2788) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2805) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2822) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2840) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2857) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2874) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2891) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2909) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2926) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2943) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2960) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2978) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=2995) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3013) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3030) (n:=18) (by decide +kernel))))))
private theorem test9_3048 : Tests level9 level10 9 3048 277 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3048) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3065) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3082) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3099) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3117) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3134) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3151) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3168) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3186) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3203) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3220) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3237) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3255) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3272) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3290) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3307) (n:=18) (by decide +kernel))))))
private theorem test9_3325 : Tests level9 level10 9 3325 277 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3325) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3342) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3359) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3376) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3394) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3411) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3428) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3445) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3463) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3480) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3497) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3514) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3532) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3549) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3567) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3584) (n:=18) (by decide +kernel))))))
private theorem test9_3602 : Tests level9 level10 9 3602 277 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3602) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3619) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3636) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3653) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3671) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3688) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3705) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3722) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3740) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3757) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3774) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3791) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3809) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3826) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3844) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3861) (n:=18) (by decide +kernel))))))
private theorem test9_3879 : Tests level9 level10 9 3879 277 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3879) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3896) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3913) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3930) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3948) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3965) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3982) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=3999) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4017) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4034) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4051) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4068) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4086) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4103) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4121) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4138) (n:=18) (by decide +kernel))))))
private theorem test9_4156 : Tests level9 level10 9 4156 278 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4156) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4173) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4190) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4207) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4225) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4242) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4260) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4277) (n:=18) (by decide +kernel)))))
(Tests.join
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4295) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4312) (n:=17) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4329) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4346) (n:=18) (by decide +kernel))))
(Tests.join
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4364) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4381) (n:=18) (by decide +kernel)))
(Tests.join
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4399) (n:=17) (by decide +kernel))
(Tests.prove (L:=level9) (U:=level10) (q:=9) (a:=4416) (n:=18) (by decide +kernel))))))
theorem tests9 : Tests level9 level10 9 0 4434 := (Tests.join
(Tests.join
(Tests.join
(Tests.join
test9_0
test9_277)
(Tests.join
test9_554
test9_831))
(Tests.join
(Tests.join
test9_1108
test9_1385)
(Tests.join
test9_1662
test9_1939)))
(Tests.join
(Tests.join
(Tests.join
test9_2217
test9_2494)
(Tests.join
test9_2771
test9_3048))
(Tests.join
(Tests.join
test9_3325
test9_3602)
(Tests.join
test9_3879
test9_4156))))
end SquareFreeLists.QueryBatch
