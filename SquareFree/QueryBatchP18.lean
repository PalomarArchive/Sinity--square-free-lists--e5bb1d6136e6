module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece1388_0_0 : part store 1388 0 0 142 = true := by decide +kernel
private theorem piece1388_0_142 : part store 1388 0 142 142 = true := by decide +kernel
private theorem piece1388_0_284 : part store 1388 0 284 142 = true := by decide +kernel
private theorem piece1388_0_426 : rest store 1388 0 426 = true := by decide +kernel
private theorem frame1388 : portion store 1388 1 := (portion.one (i:=1388) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1388_0_0
(rest.prepend (a:=142) (n:=142) piece1388_0_142
(rest.prepend (a:=284) (n:=142) piece1388_0_284
piece1388_0_426)))) (by decide +kernel))
private theorem piece1389_0_0 : part store 1389 0 0 117 = true := by decide +kernel
private theorem piece1389_0_117 : rest store 1389 0 117 = true := by decide +kernel
private theorem frame1389 : portion store 1389 1 := (portion.one (i:=1389) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=117) piece1389_0_0
piece1389_0_117)) (by decide +kernel))
private theorem piece1390_0_0 : part store 1390 0 0 85 = true := by decide +kernel
private theorem piece1390_0_85 : rest store 1390 0 85 = true := by decide +kernel
private theorem frame1390 : portion store 1390 1 := (portion.one (i:=1390) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece1390_0_0
piece1390_0_85)) (by decide +kernel))
private theorem frame1391 : portion store 1391 1 := (portion.one (i:=1391) (n:=1) (tailChecks.one (show rest store 1391 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1392_0_0 : part store 1392 0 0 141 = true := by decide +kernel
private theorem piece1392_0_141 : part store 1392 0 141 141 = true := by decide +kernel
private theorem piece1392_0_282 : rest store 1392 0 282 = true := by decide +kernel
private theorem frame1392 : portion store 1392 1 := (portion.one (i:=1392) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1392_0_0
(rest.prepend (a:=141) (n:=141) piece1392_0_141
piece1392_0_282))) (by decide +kernel))
private theorem piece1393_0_0 : part store 1393 0 0 142 = true := by decide +kernel
private theorem piece1393_0_142 : part store 1393 0 142 142 = true := by decide +kernel
private theorem piece1393_0_284 : part store 1393 0 284 142 = true := by decide +kernel
private theorem piece1393_0_426 : rest store 1393 0 426 = true := by decide +kernel
private theorem frame1393 : portion store 1393 1 := (portion.one (i:=1393) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1393_0_0
(rest.prepend (a:=142) (n:=142) piece1393_0_142
(rest.prepend (a:=284) (n:=142) piece1393_0_284
piece1393_0_426)))) (by decide +kernel))
private theorem piece1394_0_0 : part store 1394 0 0 152 = true := by decide +kernel
private theorem piece1394_0_152 : rest store 1394 0 152 = true := by decide +kernel
private theorem frame1394 : portion store 1394 1 := (portion.one (i:=1394) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece1394_0_0
piece1394_0_152)) (by decide +kernel))
private theorem frame1395 : portion store 1395 1 := (portion.one (i:=1395) (n:=1) (tailChecks.one (show rest store 1395 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1396 : portion store 1396 1 := (portion.one (i:=1396) (n:=1) (tailChecks.one (show rest store 1396 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1397 : portion store 1397 1 := (portion.one (i:=1397) (n:=1) (tailChecks.one (show rest store 1397 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1398 : portion store 1398 1 := (portion.one (i:=1398) (n:=1) (tailChecks.one (show rest store 1398 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1399 : portion store 1399 1 := (portion.one (i:=1399) (n:=1) (tailChecks.one (show rest store 1399 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1400_0_0 : part store 1400 0 0 136 = true := by decide +kernel
private theorem piece1400_0_136 : part store 1400 0 136 137 = true := by decide +kernel
private theorem piece1400_0_273 : part store 1400 0 273 137 = true := by decide +kernel
private theorem piece1400_0_410 : rest store 1400 0 410 = true := by decide +kernel
private theorem frame1400 : portion store 1400 1 := (portion.one (i:=1400) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=136) piece1400_0_0
(rest.prepend (a:=136) (n:=137) piece1400_0_136
(rest.prepend (a:=273) (n:=137) piece1400_0_273
piece1400_0_410)))) (by decide +kernel))
private theorem piece1401_0_0 : part store 1401 0 0 145 = true := by decide +kernel
private theorem piece1401_0_145 : rest store 1401 0 145 = true := by decide +kernel
private theorem frame1401 : portion store 1401 1 := (portion.one (i:=1401) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1401_0_0
piece1401_0_145)) (by decide +kernel))
private theorem frame1402 : portion store 1402 1 := (portion.one (i:=1402) (n:=1) (tailChecks.one (show rest store 1402 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1403 : portion store 1403 1 := (portion.one (i:=1403) (n:=1) (tailChecks.one (show rest store 1403 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1404 : portion store 1404 1 := (portion.one (i:=1404) (n:=1) (tailChecks.one (show rest store 1404 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1405 : portion store 1405 1 := (portion.one (i:=1405) (n:=1) (tailChecks.one (show rest store 1405 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1406 : portion store 1406 1 := (portion.one (i:=1406) (n:=1) (tailChecks.one (show rest store 1406 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1407_0_0 : part store 1407 0 0 137 = true := by decide +kernel
private theorem piece1407_0_137 : part store 1407 0 137 138 = true := by decide +kernel
private theorem piece1407_0_275 : rest store 1407 0 275 = true := by decide +kernel
private theorem frame1407 : portion store 1407 1 := (portion.one (i:=1407) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=137) piece1407_0_0
(rest.prepend (a:=137) (n:=138) piece1407_0_137
piece1407_0_275))) (by decide +kernel))
private theorem piece1408_0_0 : part store 1408 0 0 136 = true := by decide +kernel
private theorem piece1408_0_136 : part store 1408 0 136 137 = true := by decide +kernel
private theorem piece1408_0_273 : part store 1408 0 273 137 = true := by decide +kernel
private theorem piece1408_0_410 : rest store 1408 0 410 = true := by decide +kernel
private theorem frame1408 : portion store 1408 1 := (portion.one (i:=1408) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=136) piece1408_0_0
(rest.prepend (a:=136) (n:=137) piece1408_0_136
(rest.prepend (a:=273) (n:=137) piece1408_0_273
piece1408_0_410)))) (by decide +kernel))
private theorem piece1409_0_0 : part store 1409 0 0 152 = true := by decide +kernel
private theorem piece1409_0_152 : rest store 1409 0 152 = true := by decide +kernel
private theorem frame1409 : portion store 1409 1 := (portion.one (i:=1409) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece1409_0_0
piece1409_0_152)) (by decide +kernel))
private theorem frame1410 : portion store 1410 1 := (portion.one (i:=1410) (n:=1) (tailChecks.one (show rest store 1410 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1411 : portion store 1411 1 := (portion.one (i:=1411) (n:=1) (tailChecks.one (show rest store 1411 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1412 : portion store 1412 1 := (portion.one (i:=1412) (n:=1) (tailChecks.one (show rest store 1412 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1413 : portion store 1413 1 := (portion.one (i:=1413) (n:=1) (tailChecks.one (show rest store 1413 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1414 : portion store 1414 1 := (portion.one (i:=1414) (n:=1) (tailChecks.one (show rest store 1414 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1415 : portion store 1415 1 := (portion.one (i:=1415) (n:=1) (tailChecks.one (show rest store 1415 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1416 : portion store 1416 1 := (portion.one (i:=1416) (n:=1) (tailChecks.one (show rest store 1416 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1417 : portion store 1417 1 := (portion.one (i:=1417) (n:=1) (tailChecks.one (show rest store 1417 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1418 : portion store 1418 1 := (portion.one (i:=1418) (n:=1) (tailChecks.one (show rest store 1418 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1419 : portion store 1419 1 := (portion.one (i:=1419) (n:=1) (tailChecks.one (show rest store 1419 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1420 : portion store 1420 1 := (portion.one (i:=1420) (n:=1) (tailChecks.one (show rest store 1420 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1421 : portion store 1421 1 := (portion.one (i:=1421) (n:=1) (tailChecks.one (show rest store 1421 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1422 : portion store 1422 1 := (portion.one (i:=1422) (n:=1) (tailChecks.one (show rest store 1422 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1423 : portion store 1423 1 := (portion.one (i:=1423) (n:=1) (tailChecks.one (show rest store 1423 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1424_0_0 : part store 1424 0 0 141 = true := by decide +kernel
private theorem piece1424_0_141 : rest store 1424 0 141 = true := by decide +kernel
private theorem frame1424 : portion store 1424 1 := (portion.one (i:=1424) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1424_0_0
piece1424_0_141)) (by decide +kernel))
private theorem piece1425_0_0 : part store 1425 0 0 145 = true := by decide +kernel
private theorem piece1425_0_145 : rest store 1425 0 145 = true := by decide +kernel
private theorem frame1425 : portion store 1425 1 := (portion.one (i:=1425) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1425_0_0
piece1425_0_145)) (by decide +kernel))
private theorem frame1426 : portion store 1426 1 := (portion.one (i:=1426) (n:=1) (tailChecks.one (show rest store 1426 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1427 : portion store 1427 1 := (portion.one (i:=1427) (n:=1) (tailChecks.one (show rest store 1427 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1428 : portion store 1428 1 := (portion.one (i:=1428) (n:=1) (tailChecks.one (show rest store 1428 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1429_0_0 : part store 1429 0 0 132 = true := by decide +kernel
private theorem piece1429_0_132 : part store 1429 0 132 133 = true := by decide +kernel
private theorem piece1429_0_265 : rest store 1429 0 265 = true := by decide +kernel
private theorem frame1429 : portion store 1429 1 := (portion.one (i:=1429) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece1429_0_0
(rest.prepend (a:=132) (n:=133) piece1429_0_132
piece1429_0_265))) (by decide +kernel))
private theorem piece1430_0_0 : part store 1430 0 0 142 = true := by decide +kernel
private theorem piece1430_0_142 : part store 1430 0 142 142 = true := by decide +kernel
private theorem piece1430_0_284 : part store 1430 0 284 142 = true := by decide +kernel
private theorem piece1430_0_426 : rest store 1430 0 426 = true := by decide +kernel
private theorem frame1430 : portion store 1430 1 := (portion.one (i:=1430) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1430_0_0
(rest.prepend (a:=142) (n:=142) piece1430_0_142
(rest.prepend (a:=284) (n:=142) piece1430_0_284
piece1430_0_426)))) (by decide +kernel))
private theorem piece1431_0_0 : part store 1431 0 0 152 = true := by decide +kernel
private theorem piece1431_0_152 : rest store 1431 0 152 = true := by decide +kernel
private theorem frame1431 : portion store 1431 1 := (portion.one (i:=1431) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece1431_0_0
piece1431_0_152)) (by decide +kernel))
private theorem frame1432 : portion store 1432 1 := (portion.one (i:=1432) (n:=1) (tailChecks.one (show rest store 1432 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1433 : portion store 1433 1 := (portion.one (i:=1433) (n:=1) (tailChecks.one (show rest store 1433 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1434 : portion store 1434 1 := (portion.one (i:=1434) (n:=1) (tailChecks.one (show rest store 1434 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1435 : portion store 1435 1 := (portion.one (i:=1435) (n:=1) (tailChecks.one (show rest store 1435 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1436_0_0 : part store 1436 0 0 132 = true := by decide +kernel
private theorem piece1436_0_132 : part store 1436 0 132 133 = true := by decide +kernel
private theorem piece1436_0_265 : rest store 1436 0 265 = true := by decide +kernel
private theorem frame1436 : portion store 1436 1 := (portion.one (i:=1436) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece1436_0_0
(rest.prepend (a:=132) (n:=133) piece1436_0_132
piece1436_0_265))) (by decide +kernel))
private theorem piece1437_0_0 : part store 1437 0 0 145 = true := by decide +kernel
private theorem piece1437_0_145 : part store 1437 0 145 145 = true := by decide +kernel
private theorem piece1437_0_290 : rest store 1437 0 290 = true := by decide +kernel
private theorem frame1437 : portion store 1437 1 := (portion.one (i:=1437) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1437_0_0
(rest.prepend (a:=145) (n:=145) piece1437_0_145
piece1437_0_290))) (by decide +kernel))
private theorem piece1438_0_0 : part store 1438 0 0 145 = true := by decide +kernel
private theorem piece1438_0_145 : part store 1438 0 145 145 = true := by decide +kernel
private theorem piece1438_0_290 : rest store 1438 0 290 = true := by decide +kernel
private theorem frame1438 : portion store 1438 1 := (portion.one (i:=1438) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1438_0_0
(rest.prepend (a:=145) (n:=145) piece1438_0_145
piece1438_0_290))) (by decide +kernel))
private theorem piece1439_0_0 : part store 1439 0 0 150 = true := by decide +kernel
private theorem piece1439_0_150 : rest store 1439 0 150 = true := by decide +kernel
private theorem frame1439 : portion store 1439 1 := (portion.one (i:=1439) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1439_0_0
piece1439_0_150)) (by decide +kernel))
private theorem frame1440 : portion store 1440 1 := (portion.one (i:=1440) (n:=1) (tailChecks.one (show rest store 1440 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1441 : portion store 1441 1 := (portion.one (i:=1441) (n:=1) (tailChecks.one (show rest store 1441 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1442 : portion store 1442 1 := (portion.one (i:=1442) (n:=1) (tailChecks.one (show rest store 1442 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1443_0_0 : part store 1443 0 0 155 = true := by decide +kernel
private theorem piece1443_0_155 : rest store 1443 0 155 = true := by decide +kernel
private theorem frame1443 : portion store 1443 1 := (portion.one (i:=1443) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=155) piece1443_0_0
piece1443_0_155)) (by decide +kernel))
private theorem piece1444_0_0 : part store 1444 0 0 139 = true := by decide +kernel
private theorem piece1444_0_139 : part store 1444 0 139 139 = true := by decide +kernel
private theorem piece1444_0_278 : part store 1444 0 278 139 = true := by decide +kernel
private theorem piece1444_0_417 : rest store 1444 0 417 = true := by decide +kernel
private theorem frame1444 : portion store 1444 1 := (portion.one (i:=1444) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=139) piece1444_0_0
(rest.prepend (a:=139) (n:=139) piece1444_0_139
(rest.prepend (a:=278) (n:=139) piece1444_0_278
piece1444_0_417)))) (by decide +kernel))
private theorem piece1445_0_0 : part store 1445 0 0 141 = true := by decide +kernel
private theorem piece1445_0_141 : part store 1445 0 141 141 = true := by decide +kernel
private theorem piece1445_0_282 : rest store 1445 0 282 = true := by decide +kernel
private theorem frame1445 : portion store 1445 1 := (portion.one (i:=1445) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1445_0_0
(rest.prepend (a:=141) (n:=141) piece1445_0_141
piece1445_0_282))) (by decide +kernel))
private theorem piece1446_0_0 : part store 1446 0 0 146 = true := by decide +kernel
private theorem piece1446_0_146 : rest store 1446 0 146 = true := by decide +kernel
private theorem frame1446 : portion store 1446 1 := (portion.one (i:=1446) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=146) piece1446_0_0
piece1446_0_146)) (by decide +kernel))
private theorem piece1447_0_0 : part store 1447 0 0 136 = true := by decide +kernel
private theorem piece1447_0_136 : part store 1447 0 136 137 = true := by decide +kernel
private theorem piece1447_0_273 : part store 1447 0 273 137 = true := by decide +kernel
private theorem piece1447_0_410 : rest store 1447 0 410 = true := by decide +kernel
private theorem frame1447 : portion store 1447 1 := (portion.one (i:=1447) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=136) piece1447_0_0
(rest.prepend (a:=136) (n:=137) piece1447_0_136
(rest.prepend (a:=273) (n:=137) piece1447_0_273
piece1447_0_410)))) (by decide +kernel))
private theorem piece1448_0_0 : part store 1448 0 0 118 = true := by decide +kernel
private theorem piece1448_0_118 : rest store 1448 0 118 = true := by decide +kernel
private theorem frame1448 : portion store 1448 1 := (portion.one (i:=1448) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=118) piece1448_0_0
piece1448_0_118)) (by decide +kernel))
private theorem frame1449 : portion store 1449 1 := (portion.one (i:=1449) (n:=1) (tailChecks.one (show rest store 1449 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1450_0_0 : rest store 1450 0 0 = true := by decide +kernel
private theorem piece1450_1_0 : rest store 1450 1 0 = true := by decide +kernel
private theorem frame1450 : portion store 1450 1 := (portion.one (i:=1450) (n:=2) (tailChecks.join
(tailChecks.one piece1450_0_0)
(tailChecks.one piece1450_1_0)) (by decide +kernel))
private theorem piece1451_0_0 : rest store 1451 0 0 = true := by decide +kernel
private theorem piece1451_1_0 : rest store 1451 1 0 = true := by decide +kernel
private theorem frame1451 : portion store 1451 1 := (portion.one (i:=1451) (n:=2) (tailChecks.join
(tailChecks.one piece1451_0_0)
(tailChecks.one piece1451_1_0)) (by decide +kernel))
private theorem frame1452 : portion store 1452 1 := (portion.one (i:=1452) (n:=1) (tailChecks.one (show rest store 1452 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1453 : portion store 1453 1 := (portion.one (i:=1453) (n:=1) (tailChecks.one (show rest store 1453 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1454 : portion store 1454 1 := (portion.one (i:=1454) (n:=1) (tailChecks.one (show rest store 1454 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1455_0_0 : rest store 1455 0 0 = true := by decide +kernel
private theorem piece1455_1_0 : rest store 1455 1 0 = true := by decide +kernel
private theorem frame1455 : portion store 1455 1 := (portion.one (i:=1455) (n:=2) (tailChecks.join
(tailChecks.one piece1455_0_0)
(tailChecks.one piece1455_1_0)) (by decide +kernel))
private theorem piece1456_0_0 : rest store 1456 0 0 = true := by decide +kernel
private theorem piece1456_1_0 : rest store 1456 1 0 = true := by decide +kernel
private theorem piece1456_2_0 : rest store 1456 2 0 = true := by decide +kernel
private theorem piece1456_3_0 : rest store 1456 3 0 = true := by decide +kernel
private theorem frame1456 : portion store 1456 1 := (portion.one (i:=1456) (n:=4) (tailChecks.join
(tailChecks.join
(tailChecks.one piece1456_0_0)
(tailChecks.one piece1456_1_0))
(tailChecks.join
(tailChecks.one piece1456_2_0)
(tailChecks.one piece1456_3_0))) (by decide +kernel))
private theorem piece1457_0_0 : rest store 1457 0 0 = true := by decide +kernel
private theorem piece1457_1_0 : rest store 1457 1 0 = true := by decide +kernel
private theorem piece1457_2_0 : rest store 1457 2 0 = true := by decide +kernel
private theorem frame1457 : portion store 1457 1 := (portion.one (i:=1457) (n:=3) (tailChecks.join
(tailChecks.one piece1457_0_0)
(tailChecks.join
(tailChecks.one piece1457_1_0)
(tailChecks.one piece1457_2_0))) (by decide +kernel))
private theorem frame1458 : portion store 1458 1 := (portion.one (i:=1458) (n:=1) (tailChecks.one (show rest store 1458 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1459 : portion store 1459 1 := (portion.one (i:=1459) (n:=1) (tailChecks.one (show rest store 1459 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1460 : portion store 1460 1 := (portion.one (i:=1460) (n:=1) (tailChecks.one (show rest store 1460 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1461 : portion store 1461 1 := (portion.one (i:=1461) (n:=1) (tailChecks.one (show rest store 1461 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1462_0_0 : part store 1462 0 0 132 = true := by decide +kernel
private theorem piece1462_0_132 : part store 1462 0 132 133 = true := by decide +kernel
private theorem piece1462_0_265 : rest store 1462 0 265 = true := by decide +kernel
private theorem frame1462 : portion store 1462 1 := (portion.one (i:=1462) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece1462_0_0
(rest.prepend (a:=132) (n:=133) piece1462_0_132
piece1462_0_265))) (by decide +kernel))
private theorem frame1463 : portion store 1463 1 := (portion.one (i:=1463) (n:=1) (tailChecks.one (show rest store 1463 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1464 : portion store 1464 1 := (portion.one (i:=1464) (n:=1) (tailChecks.one (show rest store 1464 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1465 : portion store 1465 1 := (portion.one (i:=1465) (n:=1) (tailChecks.one (show rest store 1465 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1466_0_0 : part store 1466 0 0 150 = true := by decide +kernel
private theorem piece1466_0_150 : rest store 1466 0 150 = true := by decide +kernel
private theorem frame1466 : portion store 1466 1 := (portion.one (i:=1466) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1466_0_0
piece1466_0_150)) (by decide +kernel))
private theorem piece1467_0_0 : part store 1467 0 0 142 = true := by decide +kernel
private theorem piece1467_0_142 : part store 1467 0 142 142 = true := by decide +kernel
private theorem piece1467_0_284 : part store 1467 0 284 142 = true := by decide +kernel
private theorem piece1467_0_426 : rest store 1467 0 426 = true := by decide +kernel
private theorem frame1467 : portion store 1467 1 := (portion.one (i:=1467) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1467_0_0
(rest.prepend (a:=142) (n:=142) piece1467_0_142
(rest.prepend (a:=284) (n:=142) piece1467_0_284
piece1467_0_426)))) (by decide +kernel))
private theorem piece1468_0_0 : part store 1468 0 0 152 = true := by decide +kernel
private theorem piece1468_0_152 : rest store 1468 0 152 = true := by decide +kernel
private theorem frame1468 : portion store 1468 1 := (portion.one (i:=1468) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece1468_0_0
piece1468_0_152)) (by decide +kernel))
private theorem frame1469 : portion store 1469 1 := (portion.one (i:=1469) (n:=1) (tailChecks.one (show rest store 1469 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1470 : portion store 1470 1 := (portion.one (i:=1470) (n:=1) (tailChecks.one (show rest store 1470 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1471 : portion store 1471 1 := (portion.one (i:=1471) (n:=1) (tailChecks.one (show rest store 1471 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1472 : portion store 1472 1 := (portion.one (i:=1472) (n:=1) (tailChecks.one (show rest store 1472 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1473 : portion store 1473 1 := (portion.one (i:=1473) (n:=1) (tailChecks.one (show rest store 1473 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1474 : portion store 1474 1 := (portion.one (i:=1474) (n:=1) (tailChecks.one (show rest store 1474 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1475 : portion store 1475 1 := (portion.one (i:=1475) (n:=1) (tailChecks.one (show rest store 1475 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1476 : portion store 1476 1 := (portion.one (i:=1476) (n:=1) (tailChecks.one (show rest store 1476 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1477 : portion store 1477 1 := (portion.one (i:=1477) (n:=1) (tailChecks.one (show rest store 1477 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1478_0_0 : part store 1478 0 0 150 = true := by decide +kernel
private theorem piece1478_0_150 : rest store 1478 0 150 = true := by decide +kernel
private theorem frame1478 : portion store 1478 1 := (portion.one (i:=1478) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1478_0_0
piece1478_0_150)) (by decide +kernel))
private theorem piece1479_0_0 : part store 1479 0 0 142 = true := by decide +kernel
private theorem piece1479_0_142 : part store 1479 0 142 142 = true := by decide +kernel
private theorem piece1479_0_284 : part store 1479 0 284 142 = true := by decide +kernel
private theorem piece1479_0_426 : rest store 1479 0 426 = true := by decide +kernel
private theorem frame1479 : portion store 1479 1 := (portion.one (i:=1479) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1479_0_0
(rest.prepend (a:=142) (n:=142) piece1479_0_142
(rest.prepend (a:=284) (n:=142) piece1479_0_284
piece1479_0_426)))) (by decide +kernel))
private theorem frame1480 : portion store 1480 1 := (portion.one (i:=1480) (n:=1) (tailChecks.one (show rest store 1480 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1481_0_0 : rest store 1481 0 0 = true := by decide +kernel
private theorem piece1481_1_0 : rest store 1481 1 0 = true := by decide +kernel
private theorem piece1481_2_0 : rest store 1481 2 0 = true := by decide +kernel
private theorem frame1481 : portion store 1481 1 := (portion.one (i:=1481) (n:=3) (tailChecks.join
(tailChecks.one piece1481_0_0)
(tailChecks.join
(tailChecks.one piece1481_1_0)
(tailChecks.one piece1481_2_0))) (by decide +kernel))
private theorem piece1482_0_0 : rest store 1482 0 0 = true := by decide +kernel
private theorem piece1482_1_0 : rest store 1482 1 0 = true := by decide +kernel
private theorem frame1482 : portion store 1482 1 := (portion.one (i:=1482) (n:=2) (tailChecks.join
(tailChecks.one piece1482_0_0)
(tailChecks.one piece1482_1_0)) (by decide +kernel))
private theorem frame1483 : portion store 1483 1 := (portion.one (i:=1483) (n:=1) (tailChecks.one (show rest store 1483 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1484 : portion store 1484 1 := (portion.one (i:=1484) (n:=1) (tailChecks.one (show rest store 1484 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1485 : portion store 1485 1 := (portion.one (i:=1485) (n:=1) (tailChecks.one (show rest store 1485 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1486_0_0 : part store 1486 0 0 145 = true := by decide +kernel
private theorem piece1486_0_145 : part store 1486 0 145 145 = true := by decide +kernel
private theorem piece1486_0_290 : rest store 1486 0 290 = true := by decide +kernel
private theorem frame1486 : portion store 1486 1 := (portion.one (i:=1486) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1486_0_0
(rest.prepend (a:=145) (n:=145) piece1486_0_145
piece1486_0_290))) (by decide +kernel))
private theorem frame1487 : portion store 1487 1 := (portion.one (i:=1487) (n:=1) (tailChecks.one (show rest store 1487 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1488 : portion store 1488 1 := (portion.one (i:=1488) (n:=1) (tailChecks.one (show rest store 1488 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1489 : portion store 1489 1 := (portion.one (i:=1489) (n:=1) (tailChecks.one (show rest store 1489 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1490_0_0 : part store 1490 0 0 145 = true := by decide +kernel
private theorem piece1490_0_145 : part store 1490 0 145 145 = true := by decide +kernel
private theorem piece1490_0_290 : rest store 1490 0 290 = true := by decide +kernel
private theorem frame1490 : portion store 1490 1 := (portion.one (i:=1490) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1490_0_0
(rest.prepend (a:=145) (n:=145) piece1490_0_145
piece1490_0_290))) (by decide +kernel))
private theorem frame1491 : portion store 1491 1 := (portion.one (i:=1491) (n:=1) (tailChecks.one (show rest store 1491 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1492 : portion store 1492 1 := (portion.one (i:=1492) (n:=1) (tailChecks.one (show rest store 1492 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1493 : portion store 1493 1 := (portion.one (i:=1493) (n:=1) (tailChecks.one (show rest store 1493 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1494 : portion store 1494 1 := (portion.one (i:=1494) (n:=1) (tailChecks.one (show rest store 1494 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1495_0_0 : part store 1495 0 0 145 = true := by decide +kernel
private theorem piece1495_0_145 : part store 1495 0 145 145 = true := by decide +kernel
private theorem piece1495_0_290 : rest store 1495 0 290 = true := by decide +kernel
private theorem frame1495 : portion store 1495 1 := (portion.one (i:=1495) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1495_0_0
(rest.prepend (a:=145) (n:=145) piece1495_0_145
piece1495_0_290))) (by decide +kernel))
private theorem frame1496 : portion store 1496 1 := (portion.one (i:=1496) (n:=1) (tailChecks.one (show rest store 1496 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1497 : portion store 1497 1 := (portion.one (i:=1497) (n:=1) (tailChecks.one (show rest store 1497 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1498 : portion store 1498 1 := (portion.one (i:=1498) (n:=1) (tailChecks.one (show rest store 1498 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1499 : portion store 1499 1 := (portion.one (i:=1499) (n:=1) (tailChecks.one (show rest store 1499 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1500 : portion store 1500 1 := (portion.one (i:=1500) (n:=1) (tailChecks.one (show rest store 1500 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1501 : portion store 1501 1 := (portion.one (i:=1501) (n:=1) (tailChecks.one (show rest store 1501 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1502 : portion store 1502 1 := (portion.one (i:=1502) (n:=1) (tailChecks.one (show rest store 1502 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1503 : portion store 1503 1 := (portion.one (i:=1503) (n:=1) (tailChecks.one (show rest store 1503 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1504 : portion store 1504 1 := (portion.one (i:=1504) (n:=1) (tailChecks.one (show rest store 1504 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1505 : portion store 1505 1 := (portion.one (i:=1505) (n:=1) (tailChecks.one (show rest store 1505 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1506 : portion store 1506 1 := (portion.one (i:=1506) (n:=1) (tailChecks.one (show rest store 1506 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1507 : portion store 1507 1 := (portion.one (i:=1507) (n:=1) (tailChecks.one (show rest store 1507 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1508 : portion store 1508 1 := (portion.one (i:=1508) (n:=1) (tailChecks.one (show rest store 1508 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1509 : portion store 1509 1 := (portion.one (i:=1509) (n:=1) (tailChecks.one (show rest store 1509 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1510 : portion store 1510 1 := (portion.one (i:=1510) (n:=1) (tailChecks.one (show rest store 1510 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1511 : portion store 1511 1 := (portion.one (i:=1511) (n:=1) (tailChecks.one (show rest store 1511 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1512_0_0 : part store 1512 0 0 145 = true := by decide +kernel
private theorem piece1512_0_145 : part store 1512 0 145 145 = true := by decide +kernel
private theorem piece1512_0_290 : rest store 1512 0 290 = true := by decide +kernel
private theorem frame1512 : portion store 1512 1 := (portion.one (i:=1512) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1512_0_0
(rest.prepend (a:=145) (n:=145) piece1512_0_145
piece1512_0_290))) (by decide +kernel))
private theorem frame1513 : portion store 1513 1 := (portion.one (i:=1513) (n:=1) (tailChecks.one (show rest store 1513 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1514 : portion store 1514 1 := (portion.one (i:=1514) (n:=1) (tailChecks.one (show rest store 1514 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1515 : portion store 1515 1 := (portion.one (i:=1515) (n:=1) (tailChecks.one (show rest store 1515 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1516 : portion store 1516 1 := (portion.one (i:=1516) (n:=1) (tailChecks.one (show rest store 1516 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1517 : portion store 1517 1 := (portion.one (i:=1517) (n:=1) (tailChecks.one (show rest store 1517 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1518 : portion store 1518 1 := (portion.one (i:=1518) (n:=1) (tailChecks.one (show rest store 1518 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1519 : portion store 1519 1 := (portion.one (i:=1519) (n:=1) (tailChecks.one (show rest store 1519 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1520 : portion store 1520 1 := (portion.one (i:=1520) (n:=1) (tailChecks.one (show rest store 1520 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1521_0_0 : part store 1521 0 0 145 = true := by decide +kernel
private theorem piece1521_0_145 : part store 1521 0 145 145 = true := by decide +kernel
private theorem piece1521_0_290 : rest store 1521 0 290 = true := by decide +kernel
private theorem frame1521 : portion store 1521 1 := (portion.one (i:=1521) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1521_0_0
(rest.prepend (a:=145) (n:=145) piece1521_0_145
piece1521_0_290))) (by decide +kernel))
private theorem frame1522 : portion store 1522 1 := (portion.one (i:=1522) (n:=1) (tailChecks.one (show rest store 1522 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1523 : portion store 1523 1 := (portion.one (i:=1523) (n:=1) (tailChecks.one (show rest store 1523 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1524 : portion store 1524 1 := (portion.one (i:=1524) (n:=1) (tailChecks.one (show rest store 1524 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1525 : portion store 1525 1 := (portion.one (i:=1525) (n:=1) (tailChecks.one (show rest store 1525 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1526 : portion store 1526 1 := (portion.one (i:=1526) (n:=1) (tailChecks.one (show rest store 1526 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1527 : portion store 1527 1 := (portion.one (i:=1527) (n:=1) (tailChecks.one (show rest store 1527 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1528_0_0 : part store 1528 0 0 85 = true := by decide +kernel
private theorem piece1528_0_85 : rest store 1528 0 85 = true := by decide +kernel
private theorem frame1528 : portion store 1528 1 := (portion.one (i:=1528) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece1528_0_0
piece1528_0_85)) (by decide +kernel))
private theorem frame1529 : portion store 1529 1 := (portion.one (i:=1529) (n:=1) (tailChecks.one (show rest store 1529 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1530 : portion store 1530 1 := (portion.one (i:=1530) (n:=1) (tailChecks.one (show rest store 1530 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1531 : portion store 1531 1 := (portion.one (i:=1531) (n:=1) (tailChecks.one (show rest store 1531 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1532 : portion store 1532 1 := (portion.one (i:=1532) (n:=1) (tailChecks.one (show rest store 1532 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1533 : portion store 1533 1 := (portion.one (i:=1533) (n:=1) (tailChecks.one (show rest store 1533 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1534 : portion store 1534 1 := (portion.one (i:=1534) (n:=1) (tailChecks.one (show rest store 1534 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1535 : portion store 1535 1 := (portion.one (i:=1535) (n:=1) (tailChecks.one (show rest store 1535 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1536_0_0 : part store 1536 0 0 85 = true := by decide +kernel
private theorem piece1536_0_85 : rest store 1536 0 85 = true := by decide +kernel
private theorem frame1536 : portion store 1536 1 := (portion.one (i:=1536) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece1536_0_0
piece1536_0_85)) (by decide +kernel))
private theorem frame1537 : portion store 1537 1 := (portion.one (i:=1537) (n:=1) (tailChecks.one (show rest store 1537 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1538 : portion store 1538 1 := (portion.one (i:=1538) (n:=1) (tailChecks.one (show rest store 1538 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1539 : portion store 1539 1 := (portion.one (i:=1539) (n:=1) (tailChecks.one (show rest store 1539 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1540 : portion store 1540 1 := (portion.one (i:=1540) (n:=1) (tailChecks.one (show rest store 1540 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1541 : portion store 1541 1 := (portion.one (i:=1541) (n:=1) (tailChecks.one (show rest store 1541 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1542_0_0 : part store 1542 0 0 113 = true := by decide +kernel
private theorem piece1542_0_113 : rest store 1542 0 113 = true := by decide +kernel
private theorem frame1542 : portion store 1542 1 := (portion.one (i:=1542) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=113) piece1542_0_0
piece1542_0_113)) (by decide +kernel))
private theorem frame1543 : portion store 1543 1 := (portion.one (i:=1543) (n:=1) (tailChecks.one (show rest store 1543 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1544 : portion store 1544 1 := (portion.one (i:=1544) (n:=1) (tailChecks.one (show rest store 1544 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1545_0_0 : part store 1545 0 0 150 = true := by decide +kernel
private theorem piece1545_0_150 : rest store 1545 0 150 = true := by decide +kernel
private theorem frame1545 : portion store 1545 1 := (portion.one (i:=1545) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1545_0_0
piece1545_0_150)) (by decide +kernel))
private theorem piece1546_0_0 : part store 1546 0 0 132 = true := by decide +kernel
private theorem piece1546_0_132 : part store 1546 0 132 132 = true := by decide +kernel
private theorem piece1546_0_264 : rest store 1546 0 264 = true := by decide +kernel
private theorem frame1546 : portion store 1546 1 := (portion.one (i:=1546) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece1546_0_0
(rest.prepend (a:=132) (n:=132) piece1546_0_132
piece1546_0_264))) (by decide +kernel))
private theorem piece1547_0_0 : part store 1547 0 0 142 = true := by decide +kernel
private theorem piece1547_0_142 : part store 1547 0 142 142 = true := by decide +kernel
private theorem piece1547_0_284 : part store 1547 0 284 142 = true := by decide +kernel
private theorem piece1547_0_426 : rest store 1547 0 426 = true := by decide +kernel
private theorem frame1547 : portion store 1547 1 := (portion.one (i:=1547) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1547_0_0
(rest.prepend (a:=142) (n:=142) piece1547_0_142
(rest.prepend (a:=284) (n:=142) piece1547_0_284
piece1547_0_426)))) (by decide +kernel))
private theorem frame1548 : portion store 1548 1 := (portion.one (i:=1548) (n:=1) (tailChecks.one (show rest store 1548 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1549 : portion store 1549 1 := (portion.one (i:=1549) (n:=1) (tailChecks.one (show rest store 1549 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1550_0_0 : rest store 1550 0 0 = true := by decide +kernel
private theorem piece1550_1_0 : rest store 1550 1 0 = true := by decide +kernel
private theorem frame1550 : portion store 1550 1 := (portion.one (i:=1550) (n:=2) (tailChecks.join
(tailChecks.one piece1550_0_0)
(tailChecks.one piece1550_1_0)) (by decide +kernel))
theorem part18 : portion store 1388 163 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1388
frame1389)
(portion.join
frame1390
(portion.join
frame1391
frame1392)))
(portion.join
(portion.join
frame1393
frame1394)
(portion.join
frame1395
(portion.join
frame1396
frame1397))))
(portion.join
(portion.join
(portion.join
frame1398
frame1399)
(portion.join
frame1400
(portion.join
frame1401
frame1402)))
(portion.join
(portion.join
frame1403
frame1404)
(portion.join
frame1405
(portion.join
frame1406
frame1407)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1408
frame1409)
(portion.join
frame1410
(portion.join
frame1411
frame1412)))
(portion.join
(portion.join
frame1413
frame1414)
(portion.join
frame1415
(portion.join
frame1416
frame1417))))
(portion.join
(portion.join
(portion.join
frame1418
frame1419)
(portion.join
frame1420
(portion.join
frame1421
frame1422)))
(portion.join
(portion.join
frame1423
frame1424)
(portion.join
frame1425
(portion.join
frame1426
frame1427))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1428
frame1429)
(portion.join
frame1430
(portion.join
frame1431
frame1432)))
(portion.join
(portion.join
frame1433
frame1434)
(portion.join
frame1435
(portion.join
frame1436
frame1437))))
(portion.join
(portion.join
(portion.join
frame1438
frame1439)
(portion.join
frame1440
(portion.join
frame1441
frame1442)))
(portion.join
(portion.join
frame1443
frame1444)
(portion.join
frame1445
(portion.join
frame1446
frame1447)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1448
frame1449)
(portion.join
frame1450
(portion.join
frame1451
frame1452)))
(portion.join
(portion.join
frame1453
frame1454)
(portion.join
frame1455
(portion.join
frame1456
frame1457))))
(portion.join
(portion.join
(portion.join
frame1458
frame1459)
(portion.join
frame1460
(portion.join
frame1461
frame1462)))
(portion.join
(portion.join
frame1463
(portion.join
frame1464
frame1465))
(portion.join
frame1466
(portion.join
frame1467
frame1468)))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1469
frame1470)
(portion.join
frame1471
(portion.join
frame1472
frame1473)))
(portion.join
(portion.join
frame1474
frame1475)
(portion.join
frame1476
(portion.join
frame1477
frame1478))))
(portion.join
(portion.join
(portion.join
frame1479
frame1480)
(portion.join
frame1481
(portion.join
frame1482
frame1483)))
(portion.join
(portion.join
frame1484
frame1485)
(portion.join
frame1486
(portion.join
frame1487
frame1488)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1489
frame1490)
(portion.join
frame1491
(portion.join
frame1492
frame1493)))
(portion.join
(portion.join
frame1494
frame1495)
(portion.join
frame1496
(portion.join
frame1497
frame1498))))
(portion.join
(portion.join
(portion.join
frame1499
frame1500)
(portion.join
frame1501
(portion.join
frame1502
frame1503)))
(portion.join
(portion.join
frame1504
(portion.join
frame1505
frame1506))
(portion.join
frame1507
(portion.join
frame1508
frame1509))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1510
frame1511)
(portion.join
frame1512
(portion.join
frame1513
frame1514)))
(portion.join
(portion.join
frame1515
frame1516)
(portion.join
frame1517
(portion.join
frame1518
frame1519))))
(portion.join
(portion.join
(portion.join
frame1520
frame1521)
(portion.join
frame1522
(portion.join
frame1523
frame1524)))
(portion.join
(portion.join
frame1525
frame1526)
(portion.join
frame1527
(portion.join
frame1528
frame1529)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1530
frame1531)
(portion.join
frame1532
(portion.join
frame1533
frame1534)))
(portion.join
(portion.join
frame1535
frame1536)
(portion.join
frame1537
(portion.join
frame1538
frame1539))))
(portion.join
(portion.join
(portion.join
frame1540
frame1541)
(portion.join
frame1542
(portion.join
frame1543
frame1544)))
(portion.join
(portion.join
frame1545
(portion.join
frame1546
frame1547))
(portion.join
frame1548
(portion.join
frame1549
frame1550))))))))
end SquareFreeLists.QueryBatch
