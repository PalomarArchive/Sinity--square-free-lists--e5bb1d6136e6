module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem frame1551 : portion store 1551 1 := (portion.one (i:=1551) (n:=1) (tailChecks.one (show rest store 1551 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1552_0_0 : part store 1552 0 0 132 = true := by decide +kernel
private theorem piece1552_0_132 : part store 1552 0 132 132 = true := by decide +kernel
private theorem piece1552_0_264 : rest store 1552 0 264 = true := by decide +kernel
private theorem frame1552 : portion store 1552 1 := (portion.one (i:=1552) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece1552_0_0
(rest.prepend (a:=132) (n:=132) piece1552_0_132
piece1552_0_264))) (by decide +kernel))
private theorem piece1553_0_0 : part store 1553 0 0 142 = true := by decide +kernel
private theorem piece1553_0_142 : part store 1553 0 142 142 = true := by decide +kernel
private theorem piece1553_0_284 : part store 1553 0 284 142 = true := by decide +kernel
private theorem piece1553_0_426 : rest store 1553 0 426 = true := by decide +kernel
private theorem frame1553 : portion store 1553 1 := (portion.one (i:=1553) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1553_0_0
(rest.prepend (a:=142) (n:=142) piece1553_0_142
(rest.prepend (a:=284) (n:=142) piece1553_0_284
piece1553_0_426)))) (by decide +kernel))
private theorem frame1554 : portion store 1554 1 := (portion.one (i:=1554) (n:=1) (tailChecks.one (show rest store 1554 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1555 : portion store 1555 1 := (portion.one (i:=1555) (n:=1) (tailChecks.one (show rest store 1555 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1556 : portion store 1556 1 := (portion.one (i:=1556) (n:=1) (tailChecks.one (show rest store 1556 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1557_0_0 : part store 1557 0 0 144 = true := by decide +kernel
private theorem piece1557_0_144 : part store 1557 0 144 145 = true := by decide +kernel
private theorem piece1557_0_289 : rest store 1557 0 289 = true := by decide +kernel
private theorem frame1557 : portion store 1557 1 := (portion.one (i:=1557) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece1557_0_0
(rest.prepend (a:=144) (n:=145) piece1557_0_144
piece1557_0_289))) (by decide +kernel))
private theorem piece1558_0_0 : part store 1558 0 0 144 = true := by decide +kernel
private theorem piece1558_0_144 : part store 1558 0 144 145 = true := by decide +kernel
private theorem piece1558_0_289 : rest store 1558 0 289 = true := by decide +kernel
private theorem frame1558 : portion store 1558 1 := (portion.one (i:=1558) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece1558_0_0
(rest.prepend (a:=144) (n:=145) piece1558_0_144
piece1558_0_289))) (by decide +kernel))
private theorem piece1559_0_0 : part store 1559 0 0 142 = true := by decide +kernel
private theorem piece1559_0_142 : part store 1559 0 142 142 = true := by decide +kernel
private theorem piece1559_0_284 : part store 1559 0 284 142 = true := by decide +kernel
private theorem piece1559_0_426 : rest store 1559 0 426 = true := by decide +kernel
private theorem frame1559 : portion store 1559 1 := (portion.one (i:=1559) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1559_0_0
(rest.prepend (a:=142) (n:=142) piece1559_0_142
(rest.prepend (a:=284) (n:=142) piece1559_0_284
piece1559_0_426)))) (by decide +kernel))
private theorem frame1560 : portion store 1560 1 := (portion.one (i:=1560) (n:=1) (tailChecks.one (show rest store 1560 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1561 : portion store 1561 1 := (portion.one (i:=1561) (n:=1) (tailChecks.one (show rest store 1561 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1562_0_0 : rest store 1562 0 0 = true := by decide +kernel
private theorem piece1562_1_0 : rest store 1562 1 0 = true := by decide +kernel
private theorem piece1562_2_0 : rest store 1562 2 0 = true := by decide +kernel
private theorem frame1562 : portion store 1562 1 := (portion.one (i:=1562) (n:=3) (tailChecks.join
(tailChecks.one piece1562_0_0)
(tailChecks.join
(tailChecks.one piece1562_1_0)
(tailChecks.one piece1562_2_0))) (by decide +kernel))
private theorem piece1563_0_0 : part store 1563 0 0 144 = true := by decide +kernel
private theorem piece1563_0_144 : part store 1563 0 144 145 = true := by decide +kernel
private theorem piece1563_0_289 : rest store 1563 0 289 = true := by decide +kernel
private theorem frame1563 : portion store 1563 1 := (portion.one (i:=1563) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece1563_0_0
(rest.prepend (a:=144) (n:=145) piece1563_0_144
piece1563_0_289))) (by decide +kernel))
private theorem piece1564_0_0 : part store 1564 0 0 142 = true := by decide +kernel
private theorem piece1564_0_142 : part store 1564 0 142 142 = true := by decide +kernel
private theorem piece1564_0_284 : part store 1564 0 284 142 = true := by decide +kernel
private theorem piece1564_0_426 : rest store 1564 0 426 = true := by decide +kernel
private theorem frame1564 : portion store 1564 1 := (portion.one (i:=1564) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1564_0_0
(rest.prepend (a:=142) (n:=142) piece1564_0_142
(rest.prepend (a:=284) (n:=142) piece1564_0_284
piece1564_0_426)))) (by decide +kernel))
private theorem piece1565_0_0 : part store 1565 0 0 150 = true := by decide +kernel
private theorem piece1565_0_150 : rest store 1565 0 150 = true := by decide +kernel
private theorem frame1565 : portion store 1565 1 := (portion.one (i:=1565) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1565_0_0
piece1565_0_150)) (by decide +kernel))
private theorem frame1566 : portion store 1566 1 := (portion.one (i:=1566) (n:=1) (tailChecks.one (show rest store 1566 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1567 : portion store 1567 1 := (portion.one (i:=1567) (n:=1) (tailChecks.one (show rest store 1567 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1568 : portion store 1568 1 := (portion.one (i:=1568) (n:=1) (tailChecks.one (show rest store 1568 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1569 : portion store 1569 1 := (portion.one (i:=1569) (n:=1) (tailChecks.one (show rest store 1569 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1570_0_0 : part store 1570 0 0 141 = true := by decide +kernel
private theorem piece1570_0_141 : part store 1570 0 141 141 = true := by decide +kernel
private theorem piece1570_0_282 : rest store 1570 0 282 = true := by decide +kernel
private theorem frame1570 : portion store 1570 1 := (portion.one (i:=1570) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1570_0_0
(rest.prepend (a:=141) (n:=141) piece1570_0_141
piece1570_0_282))) (by decide +kernel))
private theorem piece1571_0_0 : part store 1571 0 0 146 = true := by decide +kernel
private theorem piece1571_0_146 : rest store 1571 0 146 = true := by decide +kernel
private theorem frame1571 : portion store 1571 1 := (portion.one (i:=1571) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=146) piece1571_0_0
piece1571_0_146)) (by decide +kernel))
private theorem piece1572_0_0 : part store 1572 0 0 136 = true := by decide +kernel
private theorem piece1572_0_136 : part store 1572 0 136 137 = true := by decide +kernel
private theorem piece1572_0_273 : part store 1572 0 273 136 = true := by decide +kernel
private theorem piece1572_0_409 : rest store 1572 0 409 = true := by decide +kernel
private theorem frame1572 : portion store 1572 1 := (portion.one (i:=1572) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=136) piece1572_0_0
(rest.prepend (a:=136) (n:=137) piece1572_0_136
(rest.prepend (a:=273) (n:=136) piece1572_0_273
piece1572_0_409)))) (by decide +kernel))
private theorem piece1573_0_0 : part store 1573 0 0 118 = true := by decide +kernel
private theorem piece1573_0_118 : rest store 1573 0 118 = true := by decide +kernel
private theorem frame1573 : portion store 1573 1 := (portion.one (i:=1573) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=118) piece1573_0_0
piece1573_0_118)) (by decide +kernel))
private theorem piece1574_0_0 : part store 1574 0 0 117 = true := by decide +kernel
private theorem piece1574_0_117 : rest store 1574 0 117 = true := by decide +kernel
private theorem frame1574 : portion store 1574 1 := (portion.one (i:=1574) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=117) piece1574_0_0
piece1574_0_117)) (by decide +kernel))
private theorem piece1575_0_0 : part store 1575 0 0 150 = true := by decide +kernel
private theorem piece1575_0_150 : rest store 1575 0 150 = true := by decide +kernel
private theorem frame1575 : portion store 1575 1 := (portion.one (i:=1575) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1575_0_0
piece1575_0_150)) (by decide +kernel))
private theorem piece1576_0_0 : part store 1576 0 0 142 = true := by decide +kernel
private theorem piece1576_0_142 : part store 1576 0 142 142 = true := by decide +kernel
private theorem piece1576_0_284 : part store 1576 0 284 142 = true := by decide +kernel
private theorem piece1576_0_426 : rest store 1576 0 426 = true := by decide +kernel
private theorem frame1576 : portion store 1576 1 := (portion.one (i:=1576) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1576_0_0
(rest.prepend (a:=142) (n:=142) piece1576_0_142
(rest.prepend (a:=284) (n:=142) piece1576_0_284
piece1576_0_426)))) (by decide +kernel))
private theorem frame1577 : portion store 1577 1 := (portion.one (i:=1577) (n:=1) (tailChecks.one (show rest store 1577 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1578 : portion store 1578 1 := (portion.one (i:=1578) (n:=1) (tailChecks.one (show rest store 1578 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1579 : portion store 1579 1 := (portion.one (i:=1579) (n:=1) (tailChecks.one (show rest store 1579 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1580_0_0 : part store 1580 0 0 144 = true := by decide +kernel
private theorem piece1580_0_144 : part store 1580 0 144 145 = true := by decide +kernel
private theorem piece1580_0_289 : rest store 1580 0 289 = true := by decide +kernel
private theorem frame1580 : portion store 1580 1 := (portion.one (i:=1580) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece1580_0_0
(rest.prepend (a:=144) (n:=145) piece1580_0_144
piece1580_0_289))) (by decide +kernel))
private theorem piece1581_0_0 : part store 1581 0 0 142 = true := by decide +kernel
private theorem piece1581_0_142 : part store 1581 0 142 142 = true := by decide +kernel
private theorem piece1581_0_284 : part store 1581 0 284 142 = true := by decide +kernel
private theorem piece1581_0_426 : rest store 1581 0 426 = true := by decide +kernel
private theorem frame1581 : portion store 1581 1 := (portion.one (i:=1581) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1581_0_0
(rest.prepend (a:=142) (n:=142) piece1581_0_142
(rest.prepend (a:=284) (n:=142) piece1581_0_284
piece1581_0_426)))) (by decide +kernel))
private theorem piece1582_0_0 : part store 1582 0 0 150 = true := by decide +kernel
private theorem piece1582_0_150 : rest store 1582 0 150 = true := by decide +kernel
private theorem frame1582 : portion store 1582 1 := (portion.one (i:=1582) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1582_0_0
piece1582_0_150)) (by decide +kernel))
private theorem frame1583 : portion store 1583 1 := (portion.one (i:=1583) (n:=1) (tailChecks.one (show rest store 1583 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1584 : portion store 1584 1 := (portion.one (i:=1584) (n:=1) (tailChecks.one (show rest store 1584 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1585 : portion store 1585 1 := (portion.one (i:=1585) (n:=1) (tailChecks.one (show rest store 1585 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1586 : portion store 1586 1 := (portion.one (i:=1586) (n:=1) (tailChecks.one (show rest store 1586 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1587 : portion store 1587 1 := (portion.one (i:=1587) (n:=1) (tailChecks.one (show rest store 1587 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1588_0_0 : part store 1588 0 0 150 = true := by decide +kernel
private theorem piece1588_0_150 : rest store 1588 0 150 = true := by decide +kernel
private theorem frame1588 : portion store 1588 1 := (portion.one (i:=1588) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1588_0_0
piece1588_0_150)) (by decide +kernel))
private theorem piece1589_0_0 : part store 1589 0 0 142 = true := by decide +kernel
private theorem piece1589_0_142 : part store 1589 0 142 142 = true := by decide +kernel
private theorem piece1589_0_284 : part store 1589 0 284 142 = true := by decide +kernel
private theorem piece1589_0_426 : rest store 1589 0 426 = true := by decide +kernel
private theorem frame1589 : portion store 1589 1 := (portion.one (i:=1589) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1589_0_0
(rest.prepend (a:=142) (n:=142) piece1589_0_142
(rest.prepend (a:=284) (n:=142) piece1589_0_284
piece1589_0_426)))) (by decide +kernel))
private theorem piece1590_0_0 : part store 1590 0 0 144 = true := by decide +kernel
private theorem piece1590_0_144 : part store 1590 0 144 145 = true := by decide +kernel
private theorem piece1590_0_289 : rest store 1590 0 289 = true := by decide +kernel
private theorem frame1590 : portion store 1590 1 := (portion.one (i:=1590) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece1590_0_0
(rest.prepend (a:=144) (n:=145) piece1590_0_144
piece1590_0_289))) (by decide +kernel))
private theorem piece1591_0_0 : part store 1591 0 0 142 = true := by decide +kernel
private theorem piece1591_0_142 : part store 1591 0 142 142 = true := by decide +kernel
private theorem piece1591_0_284 : part store 1591 0 284 142 = true := by decide +kernel
private theorem piece1591_0_426 : rest store 1591 0 426 = true := by decide +kernel
private theorem frame1591 : portion store 1591 1 := (portion.one (i:=1591) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1591_0_0
(rest.prepend (a:=142) (n:=142) piece1591_0_142
(rest.prepend (a:=284) (n:=142) piece1591_0_284
piece1591_0_426)))) (by decide +kernel))
private theorem frame1592 : portion store 1592 1 := (portion.one (i:=1592) (n:=1) (tailChecks.one (show rest store 1592 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1593 : portion store 1593 1 := (portion.one (i:=1593) (n:=1) (tailChecks.one (show rest store 1593 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1594_0_0 : rest store 1594 0 0 = true := by decide +kernel
private theorem piece1594_1_0 : rest store 1594 1 0 = true := by decide +kernel
private theorem frame1594 : portion store 1594 1 := (portion.one (i:=1594) (n:=2) (tailChecks.join
(tailChecks.one piece1594_0_0)
(tailChecks.one piece1594_1_0)) (by decide +kernel))
private theorem piece1595_0_0 : part store 1595 0 0 152 = true := by decide +kernel
private theorem piece1595_0_152 : rest store 1595 0 152 = true := by decide +kernel
private theorem frame1595 : portion store 1595 1 := (portion.one (i:=1595) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece1595_0_0
piece1595_0_152)) (by decide +kernel))
private theorem frame1596 : portion store 1596 1 := (portion.one (i:=1596) (n:=1) (tailChecks.one (show rest store 1596 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1597 : portion store 1597 1 := (portion.one (i:=1597) (n:=1) (tailChecks.one (show rest store 1597 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1598 : portion store 1598 1 := (portion.one (i:=1598) (n:=1) (tailChecks.one (show rest store 1598 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1599_0_0 : part store 1599 0 0 139 = true := by decide +kernel
private theorem piece1599_0_139 : part store 1599 0 139 139 = true := by decide +kernel
private theorem piece1599_0_278 : part store 1599 0 278 139 = true := by decide +kernel
private theorem piece1599_0_417 : rest store 1599 0 417 = true := by decide +kernel
private theorem frame1599 : portion store 1599 1 := (portion.one (i:=1599) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=139) piece1599_0_0
(rest.prepend (a:=139) (n:=139) piece1599_0_139
(rest.prepend (a:=278) (n:=139) piece1599_0_278
piece1599_0_417)))) (by decide +kernel))
private theorem piece1600_0_0 : part store 1600 0 0 111 = true := by decide +kernel
private theorem piece1600_0_111 : rest store 1600 0 111 = true := by decide +kernel
private theorem frame1600 : portion store 1600 1 := (portion.one (i:=1600) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=111) piece1600_0_0
piece1600_0_111)) (by decide +kernel))
private theorem frame1601 : portion store 1601 1 := (portion.one (i:=1601) (n:=1) (tailChecks.one (show rest store 1601 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1602 : portion store 1602 1 := (portion.one (i:=1602) (n:=1) (tailChecks.one (show rest store 1602 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1603 : portion store 1603 1 := (portion.one (i:=1603) (n:=1) (tailChecks.one (show rest store 1603 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1604_0_0 : part store 1604 0 0 144 = true := by decide +kernel
private theorem piece1604_0_144 : part store 1604 0 144 145 = true := by decide +kernel
private theorem piece1604_0_289 : rest store 1604 0 289 = true := by decide +kernel
private theorem frame1604 : portion store 1604 1 := (portion.one (i:=1604) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece1604_0_0
(rest.prepend (a:=144) (n:=145) piece1604_0_144
piece1604_0_289))) (by decide +kernel))
private theorem piece1605_0_0 : part store 1605 0 0 142 = true := by decide +kernel
private theorem piece1605_0_142 : part store 1605 0 142 142 = true := by decide +kernel
private theorem piece1605_0_284 : part store 1605 0 284 142 = true := by decide +kernel
private theorem piece1605_0_426 : rest store 1605 0 426 = true := by decide +kernel
private theorem frame1605 : portion store 1605 1 := (portion.one (i:=1605) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1605_0_0
(rest.prepend (a:=142) (n:=142) piece1605_0_142
(rest.prepend (a:=284) (n:=142) piece1605_0_284
piece1605_0_426)))) (by decide +kernel))
private theorem piece1606_0_0 : part store 1606 0 0 123 = true := by decide +kernel
private theorem piece1606_0_123 : rest store 1606 0 123 = true := by decide +kernel
private theorem frame1606 : portion store 1606 1 := (portion.one (i:=1606) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=123) piece1606_0_0
piece1606_0_123)) (by decide +kernel))
private theorem frame1607 : portion store 1607 1 := (portion.one (i:=1607) (n:=1) (tailChecks.one (show rest store 1607 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1608 : portion store 1608 1 := (portion.one (i:=1608) (n:=1) (tailChecks.one (show rest store 1608 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1609 : portion store 1609 1 := (portion.one (i:=1609) (n:=1) (tailChecks.one (show rest store 1609 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1610 : portion store 1610 1 := (portion.one (i:=1610) (n:=1) (tailChecks.one (show rest store 1610 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1611_0_0 : part store 1611 0 0 141 = true := by decide +kernel
private theorem piece1611_0_141 : part store 1611 0 141 141 = true := by decide +kernel
private theorem piece1611_0_282 : rest store 1611 0 282 = true := by decide +kernel
private theorem frame1611 : portion store 1611 1 := (portion.one (i:=1611) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1611_0_0
(rest.prepend (a:=141) (n:=141) piece1611_0_141
piece1611_0_282))) (by decide +kernel))
private theorem piece1612_0_0 : part store 1612 0 0 144 = true := by decide +kernel
private theorem piece1612_0_144 : part store 1612 0 144 145 = true := by decide +kernel
private theorem piece1612_0_289 : rest store 1612 0 289 = true := by decide +kernel
private theorem frame1612 : portion store 1612 1 := (portion.one (i:=1612) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece1612_0_0
(rest.prepend (a:=144) (n:=145) piece1612_0_144
piece1612_0_289))) (by decide +kernel))
private theorem piece1613_0_0 : part store 1613 0 0 142 = true := by decide +kernel
private theorem piece1613_0_142 : part store 1613 0 142 142 = true := by decide +kernel
private theorem piece1613_0_284 : part store 1613 0 284 142 = true := by decide +kernel
private theorem piece1613_0_426 : rest store 1613 0 426 = true := by decide +kernel
private theorem frame1613 : portion store 1613 1 := (portion.one (i:=1613) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1613_0_0
(rest.prepend (a:=142) (n:=142) piece1613_0_142
(rest.prepend (a:=284) (n:=142) piece1613_0_284
piece1613_0_426)))) (by decide +kernel))
private theorem frame1614 : portion store 1614 1 := (portion.one (i:=1614) (n:=1) (tailChecks.one (show rest store 1614 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1615 : portion store 1615 1 := (portion.one (i:=1615) (n:=1) (tailChecks.one (show rest store 1615 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1616 : portion store 1616 1 := (portion.one (i:=1616) (n:=1) (tailChecks.one (show rest store 1616 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1617_0_0 : part store 1617 0 0 117 = true := by decide +kernel
private theorem piece1617_0_117 : rest store 1617 0 117 = true := by decide +kernel
private theorem frame1617 : portion store 1617 1 := (portion.one (i:=1617) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=117) piece1617_0_0
piece1617_0_117)) (by decide +kernel))
private theorem piece1618_0_0 : part store 1618 0 0 142 = true := by decide +kernel
private theorem piece1618_0_142 : part store 1618 0 142 142 = true := by decide +kernel
private theorem piece1618_0_284 : part store 1618 0 284 142 = true := by decide +kernel
private theorem piece1618_0_426 : rest store 1618 0 426 = true := by decide +kernel
private theorem frame1618 : portion store 1618 1 := (portion.one (i:=1618) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1618_0_0
(rest.prepend (a:=142) (n:=142) piece1618_0_142
(rest.prepend (a:=284) (n:=142) piece1618_0_284
piece1618_0_426)))) (by decide +kernel))
private theorem piece1619_0_0 : part store 1619 0 0 85 = true := by decide +kernel
private theorem piece1619_0_85 : rest store 1619 0 85 = true := by decide +kernel
private theorem frame1619 : portion store 1619 1 := (portion.one (i:=1619) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece1619_0_0
piece1619_0_85)) (by decide +kernel))
private theorem frame1620 : portion store 1620 1 := (portion.one (i:=1620) (n:=1) (tailChecks.one (show rest store 1620 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1621 : portion store 1621 1 := (portion.one (i:=1621) (n:=1) (tailChecks.one (show rest store 1621 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1622_0_0 : part store 1622 0 0 142 = true := by decide +kernel
private theorem piece1622_0_142 : part store 1622 0 142 142 = true := by decide +kernel
private theorem piece1622_0_284 : part store 1622 0 284 142 = true := by decide +kernel
private theorem piece1622_0_426 : rest store 1622 0 426 = true := by decide +kernel
private theorem frame1622 : portion store 1622 1 := (portion.one (i:=1622) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1622_0_0
(rest.prepend (a:=142) (n:=142) piece1622_0_142
(rest.prepend (a:=284) (n:=142) piece1622_0_284
piece1622_0_426)))) (by decide +kernel))
private theorem piece1623_0_0 : part store 1623 0 0 152 = true := by decide +kernel
private theorem piece1623_0_152 : rest store 1623 0 152 = true := by decide +kernel
private theorem frame1623 : portion store 1623 1 := (portion.one (i:=1623) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece1623_0_0
piece1623_0_152)) (by decide +kernel))
private theorem frame1624 : portion store 1624 1 := (portion.one (i:=1624) (n:=1) (tailChecks.one (show rest store 1624 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1625 : portion store 1625 1 := (portion.one (i:=1625) (n:=1) (tailChecks.one (show rest store 1625 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1626 : portion store 1626 1 := (portion.one (i:=1626) (n:=1) (tailChecks.one (show rest store 1626 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1627_0_0 : part store 1627 0 0 140 = true := by decide +kernel
private theorem piece1627_0_140 : part store 1627 0 140 141 = true := by decide +kernel
private theorem piece1627_0_281 : rest store 1627 0 281 = true := by decide +kernel
private theorem frame1627 : portion store 1627 1 := (portion.one (i:=1627) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece1627_0_0
(rest.prepend (a:=140) (n:=141) piece1627_0_140
piece1627_0_281))) (by decide +kernel))
private theorem piece1628_0_0 : part store 1628 0 0 139 = true := by decide +kernel
private theorem piece1628_0_139 : part store 1628 0 139 139 = true := by decide +kernel
private theorem piece1628_0_278 : part store 1628 0 278 139 = true := by decide +kernel
private theorem piece1628_0_417 : rest store 1628 0 417 = true := by decide +kernel
private theorem frame1628 : portion store 1628 1 := (portion.one (i:=1628) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=139) piece1628_0_0
(rest.prepend (a:=139) (n:=139) piece1628_0_139
(rest.prepend (a:=278) (n:=139) piece1628_0_278
piece1628_0_417)))) (by decide +kernel))
private theorem piece1629_0_0 : part store 1629 0 0 146 = true := by decide +kernel
private theorem piece1629_0_146 : rest store 1629 0 146 = true := by decide +kernel
private theorem frame1629 : portion store 1629 1 := (portion.one (i:=1629) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=146) piece1629_0_0
piece1629_0_146)) (by decide +kernel))
private theorem frame1630 : portion store 1630 1 := (portion.one (i:=1630) (n:=1) (tailChecks.one (show rest store 1630 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1631 : portion store 1631 1 := (portion.one (i:=1631) (n:=1) (tailChecks.one (show rest store 1631 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1632 : portion store 1632 1 := (portion.one (i:=1632) (n:=1) (tailChecks.one (show rest store 1632 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1633_0_0 : part store 1633 0 0 141 = true := by decide +kernel
private theorem piece1633_0_141 : part store 1633 0 141 141 = true := by decide +kernel
private theorem piece1633_0_282 : rest store 1633 0 282 = true := by decide +kernel
private theorem frame1633 : portion store 1633 1 := (portion.one (i:=1633) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1633_0_0
(rest.prepend (a:=141) (n:=141) piece1633_0_141
piece1633_0_282))) (by decide +kernel))
private theorem piece1634_0_0 : part store 1634 0 0 150 = true := by decide +kernel
private theorem piece1634_0_150 : rest store 1634 0 150 = true := by decide +kernel
private theorem frame1634 : portion store 1634 1 := (portion.one (i:=1634) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1634_0_0
piece1634_0_150)) (by decide +kernel))
private theorem frame1635 : portion store 1635 1 := (portion.one (i:=1635) (n:=1) (tailChecks.one (show rest store 1635 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1636 : portion store 1636 1 := (portion.one (i:=1636) (n:=1) (tailChecks.one (show rest store 1636 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1637 : portion store 1637 1 := (portion.one (i:=1637) (n:=1) (tailChecks.one (show rest store 1637 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1638_0_0 : part store 1638 0 0 85 = true := by decide +kernel
private theorem piece1638_0_85 : rest store 1638 0 85 = true := by decide +kernel
private theorem frame1638 : portion store 1638 1 := (portion.one (i:=1638) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece1638_0_0
piece1638_0_85)) (by decide +kernel))
private theorem frame1639 : portion store 1639 1 := (portion.one (i:=1639) (n:=1) (tailChecks.one (show rest store 1639 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1640 : portion store 1640 1 := (portion.one (i:=1640) (n:=1) (tailChecks.one (show rest store 1640 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1641 : portion store 1641 1 := (portion.one (i:=1641) (n:=1) (tailChecks.one (show rest store 1641 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1642 : portion store 1642 1 := (portion.one (i:=1642) (n:=1) (tailChecks.one (show rest store 1642 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1643 : portion store 1643 1 := (portion.one (i:=1643) (n:=1) (tailChecks.one (show rest store 1643 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1644 : portion store 1644 1 := (portion.one (i:=1644) (n:=1) (tailChecks.one (show rest store 1644 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1645 : portion store 1645 1 := (portion.one (i:=1645) (n:=1) (tailChecks.one (show rest store 1645 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1646 : portion store 1646 1 := (portion.one (i:=1646) (n:=1) (tailChecks.one (show rest store 1646 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1647 : portion store 1647 1 := (portion.one (i:=1647) (n:=1) (tailChecks.one (show rest store 1647 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1648 : portion store 1648 1 := (portion.one (i:=1648) (n:=1) (tailChecks.one (show rest store 1648 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1649_0_0 : part store 1649 0 0 144 = true := by decide +kernel
private theorem piece1649_0_144 : part store 1649 0 144 145 = true := by decide +kernel
private theorem piece1649_0_289 : rest store 1649 0 289 = true := by decide +kernel
private theorem frame1649 : portion store 1649 1 := (portion.one (i:=1649) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece1649_0_0
(rest.prepend (a:=144) (n:=145) piece1649_0_144
piece1649_0_289))) (by decide +kernel))
private theorem piece1650_0_0 : part store 1650 0 0 142 = true := by decide +kernel
private theorem piece1650_0_142 : part store 1650 0 142 142 = true := by decide +kernel
private theorem piece1650_0_284 : part store 1650 0 284 142 = true := by decide +kernel
private theorem piece1650_0_426 : rest store 1650 0 426 = true := by decide +kernel
private theorem frame1650 : portion store 1650 1 := (portion.one (i:=1650) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1650_0_0
(rest.prepend (a:=142) (n:=142) piece1650_0_142
(rest.prepend (a:=284) (n:=142) piece1650_0_284
piece1650_0_426)))) (by decide +kernel))
private theorem piece1651_0_0 : part store 1651 0 0 152 = true := by decide +kernel
private theorem piece1651_0_152 : rest store 1651 0 152 = true := by decide +kernel
private theorem frame1651 : portion store 1651 1 := (portion.one (i:=1651) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece1651_0_0
piece1651_0_152)) (by decide +kernel))
private theorem frame1652 : portion store 1652 1 := (portion.one (i:=1652) (n:=1) (tailChecks.one (show rest store 1652 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1653 : portion store 1653 1 := (portion.one (i:=1653) (n:=1) (tailChecks.one (show rest store 1653 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1654 : portion store 1654 1 := (portion.one (i:=1654) (n:=1) (tailChecks.one (show rest store 1654 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1655 : portion store 1655 1 := (portion.one (i:=1655) (n:=1) (tailChecks.one (show rest store 1655 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1656_0_0 : part store 1656 0 0 85 = true := by decide +kernel
private theorem piece1656_0_85 : rest store 1656 0 85 = true := by decide +kernel
private theorem frame1656 : portion store 1656 1 := (portion.one (i:=1656) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece1656_0_0
piece1656_0_85)) (by decide +kernel))
private theorem frame1657 : portion store 1657 1 := (portion.one (i:=1657) (n:=1) (tailChecks.one (show rest store 1657 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1658 : portion store 1658 1 := (portion.one (i:=1658) (n:=1) (tailChecks.one (show rest store 1658 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1659 : portion store 1659 1 := (portion.one (i:=1659) (n:=1) (tailChecks.one (show rest store 1659 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1660 : portion store 1660 1 := (portion.one (i:=1660) (n:=1) (tailChecks.one (show rest store 1660 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1661 : portion store 1661 1 := (portion.one (i:=1661) (n:=1) (tailChecks.one (show rest store 1661 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1662_0_0 : part store 1662 0 0 144 = true := by decide +kernel
private theorem piece1662_0_144 : part store 1662 0 144 145 = true := by decide +kernel
private theorem piece1662_0_289 : rest store 1662 0 289 = true := by decide +kernel
private theorem frame1662 : portion store 1662 1 := (portion.one (i:=1662) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece1662_0_0
(rest.prepend (a:=144) (n:=145) piece1662_0_144
piece1662_0_289))) (by decide +kernel))
private theorem piece1663_0_0 : part store 1663 0 0 142 = true := by decide +kernel
private theorem piece1663_0_142 : part store 1663 0 142 142 = true := by decide +kernel
private theorem piece1663_0_284 : part store 1663 0 284 142 = true := by decide +kernel
private theorem piece1663_0_426 : rest store 1663 0 426 = true := by decide +kernel
private theorem frame1663 : portion store 1663 1 := (portion.one (i:=1663) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1663_0_0
(rest.prepend (a:=142) (n:=142) piece1663_0_142
(rest.prepend (a:=284) (n:=142) piece1663_0_284
piece1663_0_426)))) (by decide +kernel))
private theorem frame1664 : portion store 1664 1 := (portion.one (i:=1664) (n:=1) (tailChecks.one (show rest store 1664 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1665 : portion store 1665 1 := (portion.one (i:=1665) (n:=1) (tailChecks.one (show rest store 1665 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1666 : portion store 1666 1 := (portion.one (i:=1666) (n:=1) (tailChecks.one (show rest store 1666 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1667_0_0 : part store 1667 0 0 132 = true := by decide +kernel
private theorem piece1667_0_132 : part store 1667 0 132 132 = true := by decide +kernel
private theorem piece1667_0_264 : rest store 1667 0 264 = true := by decide +kernel
private theorem frame1667 : portion store 1667 1 := (portion.one (i:=1667) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece1667_0_0
(rest.prepend (a:=132) (n:=132) piece1667_0_132
piece1667_0_264))) (by decide +kernel))
private theorem piece1668_0_0 : part store 1668 0 0 142 = true := by decide +kernel
private theorem piece1668_0_142 : part store 1668 0 142 142 = true := by decide +kernel
private theorem piece1668_0_284 : part store 1668 0 284 142 = true := by decide +kernel
private theorem piece1668_0_426 : rest store 1668 0 426 = true := by decide +kernel
private theorem frame1668 : portion store 1668 1 := (portion.one (i:=1668) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1668_0_0
(rest.prepend (a:=142) (n:=142) piece1668_0_142
(rest.prepend (a:=284) (n:=142) piece1668_0_284
piece1668_0_426)))) (by decide +kernel))
private theorem piece1669_0_0 : part store 1669 0 0 150 = true := by decide +kernel
private theorem piece1669_0_150 : rest store 1669 0 150 = true := by decide +kernel
private theorem frame1669 : portion store 1669 1 := (portion.one (i:=1669) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1669_0_0
piece1669_0_150)) (by decide +kernel))
private theorem frame1670 : portion store 1670 1 := (portion.one (i:=1670) (n:=1) (tailChecks.one (show rest store 1670 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1671 : portion store 1671 1 := (portion.one (i:=1671) (n:=1) (tailChecks.one (show rest store 1671 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1672 : portion store 1672 1 := (portion.one (i:=1672) (n:=1) (tailChecks.one (show rest store 1672 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1673 : portion store 1673 1 := (portion.one (i:=1673) (n:=1) (tailChecks.one (show rest store 1673 0 0 = true from by decide +kernel)) (by decide +kernel))
theorem part19 : portion store 1551 123 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1551
(portion.join
frame1552
frame1553))
(portion.join
(portion.join
frame1554
frame1555)
(portion.join
frame1556
frame1557)))
(portion.join
(portion.join
(portion.join
frame1558
frame1559)
(portion.join
frame1560
frame1561))
(portion.join
(portion.join
frame1562
frame1563)
(portion.join
frame1564
frame1565))))
(portion.join
(portion.join
(portion.join
frame1566
(portion.join
frame1567
frame1568))
(portion.join
(portion.join
frame1569
frame1570)
(portion.join
frame1571
frame1572)))
(portion.join
(portion.join
(portion.join
frame1573
frame1574)
(portion.join
frame1575
frame1576))
(portion.join
(portion.join
frame1577
frame1578)
(portion.join
frame1579
frame1580)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1581
(portion.join
frame1582
frame1583))
(portion.join
(portion.join
frame1584
frame1585)
(portion.join
frame1586
frame1587)))
(portion.join
(portion.join
(portion.join
frame1588
frame1589)
(portion.join
frame1590
frame1591))
(portion.join
(portion.join
frame1592
frame1593)
(portion.join
frame1594
frame1595))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1596
frame1597)
(portion.join
frame1598
frame1599))
(portion.join
(portion.join
frame1600
frame1601)
(portion.join
frame1602
frame1603)))
(portion.join
(portion.join
(portion.join
frame1604
frame1605)
(portion.join
frame1606
frame1607))
(portion.join
(portion.join
frame1608
frame1609)
(portion.join
frame1610
frame1611))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1612
(portion.join
frame1613
frame1614))
(portion.join
(portion.join
frame1615
frame1616)
(portion.join
frame1617
frame1618)))
(portion.join
(portion.join
(portion.join
frame1619
frame1620)
(portion.join
frame1621
frame1622))
(portion.join
(portion.join
frame1623
frame1624)
(portion.join
frame1625
frame1626))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1627
frame1628)
(portion.join
frame1629
frame1630))
(portion.join
(portion.join
frame1631
frame1632)
(portion.join
frame1633
frame1634)))
(portion.join
(portion.join
(portion.join
frame1635
frame1636)
(portion.join
frame1637
frame1638))
(portion.join
(portion.join
frame1639
frame1640)
(portion.join
frame1641
frame1642)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1643
(portion.join
frame1644
frame1645))
(portion.join
(portion.join
frame1646
frame1647)
(portion.join
frame1648
frame1649)))
(portion.join
(portion.join
(portion.join
frame1650
frame1651)
(portion.join
frame1652
frame1653))
(portion.join
(portion.join
frame1654
frame1655)
(portion.join
frame1656
frame1657))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1658
frame1659)
(portion.join
frame1660
frame1661))
(portion.join
(portion.join
frame1662
frame1663)
(portion.join
frame1664
frame1665)))
(portion.join
(portion.join
(portion.join
frame1666
frame1667)
(portion.join
frame1668
frame1669))
(portion.join
(portion.join
frame1670
frame1671)
(portion.join
frame1672
frame1673)))))))
end SquareFreeLists.QueryBatch
