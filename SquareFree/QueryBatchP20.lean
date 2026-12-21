module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece1674_0_0 : part store 1674 0 0 132 = true := by decide +kernel
private theorem piece1674_0_132 : part store 1674 0 132 132 = true := by decide +kernel
private theorem piece1674_0_264 : rest store 1674 0 264 = true := by decide +kernel
private theorem frame1674 : portion store 1674 1 := (portion.one (i:=1674) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece1674_0_0
(rest.prepend (a:=132) (n:=132) piece1674_0_132
piece1674_0_264))) (by decide +kernel))
private theorem piece1675_0_0 : part store 1675 0 0 142 = true := by decide +kernel
private theorem piece1675_0_142 : part store 1675 0 142 142 = true := by decide +kernel
private theorem piece1675_0_284 : part store 1675 0 284 142 = true := by decide +kernel
private theorem piece1675_0_426 : rest store 1675 0 426 = true := by decide +kernel
private theorem frame1675 : portion store 1675 1 := (portion.one (i:=1675) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1675_0_0
(rest.prepend (a:=142) (n:=142) piece1675_0_142
(rest.prepend (a:=284) (n:=142) piece1675_0_284
piece1675_0_426)))) (by decide +kernel))
private theorem frame1676 : portion store 1676 1 := (portion.one (i:=1676) (n:=1) (tailChecks.one (show rest store 1676 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1677 : portion store 1677 1 := (portion.one (i:=1677) (n:=1) (tailChecks.one (show rest store 1677 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1678 : portion store 1678 1 := (portion.one (i:=1678) (n:=1) (tailChecks.one (show rest store 1678 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1679 : portion store 1679 1 := (portion.one (i:=1679) (n:=1) (tailChecks.one (show rest store 1679 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1680 : portion store 1680 1 := (portion.one (i:=1680) (n:=1) (tailChecks.one (show rest store 1680 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1681 : portion store 1681 1 := (portion.one (i:=1681) (n:=1) (tailChecks.one (show rest store 1681 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1682 : portion store 1682 1 := (portion.one (i:=1682) (n:=1) (tailChecks.one (show rest store 1682 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1683 : portion store 1683 1 := (portion.one (i:=1683) (n:=1) (tailChecks.one (show rest store 1683 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1684 : portion store 1684 1 := (portion.one (i:=1684) (n:=1) (tailChecks.one (show rest store 1684 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1685 : portion store 1685 1 := (portion.one (i:=1685) (n:=1) (tailChecks.one (show rest store 1685 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1686 : portion store 1686 1 := (portion.one (i:=1686) (n:=1) (tailChecks.one (show rest store 1686 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1687 : portion store 1687 1 := (portion.one (i:=1687) (n:=1) (tailChecks.one (show rest store 1687 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1688 : portion store 1688 1 := (portion.one (i:=1688) (n:=1) (tailChecks.one (show rest store 1688 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1689 : portion store 1689 1 := (portion.one (i:=1689) (n:=1) (tailChecks.one (show rest store 1689 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1690_0_0 : part store 1690 0 0 144 = true := by decide +kernel
private theorem piece1690_0_144 : part store 1690 0 144 144 = true := by decide +kernel
private theorem piece1690_0_288 : rest store 1690 0 288 = true := by decide +kernel
private theorem frame1690 : portion store 1690 1 := (portion.one (i:=1690) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece1690_0_0
(rest.prepend (a:=144) (n:=144) piece1690_0_144
piece1690_0_288))) (by decide +kernel))
private theorem piece1691_0_0 : part store 1691 0 0 141 = true := by decide +kernel
private theorem piece1691_0_141 : part store 1691 0 141 142 = true := by decide +kernel
private theorem piece1691_0_283 : part store 1691 0 283 142 = true := by decide +kernel
private theorem piece1691_0_425 : rest store 1691 0 425 = true := by decide +kernel
private theorem frame1691 : portion store 1691 1 := (portion.one (i:=1691) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1691_0_0
(rest.prepend (a:=141) (n:=142) piece1691_0_141
(rest.prepend (a:=283) (n:=142) piece1691_0_283
piece1691_0_425)))) (by decide +kernel))
private theorem frame1692 : portion store 1692 1 := (portion.one (i:=1692) (n:=1) (tailChecks.one (show rest store 1692 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1693 : portion store 1693 1 := (portion.one (i:=1693) (n:=1) (tailChecks.one (show rest store 1693 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1694 : portion store 1694 1 := (portion.one (i:=1694) (n:=1) (tailChecks.one (show rest store 1694 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1695_0_0 : part store 1695 0 0 144 = true := by decide +kernel
private theorem piece1695_0_144 : part store 1695 0 144 144 = true := by decide +kernel
private theorem piece1695_0_288 : rest store 1695 0 288 = true := by decide +kernel
private theorem frame1695 : portion store 1695 1 := (portion.one (i:=1695) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece1695_0_0
(rest.prepend (a:=144) (n:=144) piece1695_0_144
piece1695_0_288))) (by decide +kernel))
private theorem piece1696_0_0 : part store 1696 0 0 144 = true := by decide +kernel
private theorem piece1696_0_144 : part store 1696 0 144 144 = true := by decide +kernel
private theorem piece1696_0_288 : rest store 1696 0 288 = true := by decide +kernel
private theorem frame1696 : portion store 1696 1 := (portion.one (i:=1696) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece1696_0_0
(rest.prepend (a:=144) (n:=144) piece1696_0_144
piece1696_0_288))) (by decide +kernel))
private theorem piece1697_0_0 : part store 1697 0 0 141 = true := by decide +kernel
private theorem piece1697_0_141 : part store 1697 0 141 142 = true := by decide +kernel
private theorem piece1697_0_283 : part store 1697 0 283 142 = true := by decide +kernel
private theorem piece1697_0_425 : rest store 1697 0 425 = true := by decide +kernel
private theorem frame1697 : portion store 1697 1 := (portion.one (i:=1697) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1697_0_0
(rest.prepend (a:=141) (n:=142) piece1697_0_141
(rest.prepend (a:=283) (n:=142) piece1697_0_283
piece1697_0_425)))) (by decide +kernel))
private theorem frame1698 : portion store 1698 1 := (portion.one (i:=1698) (n:=1) (tailChecks.one (show rest store 1698 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1699 : portion store 1699 1 := (portion.one (i:=1699) (n:=1) (tailChecks.one (show rest store 1699 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1700_0_0 : part store 1700 0 0 144 = true := by decide +kernel
private theorem piece1700_0_144 : part store 1700 0 144 144 = true := by decide +kernel
private theorem piece1700_0_288 : rest store 1700 0 288 = true := by decide +kernel
private theorem frame1700 : portion store 1700 1 := (portion.one (i:=1700) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece1700_0_0
(rest.prepend (a:=144) (n:=144) piece1700_0_144
piece1700_0_288))) (by decide +kernel))
private theorem piece1701_0_0 : part store 1701 0 0 141 = true := by decide +kernel
private theorem piece1701_0_141 : part store 1701 0 141 142 = true := by decide +kernel
private theorem piece1701_0_283 : part store 1701 0 283 142 = true := by decide +kernel
private theorem piece1701_0_425 : rest store 1701 0 425 = true := by decide +kernel
private theorem frame1701 : portion store 1701 1 := (portion.one (i:=1701) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1701_0_0
(rest.prepend (a:=141) (n:=142) piece1701_0_141
(rest.prepend (a:=283) (n:=142) piece1701_0_283
piece1701_0_425)))) (by decide +kernel))
private theorem piece1702_0_0 : part store 1702 0 0 149 = true := by decide +kernel
private theorem piece1702_0_149 : rest store 1702 0 149 = true := by decide +kernel
private theorem frame1702 : portion store 1702 1 := (portion.one (i:=1702) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=149) piece1702_0_0
piece1702_0_149)) (by decide +kernel))
private theorem frame1703 : portion store 1703 1 := (portion.one (i:=1703) (n:=1) (tailChecks.one (show rest store 1703 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1704 : portion store 1704 1 := (portion.one (i:=1704) (n:=1) (tailChecks.one (show rest store 1704 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1705 : portion store 1705 1 := (portion.one (i:=1705) (n:=1) (tailChecks.one (show rest store 1705 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1706_0_0 : part store 1706 0 0 144 = true := by decide +kernel
private theorem piece1706_0_144 : part store 1706 0 144 144 = true := by decide +kernel
private theorem piece1706_0_288 : rest store 1706 0 288 = true := by decide +kernel
private theorem frame1706 : portion store 1706 1 := (portion.one (i:=1706) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece1706_0_0
(rest.prepend (a:=144) (n:=144) piece1706_0_144
piece1706_0_288))) (by decide +kernel))
private theorem piece1707_0_0 : part store 1707 0 0 141 = true := by decide +kernel
private theorem piece1707_0_141 : part store 1707 0 141 142 = true := by decide +kernel
private theorem piece1707_0_283 : part store 1707 0 283 142 = true := by decide +kernel
private theorem piece1707_0_425 : rest store 1707 0 425 = true := by decide +kernel
private theorem frame1707 : portion store 1707 1 := (portion.one (i:=1707) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1707_0_0
(rest.prepend (a:=141) (n:=142) piece1707_0_141
(rest.prepend (a:=283) (n:=142) piece1707_0_283
piece1707_0_425)))) (by decide +kernel))
private theorem frame1708 : portion store 1708 1 := (portion.one (i:=1708) (n:=1) (tailChecks.one (show rest store 1708 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1709 : portion store 1709 1 := (portion.one (i:=1709) (n:=1) (tailChecks.one (show rest store 1709 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1710_0_0 : part store 1710 0 0 140 = true := by decide +kernel
private theorem piece1710_0_140 : part store 1710 0 140 141 = true := by decide +kernel
private theorem piece1710_0_281 : rest store 1710 0 281 = true := by decide +kernel
private theorem frame1710 : portion store 1710 1 := (portion.one (i:=1710) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece1710_0_0
(rest.prepend (a:=140) (n:=141) piece1710_0_140
piece1710_0_281))) (by decide +kernel))
private theorem piece1711_0_0 : part store 1711 0 0 141 = true := by decide +kernel
private theorem piece1711_0_141 : part store 1711 0 141 142 = true := by decide +kernel
private theorem piece1711_0_283 : part store 1711 0 283 142 = true := by decide +kernel
private theorem piece1711_0_425 : rest store 1711 0 425 = true := by decide +kernel
private theorem frame1711 : portion store 1711 1 := (portion.one (i:=1711) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1711_0_0
(rest.prepend (a:=141) (n:=142) piece1711_0_141
(rest.prepend (a:=283) (n:=142) piece1711_0_283
piece1711_0_425)))) (by decide +kernel))
private theorem frame1712 : portion store 1712 1 := (portion.one (i:=1712) (n:=1) (tailChecks.one (show rest store 1712 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1713 : portion store 1713 1 := (portion.one (i:=1713) (n:=1) (tailChecks.one (show rest store 1713 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1714 : portion store 1714 1 := (portion.one (i:=1714) (n:=1) (tailChecks.one (show rest store 1714 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1715 : portion store 1715 1 := (portion.one (i:=1715) (n:=1) (tailChecks.one (show rest store 1715 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1716_0_0 : part store 1716 0 0 140 = true := by decide +kernel
private theorem piece1716_0_140 : part store 1716 0 140 141 = true := by decide +kernel
private theorem piece1716_0_281 : rest store 1716 0 281 = true := by decide +kernel
private theorem frame1716 : portion store 1716 1 := (portion.one (i:=1716) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece1716_0_0
(rest.prepend (a:=140) (n:=141) piece1716_0_140
piece1716_0_281))) (by decide +kernel))
private theorem piece1717_0_0 : part store 1717 0 0 144 = true := by decide +kernel
private theorem piece1717_0_144 : part store 1717 0 144 144 = true := by decide +kernel
private theorem piece1717_0_288 : rest store 1717 0 288 = true := by decide +kernel
private theorem frame1717 : portion store 1717 1 := (portion.one (i:=1717) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece1717_0_0
(rest.prepend (a:=144) (n:=144) piece1717_0_144
piece1717_0_288))) (by decide +kernel))
private theorem piece1718_0_0 : part store 1718 0 0 141 = true := by decide +kernel
private theorem piece1718_0_141 : part store 1718 0 141 142 = true := by decide +kernel
private theorem piece1718_0_283 : part store 1718 0 283 142 = true := by decide +kernel
private theorem piece1718_0_425 : rest store 1718 0 425 = true := by decide +kernel
private theorem frame1718 : portion store 1718 1 := (portion.one (i:=1718) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1718_0_0
(rest.prepend (a:=141) (n:=142) piece1718_0_141
(rest.prepend (a:=283) (n:=142) piece1718_0_283
piece1718_0_425)))) (by decide +kernel))
private theorem frame1719 : portion store 1719 1 := (portion.one (i:=1719) (n:=1) (tailChecks.one (show rest store 1719 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1720 : portion store 1720 1 := (portion.one (i:=1720) (n:=1) (tailChecks.one (show rest store 1720 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1721_0_0 : part store 1721 0 0 136 = true := by decide +kernel
private theorem piece1721_0_136 : part store 1721 0 136 136 = true := by decide +kernel
private theorem piece1721_0_272 : part store 1721 0 272 136 = true := by decide +kernel
private theorem piece1721_0_408 : rest store 1721 0 408 = true := by decide +kernel
private theorem frame1721 : portion store 1721 1 := (portion.one (i:=1721) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=136) piece1721_0_0
(rest.prepend (a:=136) (n:=136) piece1721_0_136
(rest.prepend (a:=272) (n:=136) piece1721_0_272
piece1721_0_408)))) (by decide +kernel))
private theorem piece1722_0_0 : part store 1722 0 0 146 = true := by decide +kernel
private theorem piece1722_0_146 : rest store 1722 0 146 = true := by decide +kernel
private theorem frame1722 : portion store 1722 1 := (portion.one (i:=1722) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=146) piece1722_0_0
piece1722_0_146)) (by decide +kernel))
private theorem frame1723 : portion store 1723 1 := (portion.one (i:=1723) (n:=1) (tailChecks.one (show rest store 1723 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1724 : portion store 1724 1 := (portion.one (i:=1724) (n:=1) (tailChecks.one (show rest store 1724 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1725 : portion store 1725 1 := (portion.one (i:=1725) (n:=1) (tailChecks.one (show rest store 1725 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1726_0_0 : part store 1726 0 0 149 = true := by decide +kernel
private theorem piece1726_0_149 : rest store 1726 0 149 = true := by decide +kernel
private theorem frame1726 : portion store 1726 1 := (portion.one (i:=1726) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=149) piece1726_0_0
piece1726_0_149)) (by decide +kernel))
private theorem frame1727 : portion store 1727 1 := (portion.one (i:=1727) (n:=1) (tailChecks.one (show rest store 1727 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1728 : portion store 1728 1 := (portion.one (i:=1728) (n:=1) (tailChecks.one (show rest store 1728 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1729 : portion store 1729 1 := (portion.one (i:=1729) (n:=1) (tailChecks.one (show rest store 1729 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1730 : portion store 1730 1 := (portion.one (i:=1730) (n:=1) (tailChecks.one (show rest store 1730 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1731 : portion store 1731 1 := (portion.one (i:=1731) (n:=1) (tailChecks.one (show rest store 1731 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1732 : portion store 1732 1 := (portion.one (i:=1732) (n:=1) (tailChecks.one (show rest store 1732 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1733 : portion store 1733 1 := (portion.one (i:=1733) (n:=1) (tailChecks.one (show rest store 1733 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1734_0_0 : part store 1734 0 0 137 = true := by decide +kernel
private theorem piece1734_0_137 : part store 1734 0 137 137 = true := by decide +kernel
private theorem piece1734_0_274 : rest store 1734 0 274 = true := by decide +kernel
private theorem frame1734 : portion store 1734 1 := (portion.one (i:=1734) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=137) piece1734_0_0
(rest.prepend (a:=137) (n:=137) piece1734_0_137
piece1734_0_274))) (by decide +kernel))
private theorem piece1735_0_0 : part store 1735 0 0 136 = true := by decide +kernel
private theorem piece1735_0_136 : part store 1735 0 136 136 = true := by decide +kernel
private theorem piece1735_0_272 : part store 1735 0 272 136 = true := by decide +kernel
private theorem piece1735_0_408 : rest store 1735 0 408 = true := by decide +kernel
private theorem frame1735 : portion store 1735 1 := (portion.one (i:=1735) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=136) piece1735_0_0
(rest.prepend (a:=136) (n:=136) piece1735_0_136
(rest.prepend (a:=272) (n:=136) piece1735_0_272
piece1735_0_408)))) (by decide +kernel))
private theorem piece1736_0_0 : part store 1736 0 0 141 = true := by decide +kernel
private theorem piece1736_0_141 : part store 1736 0 141 142 = true := by decide +kernel
private theorem piece1736_0_283 : part store 1736 0 283 142 = true := by decide +kernel
private theorem piece1736_0_425 : rest store 1736 0 425 = true := by decide +kernel
private theorem frame1736 : portion store 1736 1 := (portion.one (i:=1736) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1736_0_0
(rest.prepend (a:=141) (n:=142) piece1736_0_141
(rest.prepend (a:=283) (n:=142) piece1736_0_283
piece1736_0_425)))) (by decide +kernel))
private theorem piece1737_0_0 : part store 1737 0 0 117 = true := by decide +kernel
private theorem piece1737_0_117 : rest store 1737 0 117 = true := by decide +kernel
private theorem frame1737 : portion store 1737 1 := (portion.one (i:=1737) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=117) piece1737_0_0
piece1737_0_117)) (by decide +kernel))
private theorem frame1738 : portion store 1738 1 := (portion.one (i:=1738) (n:=1) (tailChecks.one (show rest store 1738 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1739 : portion store 1739 1 := (portion.one (i:=1739) (n:=1) (tailChecks.one (show rest store 1739 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1740_0_0 : part store 1740 0 0 140 = true := by decide +kernel
private theorem piece1740_0_140 : part store 1740 0 140 140 = true := by decide +kernel
private theorem piece1740_0_280 : rest store 1740 0 280 = true := by decide +kernel
private theorem frame1740 : portion store 1740 1 := (portion.one (i:=1740) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece1740_0_0
(rest.prepend (a:=140) (n:=140) piece1740_0_140
piece1740_0_280))) (by decide +kernel))
private theorem piece1741_0_0 : part store 1741 0 0 140 = true := by decide +kernel
private theorem piece1741_0_140 : part store 1741 0 140 140 = true := by decide +kernel
private theorem piece1741_0_280 : rest store 1741 0 280 = true := by decide +kernel
private theorem frame1741 : portion store 1741 1 := (portion.one (i:=1741) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece1741_0_0
(rest.prepend (a:=140) (n:=140) piece1741_0_140
piece1741_0_280))) (by decide +kernel))
private theorem piece1742_0_0 : part store 1742 0 0 141 = true := by decide +kernel
private theorem piece1742_0_141 : part store 1742 0 141 142 = true := by decide +kernel
private theorem piece1742_0_283 : part store 1742 0 283 142 = true := by decide +kernel
private theorem piece1742_0_425 : rest store 1742 0 425 = true := by decide +kernel
private theorem frame1742 : portion store 1742 1 := (portion.one (i:=1742) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1742_0_0
(rest.prepend (a:=141) (n:=142) piece1742_0_141
(rest.prepend (a:=283) (n:=142) piece1742_0_283
piece1742_0_425)))) (by decide +kernel))
private theorem frame1743 : portion store 1743 1 := (portion.one (i:=1743) (n:=1) (tailChecks.one (show rest store 1743 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1744 : portion store 1744 1 := (portion.one (i:=1744) (n:=1) (tailChecks.one (show rest store 1744 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1745 : portion store 1745 1 := (portion.one (i:=1745) (n:=1) (tailChecks.one (show rest store 1745 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1746 : portion store 1746 1 := (portion.one (i:=1746) (n:=1) (tailChecks.one (show rest store 1746 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1747_0_0 : part store 1747 0 0 136 = true := by decide +kernel
private theorem piece1747_0_136 : part store 1747 0 136 136 = true := by decide +kernel
private theorem piece1747_0_272 : part store 1747 0 272 136 = true := by decide +kernel
private theorem piece1747_0_408 : rest store 1747 0 408 = true := by decide +kernel
private theorem frame1747 : portion store 1747 1 := (portion.one (i:=1747) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=136) piece1747_0_0
(rest.prepend (a:=136) (n:=136) piece1747_0_136
(rest.prepend (a:=272) (n:=136) piece1747_0_272
piece1747_0_408)))) (by decide +kernel))
private theorem frame1748 : portion store 1748 1 := (portion.one (i:=1748) (n:=1) (tailChecks.one (show rest store 1748 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1749 : portion store 1749 1 := (portion.one (i:=1749) (n:=1) (tailChecks.one (show rest store 1749 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1750 : portion store 1750 1 := (portion.one (i:=1750) (n:=1) (tailChecks.one (show rest store 1750 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1751_0_0 : part store 1751 0 0 144 = true := by decide +kernel
private theorem piece1751_0_144 : part store 1751 0 144 144 = true := by decide +kernel
private theorem piece1751_0_288 : rest store 1751 0 288 = true := by decide +kernel
private theorem frame1751 : portion store 1751 1 := (portion.one (i:=1751) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece1751_0_0
(rest.prepend (a:=144) (n:=144) piece1751_0_144
piece1751_0_288))) (by decide +kernel))
private theorem piece1752_0_0 : part store 1752 0 0 141 = true := by decide +kernel
private theorem piece1752_0_141 : part store 1752 0 141 142 = true := by decide +kernel
private theorem piece1752_0_283 : part store 1752 0 283 142 = true := by decide +kernel
private theorem piece1752_0_425 : rest store 1752 0 425 = true := by decide +kernel
private theorem frame1752 : portion store 1752 1 := (portion.one (i:=1752) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1752_0_0
(rest.prepend (a:=141) (n:=142) piece1752_0_141
(rest.prepend (a:=283) (n:=142) piece1752_0_283
piece1752_0_425)))) (by decide +kernel))
private theorem frame1753 : portion store 1753 1 := (portion.one (i:=1753) (n:=1) (tailChecks.one (show rest store 1753 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1754 : portion store 1754 1 := (portion.one (i:=1754) (n:=1) (tailChecks.one (show rest store 1754 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1755_0_0 : part store 1755 0 0 132 = true := by decide +kernel
private theorem piece1755_0_132 : part store 1755 0 132 132 = true := by decide +kernel
private theorem piece1755_0_264 : rest store 1755 0 264 = true := by decide +kernel
private theorem frame1755 : portion store 1755 1 := (portion.one (i:=1755) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece1755_0_0
(rest.prepend (a:=132) (n:=132) piece1755_0_132
piece1755_0_264))) (by decide +kernel))
private theorem piece1756_0_0 : part store 1756 0 0 141 = true := by decide +kernel
private theorem piece1756_0_141 : part store 1756 0 141 142 = true := by decide +kernel
private theorem piece1756_0_283 : part store 1756 0 283 142 = true := by decide +kernel
private theorem piece1756_0_425 : rest store 1756 0 425 = true := by decide +kernel
private theorem frame1756 : portion store 1756 1 := (portion.one (i:=1756) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1756_0_0
(rest.prepend (a:=141) (n:=142) piece1756_0_141
(rest.prepend (a:=283) (n:=142) piece1756_0_283
piece1756_0_425)))) (by decide +kernel))
private theorem piece1757_0_0 : part store 1757 0 0 149 = true := by decide +kernel
private theorem piece1757_0_149 : rest store 1757 0 149 = true := by decide +kernel
private theorem frame1757 : portion store 1757 1 := (portion.one (i:=1757) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=149) piece1757_0_0
piece1757_0_149)) (by decide +kernel))
private theorem frame1758 : portion store 1758 1 := (portion.one (i:=1758) (n:=1) (tailChecks.one (show rest store 1758 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1759 : portion store 1759 1 := (portion.one (i:=1759) (n:=1) (tailChecks.one (show rest store 1759 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1760 : portion store 1760 1 := (portion.one (i:=1760) (n:=1) (tailChecks.one (show rest store 1760 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1761 : portion store 1761 1 := (portion.one (i:=1761) (n:=1) (tailChecks.one (show rest store 1761 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1762_0_0 : part store 1762 0 0 140 = true := by decide +kernel
private theorem piece1762_0_140 : part store 1762 0 140 141 = true := by decide +kernel
private theorem piece1762_0_281 : rest store 1762 0 281 = true := by decide +kernel
private theorem frame1762 : portion store 1762 1 := (portion.one (i:=1762) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece1762_0_0
(rest.prepend (a:=140) (n:=141) piece1762_0_140
piece1762_0_281))) (by decide +kernel))
private theorem piece1763_0_0 : part store 1763 0 0 136 = true := by decide +kernel
private theorem piece1763_0_136 : part store 1763 0 136 136 = true := by decide +kernel
private theorem piece1763_0_272 : part store 1763 0 272 136 = true := by decide +kernel
private theorem piece1763_0_408 : rest store 1763 0 408 = true := by decide +kernel
private theorem frame1763 : portion store 1763 1 := (portion.one (i:=1763) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=136) piece1763_0_0
(rest.prepend (a:=136) (n:=136) piece1763_0_136
(rest.prepend (a:=272) (n:=136) piece1763_0_272
piece1763_0_408)))) (by decide +kernel))
private theorem piece1764_0_0 : part store 1764 0 0 117 = true := by decide +kernel
private theorem piece1764_0_117 : rest store 1764 0 117 = true := by decide +kernel
private theorem frame1764 : portion store 1764 1 := (portion.one (i:=1764) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=117) piece1764_0_0
piece1764_0_117)) (by decide +kernel))
private theorem frame1765 : portion store 1765 1 := (portion.one (i:=1765) (n:=1) (tailChecks.one (show rest store 1765 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1766 : portion store 1766 1 := (portion.one (i:=1766) (n:=1) (tailChecks.one (show rest store 1766 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1767 : portion store 1767 1 := (portion.one (i:=1767) (n:=1) (tailChecks.one (show rest store 1767 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1768 : portion store 1768 1 := (portion.one (i:=1768) (n:=1) (tailChecks.one (show rest store 1768 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1769 : portion store 1769 1 := (portion.one (i:=1769) (n:=1) (tailChecks.one (show rest store 1769 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1770 : portion store 1770 1 := (portion.one (i:=1770) (n:=1) (tailChecks.one (show rest store 1770 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1771 : portion store 1771 1 := (portion.one (i:=1771) (n:=1) (tailChecks.one (show rest store 1771 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1772_0_0 : part store 1772 0 0 146 = true := by decide +kernel
private theorem piece1772_0_146 : rest store 1772 0 146 = true := by decide +kernel
private theorem frame1772 : portion store 1772 1 := (portion.one (i:=1772) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=146) piece1772_0_0
piece1772_0_146)) (by decide +kernel))
private theorem frame1773 : portion store 1773 1 := (portion.one (i:=1773) (n:=1) (tailChecks.one (show rest store 1773 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1774 : portion store 1774 1 := (portion.one (i:=1774) (n:=1) (tailChecks.one (show rest store 1774 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1775 : portion store 1775 1 := (portion.one (i:=1775) (n:=1) (tailChecks.one (show rest store 1775 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1776_0_0 : part store 1776 0 0 150 = true := by decide +kernel
private theorem piece1776_0_150 : rest store 1776 0 150 = true := by decide +kernel
private theorem frame1776 : portion store 1776 1 := (portion.one (i:=1776) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1776_0_0
piece1776_0_150)) (by decide +kernel))
private theorem piece1777_0_0 : part store 1777 0 0 141 = true := by decide +kernel
private theorem piece1777_0_141 : part store 1777 0 141 142 = true := by decide +kernel
private theorem piece1777_0_283 : part store 1777 0 283 141 = true := by decide +kernel
private theorem piece1777_0_424 : rest store 1777 0 424 = true := by decide +kernel
private theorem piece1777_1_0 : part store 1777 1 0 141 = true := by decide +kernel
private theorem piece1777_1_141 : part store 1777 1 141 142 = true := by decide +kernel
private theorem piece1777_1_283 : part store 1777 1 283 141 = true := by decide +kernel
private theorem piece1777_1_424 : rest store 1777 1 424 = true := by decide +kernel
private theorem piece1777_2_0 : part store 1777 2 0 141 = true := by decide +kernel
private theorem piece1777_2_141 : part store 1777 2 141 142 = true := by decide +kernel
private theorem piece1777_2_283 : part store 1777 2 283 141 = true := by decide +kernel
private theorem piece1777_2_424 : rest store 1777 2 424 = true := by decide +kernel
private theorem frame1777 : portion store 1777 1 := (portion.one (i:=1777) (n:=3) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=141) piece1777_0_0
(rest.prepend (a:=141) (n:=142) piece1777_0_141
(rest.prepend (a:=283) (n:=141) piece1777_0_283
piece1777_0_424))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=141) piece1777_1_0
(rest.prepend (a:=141) (n:=142) piece1777_1_141
(rest.prepend (a:=283) (n:=141) piece1777_1_283
piece1777_1_424))))
(tailChecks.one (rest.prepend (a:=0) (n:=141) piece1777_2_0
(rest.prepend (a:=141) (n:=142) piece1777_2_141
(rest.prepend (a:=283) (n:=141) piece1777_2_283
piece1777_2_424)))))) (by decide +kernel))
private theorem piece1778_0_0 : part store 1778 0 0 151 = true := by decide +kernel
private theorem piece1778_0_151 : rest store 1778 0 151 = true := by decide +kernel
private theorem piece1778_1_0 : part store 1778 1 0 151 = true := by decide +kernel
private theorem piece1778_1_151 : rest store 1778 1 151 = true := by decide +kernel
private theorem frame1778 : portion store 1778 1 := (portion.one (i:=1778) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=151) piece1778_0_0
piece1778_0_151))
(tailChecks.one (rest.prepend (a:=0) (n:=151) piece1778_1_0
piece1778_1_151))) (by decide +kernel))
private theorem piece1779_0_0 : rest store 1779 0 0 = true := by decide +kernel
private theorem piece1779_1_0 : rest store 1779 1 0 = true := by decide +kernel
private theorem frame1779 : portion store 1779 1 := (portion.one (i:=1779) (n:=2) (tailChecks.join
(tailChecks.one piece1779_0_0)
(tailChecks.one piece1779_1_0)) (by decide +kernel))
private theorem piece1780_0_0 : rest store 1780 0 0 = true := by decide +kernel
private theorem piece1780_1_0 : rest store 1780 1 0 = true := by decide +kernel
private theorem frame1780 : portion store 1780 1 := (portion.one (i:=1780) (n:=2) (tailChecks.join
(tailChecks.one piece1780_0_0)
(tailChecks.one piece1780_1_0)) (by decide +kernel))
private theorem piece1781_0_0 : rest store 1781 0 0 = true := by decide +kernel
private theorem piece1781_1_0 : rest store 1781 1 0 = true := by decide +kernel
private theorem frame1781 : portion store 1781 1 := (portion.one (i:=1781) (n:=2) (tailChecks.join
(tailChecks.one piece1781_0_0)
(tailChecks.one piece1781_1_0)) (by decide +kernel))
theorem part20 : portion store 1674 108 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1674
(portion.join
frame1675
frame1676))
(portion.join
frame1677
(portion.join
frame1678
frame1679)))
(portion.join
(portion.join
frame1680
(portion.join
frame1681
frame1682))
(portion.join
(portion.join
frame1683
frame1684)
(portion.join
frame1685
frame1686))))
(portion.join
(portion.join
(portion.join
frame1687
(portion.join
frame1688
frame1689))
(portion.join
(portion.join
frame1690
frame1691)
(portion.join
frame1692
frame1693)))
(portion.join
(portion.join
frame1694
(portion.join
frame1695
frame1696))
(portion.join
(portion.join
frame1697
frame1698)
(portion.join
frame1699
frame1700)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1701
(portion.join
frame1702
frame1703))
(portion.join
frame1704
(portion.join
frame1705
frame1706)))
(portion.join
(portion.join
frame1707
(portion.join
frame1708
frame1709))
(portion.join
(portion.join
frame1710
frame1711)
(portion.join
frame1712
frame1713))))
(portion.join
(portion.join
(portion.join
frame1714
(portion.join
frame1715
frame1716))
(portion.join
(portion.join
frame1717
frame1718)
(portion.join
frame1719
frame1720)))
(portion.join
(portion.join
frame1721
(portion.join
frame1722
frame1723))
(portion.join
(portion.join
frame1724
frame1725)
(portion.join
frame1726
frame1727))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1728
(portion.join
frame1729
frame1730))
(portion.join
frame1731
(portion.join
frame1732
frame1733)))
(portion.join
(portion.join
frame1734
(portion.join
frame1735
frame1736))
(portion.join
(portion.join
frame1737
frame1738)
(portion.join
frame1739
frame1740))))
(portion.join
(portion.join
(portion.join
frame1741
(portion.join
frame1742
frame1743))
(portion.join
(portion.join
frame1744
frame1745)
(portion.join
frame1746
frame1747)))
(portion.join
(portion.join
frame1748
(portion.join
frame1749
frame1750))
(portion.join
(portion.join
frame1751
frame1752)
(portion.join
frame1753
frame1754)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1755
(portion.join
frame1756
frame1757))
(portion.join
frame1758
(portion.join
frame1759
frame1760)))
(portion.join
(portion.join
frame1761
(portion.join
frame1762
frame1763))
(portion.join
(portion.join
frame1764
frame1765)
(portion.join
frame1766
frame1767))))
(portion.join
(portion.join
(portion.join
frame1768
(portion.join
frame1769
frame1770))
(portion.join
(portion.join
frame1771
frame1772)
(portion.join
frame1773
frame1774)))
(portion.join
(portion.join
frame1775
(portion.join
frame1776
frame1777))
(portion.join
(portion.join
frame1778
frame1779)
(portion.join
frame1780
frame1781)))))))
end SquareFreeLists.QueryBatch
