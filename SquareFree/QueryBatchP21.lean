module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece1782_0_0 : rest store 1782 0 0 = true := by decide +kernel
private theorem piece1782_1_0 : rest store 1782 1 0 = true := by decide +kernel
private theorem piece1782_2_0 : rest store 1782 2 0 = true := by decide +kernel
private theorem piece1782_3_0 : rest store 1782 3 0 = true := by decide +kernel
private theorem piece1782_4_0 : rest store 1782 4 0 = true := by decide +kernel
private theorem piece1782_5_0 : rest store 1782 5 0 = true := by decide +kernel
private theorem frame1782 : portion store 1782 1 := (portion.one (i:=1782) (n:=6) (tailChecks.join
(tailChecks.join
(tailChecks.one piece1782_0_0)
(tailChecks.join
(tailChecks.one piece1782_1_0)
(tailChecks.one piece1782_2_0)))
(tailChecks.join
(tailChecks.one piece1782_3_0)
(tailChecks.join
(tailChecks.one piece1782_4_0)
(tailChecks.one piece1782_5_0)))) (by decide +kernel))
private theorem piece1783_0_0 : part store 1783 0 0 144 = true := by decide +kernel
private theorem piece1783_0_144 : part store 1783 0 144 144 = true := by decide +kernel
private theorem piece1783_0_288 : rest store 1783 0 288 = true := by decide +kernel
private theorem piece1783_1_0 : part store 1783 1 0 144 = true := by decide +kernel
private theorem piece1783_1_144 : part store 1783 1 144 144 = true := by decide +kernel
private theorem piece1783_1_288 : rest store 1783 1 288 = true := by decide +kernel
private theorem frame1783 : portion store 1783 1 := (portion.one (i:=1783) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=144) piece1783_0_0
(rest.prepend (a:=144) (n:=144) piece1783_0_144
piece1783_0_288)))
(tailChecks.one (rest.prepend (a:=0) (n:=144) piece1783_1_0
(rest.prepend (a:=144) (n:=144) piece1783_1_144
piece1783_1_288)))) (by decide +kernel))
private theorem piece1784_0_0 : part store 1784 0 0 144 = true := by decide +kernel
private theorem piece1784_0_144 : part store 1784 0 144 144 = true := by decide +kernel
private theorem piece1784_0_288 : rest store 1784 0 288 = true := by decide +kernel
private theorem piece1784_1_0 : part store 1784 1 0 144 = true := by decide +kernel
private theorem piece1784_1_144 : part store 1784 1 144 144 = true := by decide +kernel
private theorem piece1784_1_288 : rest store 1784 1 288 = true := by decide +kernel
private theorem frame1784 : portion store 1784 1 := (portion.one (i:=1784) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=144) piece1784_0_0
(rest.prepend (a:=144) (n:=144) piece1784_0_144
piece1784_0_288)))
(tailChecks.one (rest.prepend (a:=0) (n:=144) piece1784_1_0
(rest.prepend (a:=144) (n:=144) piece1784_1_144
piece1784_1_288)))) (by decide +kernel))
private theorem frame1785 : portion store 1785 1 := (portion.one (i:=1785) (n:=1) (tailChecks.one (show rest store 1785 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1786 : portion store 1786 1 := (portion.one (i:=1786) (n:=1) (tailChecks.one (show rest store 1786 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1787 : portion store 1787 1 := (portion.one (i:=1787) (n:=1) (tailChecks.one (show rest store 1787 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1788 : portion store 1788 1 := (portion.one (i:=1788) (n:=1) (tailChecks.one (show rest store 1788 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1789_0_0 : part store 1789 0 0 85 = true := by decide +kernel
private theorem piece1789_0_85 : rest store 1789 0 85 = true := by decide +kernel
private theorem frame1789 : portion store 1789 1 := (portion.one (i:=1789) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece1789_0_0
piece1789_0_85)) (by decide +kernel))
private theorem frame1790 : portion store 1790 1 := (portion.one (i:=1790) (n:=1) (tailChecks.one (show rest store 1790 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1791 : portion store 1791 1 := (portion.one (i:=1791) (n:=1) (tailChecks.one (show rest store 1791 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1792 : portion store 1792 1 := (portion.one (i:=1792) (n:=1) (tailChecks.one (show rest store 1792 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1793_0_0 : part store 1793 0 0 106 = true := by decide +kernel
private theorem piece1793_0_106 : rest store 1793 0 106 = true := by decide +kernel
private theorem frame1793 : portion store 1793 1 := (portion.one (i:=1793) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=106) piece1793_0_0
piece1793_0_106)) (by decide +kernel))
private theorem frame1794 : portion store 1794 1 := (portion.one (i:=1794) (n:=1) (tailChecks.one (show rest store 1794 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1795_0_0 : part store 1795 0 0 140 = true := by decide +kernel
private theorem piece1795_0_140 : part store 1795 0 140 141 = true := by decide +kernel
private theorem piece1795_0_281 : rest store 1795 0 281 = true := by decide +kernel
private theorem frame1795 : portion store 1795 1 := (portion.one (i:=1795) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece1795_0_0
(rest.prepend (a:=140) (n:=141) piece1795_0_140
piece1795_0_281))) (by decide +kernel))
private theorem piece1796_0_0 : part store 1796 0 0 145 = true := by decide +kernel
private theorem piece1796_0_145 : rest store 1796 0 145 = true := by decide +kernel
private theorem frame1796 : portion store 1796 1 := (portion.one (i:=1796) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1796_0_0
piece1796_0_145)) (by decide +kernel))
private theorem piece1797_0_0 : part store 1797 0 0 128 = true := by decide +kernel
private theorem piece1797_0_128 : rest store 1797 0 128 = true := by decide +kernel
private theorem frame1797 : portion store 1797 1 := (portion.one (i:=1797) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=128) piece1797_0_0
piece1797_0_128)) (by decide +kernel))
private theorem piece1798_0_0 : part store 1798 0 0 132 = true := by decide +kernel
private theorem piece1798_0_132 : part store 1798 0 132 132 = true := by decide +kernel
private theorem piece1798_0_264 : rest store 1798 0 264 = true := by decide +kernel
private theorem frame1798 : portion store 1798 1 := (portion.one (i:=1798) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece1798_0_0
(rest.prepend (a:=132) (n:=132) piece1798_0_132
piece1798_0_264))) (by decide +kernel))
private theorem piece1799_0_0 : part store 1799 0 0 118 = true := by decide +kernel
private theorem piece1799_0_118 : rest store 1799 0 118 = true := by decide +kernel
private theorem frame1799 : portion store 1799 1 := (portion.one (i:=1799) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=118) piece1799_0_0
piece1799_0_118)) (by decide +kernel))
private theorem piece1800_0_0 : part store 1800 0 0 132 = true := by decide +kernel
private theorem piece1800_0_132 : part store 1800 0 132 132 = true := by decide +kernel
private theorem piece1800_0_264 : rest store 1800 0 264 = true := by decide +kernel
private theorem frame1800 : portion store 1800 1 := (portion.one (i:=1800) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece1800_0_0
(rest.prepend (a:=132) (n:=132) piece1800_0_132
piece1800_0_264))) (by decide +kernel))
private theorem frame1801 : portion store 1801 1 := (portion.one (i:=1801) (n:=1) (tailChecks.one (show rest store 1801 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1802_0_0 : part store 1802 0 0 134 = true := by decide +kernel
private theorem piece1802_0_134 : part store 1802 0 134 134 = true := by decide +kernel
private theorem piece1802_0_268 : part store 1802 0 268 134 = true := by decide +kernel
private theorem piece1802_0_402 : rest store 1802 0 402 = true := by decide +kernel
private theorem frame1802 : portion store 1802 1 := (portion.one (i:=1802) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=134) piece1802_0_0
(rest.prepend (a:=134) (n:=134) piece1802_0_134
(rest.prepend (a:=268) (n:=134) piece1802_0_268
piece1802_0_402)))) (by decide +kernel))
private theorem piece1803_0_0 : part store 1803 0 0 116 = true := by decide +kernel
private theorem piece1803_0_116 : rest store 1803 0 116 = true := by decide +kernel
private theorem frame1803 : portion store 1803 1 := (portion.one (i:=1803) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=116) piece1803_0_0
piece1803_0_116)) (by decide +kernel))
private theorem frame1804 : portion store 1804 1 := (portion.one (i:=1804) (n:=1) (tailChecks.one (show rest store 1804 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1805_0_0 : part store 1805 0 0 140 = true := by decide +kernel
private theorem piece1805_0_140 : part store 1805 0 140 140 = true := by decide +kernel
private theorem piece1805_0_280 : rest store 1805 0 280 = true := by decide +kernel
private theorem frame1805 : portion store 1805 1 := (portion.one (i:=1805) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece1805_0_0
(rest.prepend (a:=140) (n:=140) piece1805_0_140
piece1805_0_280))) (by decide +kernel))
private theorem piece1806_0_0 : part store 1806 0 0 140 = true := by decide +kernel
private theorem piece1806_0_140 : part store 1806 0 140 140 = true := by decide +kernel
private theorem piece1806_0_280 : rest store 1806 0 280 = true := by decide +kernel
private theorem frame1806 : portion store 1806 1 := (portion.one (i:=1806) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece1806_0_0
(rest.prepend (a:=140) (n:=140) piece1806_0_140
piece1806_0_280))) (by decide +kernel))
private theorem piece1807_0_0 : part store 1807 0 0 145 = true := by decide +kernel
private theorem piece1807_0_145 : rest store 1807 0 145 = true := by decide +kernel
private theorem frame1807 : portion store 1807 1 := (portion.one (i:=1807) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1807_0_0
piece1807_0_145)) (by decide +kernel))
private theorem frame1808 : portion store 1808 1 := (portion.one (i:=1808) (n:=1) (tailChecks.one (show rest store 1808 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1809 : portion store 1809 1 := (portion.one (i:=1809) (n:=1) (tailChecks.one (show rest store 1809 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1810 : portion store 1810 1 := (portion.one (i:=1810) (n:=1) (tailChecks.one (show rest store 1810 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1811_0_0 : part store 1811 0 0 134 = true := by decide +kernel
private theorem piece1811_0_134 : part store 1811 0 134 135 = true := by decide +kernel
private theorem piece1811_0_269 : rest store 1811 0 269 = true := by decide +kernel
private theorem frame1811 : portion store 1811 1 := (portion.one (i:=1811) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=134) piece1811_0_0
(rest.prepend (a:=134) (n:=135) piece1811_0_134
piece1811_0_269))) (by decide +kernel))
private theorem piece1812_0_0 : part store 1812 0 0 131 = true := by decide +kernel
private theorem piece1812_0_131 : rest store 1812 0 131 = true := by decide +kernel
private theorem frame1812 : portion store 1812 1 := (portion.one (i:=1812) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=131) piece1812_0_0
piece1812_0_131)) (by decide +kernel))
private theorem frame1813 : portion store 1813 1 := (portion.one (i:=1813) (n:=1) (tailChecks.one (show rest store 1813 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1814 : portion store 1814 1 := (portion.one (i:=1814) (n:=1) (tailChecks.one (show rest store 1814 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1815 : portion store 1815 1 := (portion.one (i:=1815) (n:=1) (tailChecks.one (show rest store 1815 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1816 : portion store 1816 1 := (portion.one (i:=1816) (n:=1) (tailChecks.one (show rest store 1816 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1817 : portion store 1817 1 := (portion.one (i:=1817) (n:=1) (tailChecks.one (show rest store 1817 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1818_0_0 : part store 1818 0 0 113 = true := by decide +kernel
private theorem piece1818_0_113 : rest store 1818 0 113 = true := by decide +kernel
private theorem frame1818 : portion store 1818 1 := (portion.one (i:=1818) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=113) piece1818_0_0
piece1818_0_113)) (by decide +kernel))
private theorem piece1819_0_0 : part store 1819 0 0 123 = true := by decide +kernel
private theorem piece1819_0_123 : rest store 1819 0 123 = true := by decide +kernel
private theorem frame1819 : portion store 1819 1 := (portion.one (i:=1819) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=123) piece1819_0_0
piece1819_0_123)) (by decide +kernel))
private theorem piece1820_0_0 : part store 1820 0 0 138 = true := by decide +kernel
private theorem piece1820_0_138 : part store 1820 0 138 139 = true := by decide +kernel
private theorem piece1820_0_277 : part store 1820 0 277 138 = true := by decide +kernel
private theorem piece1820_0_415 : rest store 1820 0 415 = true := by decide +kernel
private theorem frame1820 : portion store 1820 1 := (portion.one (i:=1820) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=138) piece1820_0_0
(rest.prepend (a:=138) (n:=139) piece1820_0_138
(rest.prepend (a:=277) (n:=138) piece1820_0_277
piece1820_0_415)))) (by decide +kernel))
private theorem frame1821 : portion store 1821 1 := (portion.one (i:=1821) (n:=1) (tailChecks.one (show rest store 1821 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1822 : portion store 1822 1 := (portion.one (i:=1822) (n:=1) (tailChecks.one (show rest store 1822 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1823 : portion store 1823 1 := (portion.one (i:=1823) (n:=1) (tailChecks.one (show rest store 1823 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1824 : portion store 1824 1 := (portion.one (i:=1824) (n:=1) (tailChecks.one (show rest store 1824 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1825 : portion store 1825 1 := (portion.one (i:=1825) (n:=1) (tailChecks.one (show rest store 1825 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1826 : portion store 1826 1 := (portion.one (i:=1826) (n:=1) (tailChecks.one (show rest store 1826 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1827 : portion store 1827 1 := (portion.one (i:=1827) (n:=1) (tailChecks.one (show rest store 1827 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1828 : portion store 1828 1 := (portion.one (i:=1828) (n:=1) (tailChecks.one (show rest store 1828 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1829 : portion store 1829 1 := (portion.one (i:=1829) (n:=1) (tailChecks.one (show rest store 1829 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1830 : portion store 1830 1 := (portion.one (i:=1830) (n:=1) (tailChecks.one (show rest store 1830 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1831 : portion store 1831 1 := (portion.one (i:=1831) (n:=1) (tailChecks.one (show rest store 1831 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1832 : portion store 1832 1 := (portion.one (i:=1832) (n:=1) (tailChecks.one (show rest store 1832 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1833 : portion store 1833 1 := (portion.one (i:=1833) (n:=1) (tailChecks.one (show rest store 1833 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1834 : portion store 1834 1 := (portion.one (i:=1834) (n:=1) (tailChecks.one (show rest store 1834 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1835 : portion store 1835 1 := (portion.one (i:=1835) (n:=1) (tailChecks.one (show rest store 1835 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1836 : portion store 1836 1 := (portion.one (i:=1836) (n:=1) (tailChecks.one (show rest store 1836 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1837 : portion store 1837 1 := (portion.one (i:=1837) (n:=1) (tailChecks.one (show rest store 1837 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1838 : portion store 1838 1 := (portion.one (i:=1838) (n:=1) (tailChecks.one (show rest store 1838 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1839 : portion store 1839 1 := (portion.one (i:=1839) (n:=1) (tailChecks.one (show rest store 1839 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1840 : portion store 1840 1 := (portion.one (i:=1840) (n:=1) (tailChecks.one (show rest store 1840 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1841_0_0 : part store 1841 0 0 140 = true := by decide +kernel
private theorem piece1841_0_140 : part store 1841 0 140 140 = true := by decide +kernel
private theorem piece1841_0_280 : rest store 1841 0 280 = true := by decide +kernel
private theorem frame1841 : portion store 1841 1 := (portion.one (i:=1841) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece1841_0_0
(rest.prepend (a:=140) (n:=140) piece1841_0_140
piece1841_0_280))) (by decide +kernel))
private theorem frame1842 : portion store 1842 1 := (portion.one (i:=1842) (n:=1) (tailChecks.one (show rest store 1842 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1843_0_0 : part store 1843 0 0 145 = true := by decide +kernel
private theorem piece1843_0_145 : rest store 1843 0 145 = true := by decide +kernel
private theorem frame1843 : portion store 1843 1 := (portion.one (i:=1843) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1843_0_0
piece1843_0_145)) (by decide +kernel))
private theorem piece1844_0_0 : part store 1844 0 0 151 = true := by decide +kernel
private theorem piece1844_0_151 : rest store 1844 0 151 = true := by decide +kernel
private theorem frame1844 : portion store 1844 1 := (portion.one (i:=1844) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece1844_0_0
piece1844_0_151)) (by decide +kernel))
private theorem frame1845 : portion store 1845 1 := (portion.one (i:=1845) (n:=1) (tailChecks.one (show rest store 1845 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1846 : portion store 1846 1 := (portion.one (i:=1846) (n:=1) (tailChecks.one (show rest store 1846 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1847 : portion store 1847 1 := (portion.one (i:=1847) (n:=1) (tailChecks.one (show rest store 1847 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1848_0_0 : part store 1848 0 0 148 = true := by decide +kernel
private theorem piece1848_0_148 : rest store 1848 0 148 = true := by decide +kernel
private theorem frame1848 : portion store 1848 1 := (portion.one (i:=1848) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=148) piece1848_0_0
piece1848_0_148)) (by decide +kernel))
private theorem piece1849_0_0 : part store 1849 0 0 132 = true := by decide +kernel
private theorem piece1849_0_132 : part store 1849 0 132 132 = true := by decide +kernel
private theorem piece1849_0_264 : rest store 1849 0 264 = true := by decide +kernel
private theorem frame1849 : portion store 1849 1 := (portion.one (i:=1849) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece1849_0_0
(rest.prepend (a:=132) (n:=132) piece1849_0_132
piece1849_0_264))) (by decide +kernel))
private theorem piece1850_0_0 : part store 1850 0 0 132 = true := by decide +kernel
private theorem piece1850_0_132 : part store 1850 0 132 132 = true := by decide +kernel
private theorem piece1850_0_264 : rest store 1850 0 264 = true := by decide +kernel
private theorem frame1850 : portion store 1850 1 := (portion.one (i:=1850) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece1850_0_0
(rest.prepend (a:=132) (n:=132) piece1850_0_132
piece1850_0_264))) (by decide +kernel))
private theorem frame1851 : portion store 1851 1 := (portion.one (i:=1851) (n:=1) (tailChecks.one (show rest store 1851 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1852 : portion store 1852 1 := (portion.one (i:=1852) (n:=1) (tailChecks.one (show rest store 1852 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1853_0_0 : part store 1853 0 0 149 = true := by decide +kernel
private theorem piece1853_0_149 : rest store 1853 0 149 = true := by decide +kernel
private theorem frame1853 : portion store 1853 1 := (portion.one (i:=1853) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=149) piece1853_0_0
piece1853_0_149)) (by decide +kernel))
private theorem frame1854 : portion store 1854 1 := (portion.one (i:=1854) (n:=1) (tailChecks.one (show rest store 1854 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1855 : portion store 1855 1 := (portion.one (i:=1855) (n:=1) (tailChecks.one (show rest store 1855 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1856 : portion store 1856 1 := (portion.one (i:=1856) (n:=1) (tailChecks.one (show rest store 1856 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1857 : portion store 1857 1 := (portion.one (i:=1857) (n:=1) (tailChecks.one (show rest store 1857 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1858 : portion store 1858 1 := (portion.one (i:=1858) (n:=1) (tailChecks.one (show rest store 1858 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1859 : portion store 1859 1 := (portion.one (i:=1859) (n:=1) (tailChecks.one (show rest store 1859 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1860 : portion store 1860 1 := (portion.one (i:=1860) (n:=1) (tailChecks.one (show rest store 1860 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1861_0_0 : part store 1861 0 0 140 = true := by decide +kernel
private theorem piece1861_0_140 : part store 1861 0 140 141 = true := by decide +kernel
private theorem piece1861_0_281 : rest store 1861 0 281 = true := by decide +kernel
private theorem frame1861 : portion store 1861 1 := (portion.one (i:=1861) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece1861_0_0
(rest.prepend (a:=140) (n:=141) piece1861_0_140
piece1861_0_281))) (by decide +kernel))
private theorem piece1862_0_0 : part store 1862 0 0 140 = true := by decide +kernel
private theorem piece1862_0_140 : part store 1862 0 140 141 = true := by decide +kernel
private theorem piece1862_0_281 : rest store 1862 0 281 = true := by decide +kernel
private theorem frame1862 : portion store 1862 1 := (portion.one (i:=1862) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece1862_0_0
(rest.prepend (a:=140) (n:=141) piece1862_0_140
piece1862_0_281))) (by decide +kernel))
private theorem piece1863_0_0 : part store 1863 0 0 142 = true := by decide +kernel
private theorem piece1863_0_142 : part store 1863 0 142 142 = true := by decide +kernel
private theorem piece1863_0_284 : part store 1863 0 284 142 = true := by decide +kernel
private theorem piece1863_0_426 : rest store 1863 0 426 = true := by decide +kernel
private theorem frame1863 : portion store 1863 1 := (portion.one (i:=1863) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1863_0_0
(rest.prepend (a:=142) (n:=142) piece1863_0_142
(rest.prepend (a:=284) (n:=142) piece1863_0_284
piece1863_0_426)))) (by decide +kernel))
private theorem piece1864_0_0 : part store 1864 0 0 152 = true := by decide +kernel
private theorem piece1864_0_152 : rest store 1864 0 152 = true := by decide +kernel
private theorem frame1864 : portion store 1864 1 := (portion.one (i:=1864) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece1864_0_0
piece1864_0_152)) (by decide +kernel))
private theorem frame1865 : portion store 1865 1 := (portion.one (i:=1865) (n:=1) (tailChecks.one (show rest store 1865 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1866 : portion store 1866 1 := (portion.one (i:=1866) (n:=1) (tailChecks.one (show rest store 1866 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1867 : portion store 1867 1 := (portion.one (i:=1867) (n:=1) (tailChecks.one (show rest store 1867 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1868 : portion store 1868 1 := (portion.one (i:=1868) (n:=1) (tailChecks.one (show rest store 1868 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1869_0_0 : part store 1869 0 0 140 = true := by decide +kernel
private theorem piece1869_0_140 : part store 1869 0 140 141 = true := by decide +kernel
private theorem piece1869_0_281 : rest store 1869 0 281 = true := by decide +kernel
private theorem frame1869 : portion store 1869 1 := (portion.one (i:=1869) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece1869_0_0
(rest.prepend (a:=140) (n:=141) piece1869_0_140
piece1869_0_281))) (by decide +kernel))
private theorem piece1870_0_0 : part store 1870 0 0 142 = true := by decide +kernel
private theorem piece1870_0_142 : part store 1870 0 142 142 = true := by decide +kernel
private theorem piece1870_0_284 : part store 1870 0 284 142 = true := by decide +kernel
private theorem piece1870_0_426 : rest store 1870 0 426 = true := by decide +kernel
private theorem frame1870 : portion store 1870 1 := (portion.one (i:=1870) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1870_0_0
(rest.prepend (a:=142) (n:=142) piece1870_0_142
(rest.prepend (a:=284) (n:=142) piece1870_0_284
piece1870_0_426)))) (by decide +kernel))
private theorem piece1871_0_0 : part store 1871 0 0 150 = true := by decide +kernel
private theorem piece1871_0_150 : rest store 1871 0 150 = true := by decide +kernel
private theorem frame1871 : portion store 1871 1 := (portion.one (i:=1871) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1871_0_0
piece1871_0_150)) (by decide +kernel))
private theorem frame1872 : portion store 1872 1 := (portion.one (i:=1872) (n:=1) (tailChecks.one (show rest store 1872 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1873 : portion store 1873 1 := (portion.one (i:=1873) (n:=1) (tailChecks.one (show rest store 1873 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1874 : portion store 1874 1 := (portion.one (i:=1874) (n:=1) (tailChecks.one (show rest store 1874 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1875 : portion store 1875 1 := (portion.one (i:=1875) (n:=1) (tailChecks.one (show rest store 1875 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1876_0_0 : part store 1876 0 0 132 = true := by decide +kernel
private theorem piece1876_0_132 : part store 1876 0 132 133 = true := by decide +kernel
private theorem piece1876_0_265 : rest store 1876 0 265 = true := by decide +kernel
private theorem frame1876 : portion store 1876 1 := (portion.one (i:=1876) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece1876_0_0
(rest.prepend (a:=132) (n:=133) piece1876_0_132
piece1876_0_265))) (by decide +kernel))
private theorem piece1877_0_0 : part store 1877 0 0 142 = true := by decide +kernel
private theorem piece1877_0_142 : part store 1877 0 142 142 = true := by decide +kernel
private theorem piece1877_0_284 : part store 1877 0 284 142 = true := by decide +kernel
private theorem piece1877_0_426 : rest store 1877 0 426 = true := by decide +kernel
private theorem frame1877 : portion store 1877 1 := (portion.one (i:=1877) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1877_0_0
(rest.prepend (a:=142) (n:=142) piece1877_0_142
(rest.prepend (a:=284) (n:=142) piece1877_0_284
piece1877_0_426)))) (by decide +kernel))
private theorem piece1878_0_0 : part store 1878 0 0 152 = true := by decide +kernel
private theorem piece1878_0_152 : rest store 1878 0 152 = true := by decide +kernel
private theorem frame1878 : portion store 1878 1 := (portion.one (i:=1878) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece1878_0_0
piece1878_0_152)) (by decide +kernel))
private theorem frame1879 : portion store 1879 1 := (portion.one (i:=1879) (n:=1) (tailChecks.one (show rest store 1879 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1880 : portion store 1880 1 := (portion.one (i:=1880) (n:=1) (tailChecks.one (show rest store 1880 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1881 : portion store 1881 1 := (portion.one (i:=1881) (n:=1) (tailChecks.one (show rest store 1881 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1882 : portion store 1882 1 := (portion.one (i:=1882) (n:=1) (tailChecks.one (show rest store 1882 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1883_0_0 : part store 1883 0 0 132 = true := by decide +kernel
private theorem piece1883_0_132 : part store 1883 0 132 133 = true := by decide +kernel
private theorem piece1883_0_265 : rest store 1883 0 265 = true := by decide +kernel
private theorem frame1883 : portion store 1883 1 := (portion.one (i:=1883) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece1883_0_0
(rest.prepend (a:=132) (n:=133) piece1883_0_132
piece1883_0_265))) (by decide +kernel))
private theorem piece1884_0_0 : part store 1884 0 0 142 = true := by decide +kernel
private theorem piece1884_0_142 : part store 1884 0 142 142 = true := by decide +kernel
private theorem piece1884_0_284 : part store 1884 0 284 142 = true := by decide +kernel
private theorem piece1884_0_426 : rest store 1884 0 426 = true := by decide +kernel
private theorem frame1884 : portion store 1884 1 := (portion.one (i:=1884) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1884_0_0
(rest.prepend (a:=142) (n:=142) piece1884_0_142
(rest.prepend (a:=284) (n:=142) piece1884_0_284
piece1884_0_426)))) (by decide +kernel))
private theorem piece1885_0_0 : part store 1885 0 0 152 = true := by decide +kernel
private theorem piece1885_0_152 : rest store 1885 0 152 = true := by decide +kernel
private theorem piece1885_1_0 : part store 1885 1 0 152 = true := by decide +kernel
private theorem piece1885_1_152 : rest store 1885 1 152 = true := by decide +kernel
private theorem frame1885 : portion store 1885 1 := (portion.one (i:=1885) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=152) piece1885_0_0
piece1885_0_152))
(tailChecks.one (rest.prepend (a:=0) (n:=152) piece1885_1_0
piece1885_1_152))) (by decide +kernel))
private theorem piece1886_0_0 : rest store 1886 0 0 = true := by decide +kernel
private theorem piece1886_1_0 : rest store 1886 1 0 = true := by decide +kernel
private theorem frame1886 : portion store 1886 1 := (portion.one (i:=1886) (n:=2) (tailChecks.join
(tailChecks.one piece1886_0_0)
(tailChecks.one piece1886_1_0)) (by decide +kernel))
private theorem frame1887 : portion store 1887 1 := (portion.one (i:=1887) (n:=1) (tailChecks.one (show rest store 1887 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1888 : portion store 1888 1 := (portion.one (i:=1888) (n:=1) (tailChecks.one (show rest store 1888 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1889 : portion store 1889 1 := (portion.one (i:=1889) (n:=1) (tailChecks.one (show rest store 1889 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1890 : portion store 1890 1 := (portion.one (i:=1890) (n:=1) (tailChecks.one (show rest store 1890 0 0 = true from by decide +kernel)) (by decide +kernel))
theorem part21 : portion store 1782 109 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1782
(portion.join
frame1783
frame1784))
(portion.join
frame1785
(portion.join
frame1786
frame1787)))
(portion.join
(portion.join
frame1788
(portion.join
frame1789
frame1790))
(portion.join
(portion.join
frame1791
frame1792)
(portion.join
frame1793
frame1794))))
(portion.join
(portion.join
(portion.join
frame1795
(portion.join
frame1796
frame1797))
(portion.join
(portion.join
frame1798
frame1799)
(portion.join
frame1800
frame1801)))
(portion.join
(portion.join
frame1802
(portion.join
frame1803
frame1804))
(portion.join
(portion.join
frame1805
frame1806)
(portion.join
frame1807
frame1808)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1809
(portion.join
frame1810
frame1811))
(portion.join
frame1812
(portion.join
frame1813
frame1814)))
(portion.join
(portion.join
frame1815
(portion.join
frame1816
frame1817))
(portion.join
(portion.join
frame1818
frame1819)
(portion.join
frame1820
frame1821))))
(portion.join
(portion.join
(portion.join
frame1822
(portion.join
frame1823
frame1824))
(portion.join
(portion.join
frame1825
frame1826)
(portion.join
frame1827
frame1828)))
(portion.join
(portion.join
frame1829
(portion.join
frame1830
frame1831))
(portion.join
(portion.join
frame1832
frame1833)
(portion.join
frame1834
frame1835))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1836
(portion.join
frame1837
frame1838))
(portion.join
frame1839
(portion.join
frame1840
frame1841)))
(portion.join
(portion.join
frame1842
(portion.join
frame1843
frame1844))
(portion.join
(portion.join
frame1845
frame1846)
(portion.join
frame1847
frame1848))))
(portion.join
(portion.join
(portion.join
frame1849
(portion.join
frame1850
frame1851))
(portion.join
(portion.join
frame1852
frame1853)
(portion.join
frame1854
frame1855)))
(portion.join
(portion.join
frame1856
(portion.join
frame1857
frame1858))
(portion.join
(portion.join
frame1859
frame1860)
(portion.join
frame1861
frame1862)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1863
(portion.join
frame1864
frame1865))
(portion.join
(portion.join
frame1866
frame1867)
(portion.join
frame1868
frame1869)))
(portion.join
(portion.join
frame1870
(portion.join
frame1871
frame1872))
(portion.join
(portion.join
frame1873
frame1874)
(portion.join
frame1875
frame1876))))
(portion.join
(portion.join
(portion.join
frame1877
(portion.join
frame1878
frame1879))
(portion.join
(portion.join
frame1880
frame1881)
(portion.join
frame1882
frame1883)))
(portion.join
(portion.join
frame1884
(portion.join
frame1885
frame1886))
(portion.join
(portion.join
frame1887
frame1888)
(portion.join
frame1889
frame1890)))))))
end SquareFreeLists.QueryBatch
