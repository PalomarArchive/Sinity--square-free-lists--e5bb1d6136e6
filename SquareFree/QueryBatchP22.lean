module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece1891_0_0 : part store 1891 0 0 145 = true := by decide +kernel
private theorem piece1891_0_145 : part store 1891 0 145 145 = true := by decide +kernel
private theorem piece1891_0_290 : rest store 1891 0 290 = true := by decide +kernel
private theorem piece1891_1_0 : part store 1891 1 0 145 = true := by decide +kernel
private theorem piece1891_1_145 : part store 1891 1 145 145 = true := by decide +kernel
private theorem piece1891_1_290 : rest store 1891 1 290 = true := by decide +kernel
private theorem frame1891 : portion store 1891 1 := (portion.one (i:=1891) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece1891_0_0
(rest.prepend (a:=145) (n:=145) piece1891_0_145
piece1891_0_290)))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece1891_1_0
(rest.prepend (a:=145) (n:=145) piece1891_1_145
piece1891_1_290)))) (by decide +kernel))
private theorem piece1892_0_0 : part store 1892 0 0 145 = true := by decide +kernel
private theorem piece1892_0_145 : part store 1892 0 145 145 = true := by decide +kernel
private theorem piece1892_0_290 : rest store 1892 0 290 = true := by decide +kernel
private theorem piece1892_1_0 : part store 1892 1 0 145 = true := by decide +kernel
private theorem piece1892_1_145 : part store 1892 1 145 145 = true := by decide +kernel
private theorem piece1892_1_290 : rest store 1892 1 290 = true := by decide +kernel
private theorem frame1892 : portion store 1892 1 := (portion.one (i:=1892) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece1892_0_0
(rest.prepend (a:=145) (n:=145) piece1892_0_145
piece1892_0_290)))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece1892_1_0
(rest.prepend (a:=145) (n:=145) piece1892_1_145
piece1892_1_290)))) (by decide +kernel))
private theorem piece1893_0_0 : part store 1893 0 0 142 = true := by decide +kernel
private theorem piece1893_0_142 : part store 1893 0 142 142 = true := by decide +kernel
private theorem piece1893_0_284 : part store 1893 0 284 142 = true := by decide +kernel
private theorem piece1893_0_426 : rest store 1893 0 426 = true := by decide +kernel
private theorem piece1893_1_0 : part store 1893 1 0 142 = true := by decide +kernel
private theorem piece1893_1_142 : part store 1893 1 142 142 = true := by decide +kernel
private theorem piece1893_1_284 : part store 1893 1 284 142 = true := by decide +kernel
private theorem piece1893_1_426 : rest store 1893 1 426 = true := by decide +kernel
private theorem frame1893 : portion store 1893 1 := (portion.one (i:=1893) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=142) piece1893_0_0
(rest.prepend (a:=142) (n:=142) piece1893_0_142
(rest.prepend (a:=284) (n:=142) piece1893_0_284
piece1893_0_426))))
(tailChecks.one (rest.prepend (a:=0) (n:=142) piece1893_1_0
(rest.prepend (a:=142) (n:=142) piece1893_1_142
(rest.prepend (a:=284) (n:=142) piece1893_1_284
piece1893_1_426))))) (by decide +kernel))
private theorem piece1894_0_0 : part store 1894 0 0 152 = true := by decide +kernel
private theorem piece1894_0_152 : rest store 1894 0 152 = true := by decide +kernel
private theorem piece1894_1_0 : part store 1894 1 0 152 = true := by decide +kernel
private theorem piece1894_1_152 : rest store 1894 1 152 = true := by decide +kernel
private theorem frame1894 : portion store 1894 1 := (portion.one (i:=1894) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=152) piece1894_0_0
piece1894_0_152))
(tailChecks.one (rest.prepend (a:=0) (n:=152) piece1894_1_0
piece1894_1_152))) (by decide +kernel))
private theorem piece1895_0_0 : rest store 1895 0 0 = true := by decide +kernel
private theorem piece1895_1_0 : rest store 1895 1 0 = true := by decide +kernel
private theorem frame1895 : portion store 1895 1 := (portion.one (i:=1895) (n:=2) (tailChecks.join
(tailChecks.one piece1895_0_0)
(tailChecks.one piece1895_1_0)) (by decide +kernel))
private theorem frame1896 : portion store 1896 1 := (portion.one (i:=1896) (n:=1) (tailChecks.one (show rest store 1896 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1897 : portion store 1897 1 := (portion.one (i:=1897) (n:=1) (tailChecks.one (show rest store 1897 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1898_0_0 : rest store 1898 0 0 = true := by decide +kernel
private theorem piece1898_1_0 : rest store 1898 1 0 = true := by decide +kernel
private theorem frame1898 : portion store 1898 1 := (portion.one (i:=1898) (n:=2) (tailChecks.join
(tailChecks.one piece1898_0_0)
(tailChecks.one piece1898_1_0)) (by decide +kernel))
private theorem piece1899_0_0 : part store 1899 0 0 145 = true := by decide +kernel
private theorem piece1899_0_145 : part store 1899 0 145 145 = true := by decide +kernel
private theorem piece1899_0_290 : rest store 1899 0 290 = true := by decide +kernel
private theorem frame1899 : portion store 1899 1 := (portion.one (i:=1899) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1899_0_0
(rest.prepend (a:=145) (n:=145) piece1899_0_145
piece1899_0_290))) (by decide +kernel))
private theorem piece1900_0_0 : part store 1900 0 0 142 = true := by decide +kernel
private theorem piece1900_0_142 : part store 1900 0 142 142 = true := by decide +kernel
private theorem piece1900_0_284 : part store 1900 0 284 142 = true := by decide +kernel
private theorem piece1900_0_426 : rest store 1900 0 426 = true := by decide +kernel
private theorem frame1900 : portion store 1900 1 := (portion.one (i:=1900) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1900_0_0
(rest.prepend (a:=142) (n:=142) piece1900_0_142
(rest.prepend (a:=284) (n:=142) piece1900_0_284
piece1900_0_426)))) (by decide +kernel))
private theorem piece1901_0_0 : part store 1901 0 0 150 = true := by decide +kernel
private theorem piece1901_0_150 : rest store 1901 0 150 = true := by decide +kernel
private theorem frame1901 : portion store 1901 1 := (portion.one (i:=1901) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1901_0_0
piece1901_0_150)) (by decide +kernel))
private theorem frame1902 : portion store 1902 1 := (portion.one (i:=1902) (n:=1) (tailChecks.one (show rest store 1902 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1903 : portion store 1903 1 := (portion.one (i:=1903) (n:=1) (tailChecks.one (show rest store 1903 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1904 : portion store 1904 1 := (portion.one (i:=1904) (n:=1) (tailChecks.one (show rest store 1904 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1905 : portion store 1905 1 := (portion.one (i:=1905) (n:=1) (tailChecks.one (show rest store 1905 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1906_0_0 : part store 1906 0 0 142 = true := by decide +kernel
private theorem piece1906_0_142 : part store 1906 0 142 142 = true := by decide +kernel
private theorem piece1906_0_284 : part store 1906 0 284 142 = true := by decide +kernel
private theorem piece1906_0_426 : rest store 1906 0 426 = true := by decide +kernel
private theorem frame1906 : portion store 1906 1 := (portion.one (i:=1906) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1906_0_0
(rest.prepend (a:=142) (n:=142) piece1906_0_142
(rest.prepend (a:=284) (n:=142) piece1906_0_284
piece1906_0_426)))) (by decide +kernel))
private theorem piece1907_0_0 : part store 1907 0 0 152 = true := by decide +kernel
private theorem piece1907_0_152 : rest store 1907 0 152 = true := by decide +kernel
private theorem frame1907 : portion store 1907 1 := (portion.one (i:=1907) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece1907_0_0
piece1907_0_152)) (by decide +kernel))
private theorem frame1908 : portion store 1908 1 := (portion.one (i:=1908) (n:=1) (tailChecks.one (show rest store 1908 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1909 : portion store 1909 1 := (portion.one (i:=1909) (n:=1) (tailChecks.one (show rest store 1909 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1910 : portion store 1910 1 := (portion.one (i:=1910) (n:=1) (tailChecks.one (show rest store 1910 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1911 : portion store 1911 1 := (portion.one (i:=1911) (n:=1) (tailChecks.one (show rest store 1911 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1912_0_0 : part store 1912 0 0 150 = true := by decide +kernel
private theorem piece1912_0_150 : rest store 1912 0 150 = true := by decide +kernel
private theorem frame1912 : portion store 1912 1 := (portion.one (i:=1912) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1912_0_0
piece1912_0_150)) (by decide +kernel))
private theorem frame1913 : portion store 1913 1 := (portion.one (i:=1913) (n:=1) (tailChecks.one (show rest store 1913 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1914 : portion store 1914 1 := (portion.one (i:=1914) (n:=1) (tailChecks.one (show rest store 1914 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1915 : portion store 1915 1 := (portion.one (i:=1915) (n:=1) (tailChecks.one (show rest store 1915 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1916_0_0 : part store 1916 0 0 145 = true := by decide +kernel
private theorem piece1916_0_145 : part store 1916 0 145 145 = true := by decide +kernel
private theorem piece1916_0_290 : rest store 1916 0 290 = true := by decide +kernel
private theorem piece1916_1_0 : part store 1916 1 0 145 = true := by decide +kernel
private theorem piece1916_1_145 : part store 1916 1 145 145 = true := by decide +kernel
private theorem piece1916_1_290 : rest store 1916 1 290 = true := by decide +kernel
private theorem frame1916 : portion store 1916 1 := (portion.one (i:=1916) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece1916_0_0
(rest.prepend (a:=145) (n:=145) piece1916_0_145
piece1916_0_290)))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece1916_1_0
(rest.prepend (a:=145) (n:=145) piece1916_1_145
piece1916_1_290)))) (by decide +kernel))
private theorem piece1917_0_0 : part store 1917 0 0 142 = true := by decide +kernel
private theorem piece1917_0_142 : part store 1917 0 142 142 = true := by decide +kernel
private theorem piece1917_0_284 : part store 1917 0 284 142 = true := by decide +kernel
private theorem piece1917_0_426 : rest store 1917 0 426 = true := by decide +kernel
private theorem piece1917_1_0 : part store 1917 1 0 142 = true := by decide +kernel
private theorem piece1917_1_142 : part store 1917 1 142 142 = true := by decide +kernel
private theorem piece1917_1_284 : part store 1917 1 284 142 = true := by decide +kernel
private theorem piece1917_1_426 : rest store 1917 1 426 = true := by decide +kernel
private theorem frame1917 : portion store 1917 1 := (portion.one (i:=1917) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=142) piece1917_0_0
(rest.prepend (a:=142) (n:=142) piece1917_0_142
(rest.prepend (a:=284) (n:=142) piece1917_0_284
piece1917_0_426))))
(tailChecks.one (rest.prepend (a:=0) (n:=142) piece1917_1_0
(rest.prepend (a:=142) (n:=142) piece1917_1_142
(rest.prepend (a:=284) (n:=142) piece1917_1_284
piece1917_1_426))))) (by decide +kernel))
private theorem piece1918_0_0 : part store 1918 0 0 145 = true := by decide +kernel
private theorem piece1918_0_145 : part store 1918 0 145 145 = true := by decide +kernel
private theorem piece1918_0_290 : rest store 1918 0 290 = true := by decide +kernel
private theorem frame1918 : portion store 1918 1 := (portion.one (i:=1918) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1918_0_0
(rest.prepend (a:=145) (n:=145) piece1918_0_145
piece1918_0_290))) (by decide +kernel))
theorem part22 : portion store 1891 28 := (portion.join
(portion.join
(portion.join
(portion.join
frame1891
(portion.join
frame1892
frame1893))
(portion.join
(portion.join
frame1894
frame1895)
(portion.join
frame1896
frame1897)))
(portion.join
(portion.join
frame1898
(portion.join
frame1899
frame1900))
(portion.join
(portion.join
frame1901
frame1902)
(portion.join
frame1903
frame1904))))
(portion.join
(portion.join
(portion.join
frame1905
(portion.join
frame1906
frame1907))
(portion.join
(portion.join
frame1908
frame1909)
(portion.join
frame1910
frame1911)))
(portion.join
(portion.join
frame1912
(portion.join
frame1913
frame1914))
(portion.join
(portion.join
frame1915
frame1916)
(portion.join
frame1917
frame1918)))))
end SquareFreeLists.QueryBatch
