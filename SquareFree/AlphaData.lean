module

public import SquareFree.Values
public import SquareFree.Alpha0
public import SquareFree.Alpha1
public import SquareFree.Alpha2
public import SquareFree.Alpha3
public import SquareFree.Alpha4
public import SquareFree.Alpha5
public import SquareFree.Alpha6
public import SquareFree.Alpha7
public import SquareFree.Alpha8
public import SquareFree.Alpha9
public import SquareFree.Alpha10
public import SquareFree.Alpha11
public import SquareFree.Alpha12
public import SquareFree.Alpha13
public import SquareFree.Alpha14
public import SquareFree.Alpha15
public import SquareFree.Alpha16
public import SquareFree.Alpha17
public import SquareFree.Alpha18
public import SquareFree.Alpha19
public import SquareFree.Alpha20
public import SquareFree.Alpha21
public import SquareFree.Alpha22
public import SquareFree.Alpha23
public import SquareFree.Alpha24
public import SquareFree.Alpha25
public import SquareFree.Alpha26
public import SquareFree.Alpha27
public import SquareFree.Alpha28
public import SquareFree.Alpha29
public import SquareFree.Alpha30
public import SquareFree.Alpha31

@[expose] public section

namespace SquareFreeLists.Bank
open GraphDag
noncomputable def rawAlpha : ℕ → ℕ := (branchAt 8192 (branchAt 4096 (branchAt 2048 (branchAt 1024 (branchAt 512 aPage0
 aPage1)
 (branchAt 1536 aPage2
 aPage3))
 (branchAt 3072 (branchAt 2560 aPage4
 aPage5)
 (branchAt 3584 aPage6
 aPage7)))
 (branchAt 6144 (branchAt 5120 (branchAt 4608 aPage8
 aPage9)
 (branchAt 5632 aPage10
 aPage11))
 (branchAt 7168 (branchAt 6656 aPage12
 aPage13)
 (branchAt 7680 aPage14
 aPage15))))
 (branchAt 12288 (branchAt 10240 (branchAt 9216 (branchAt 8704 aPage16
 aPage17)
 (branchAt 9728 aPage18
 aPage19))
 (branchAt 11264 (branchAt 10752 aPage20
 aPage21)
 (branchAt 11776 aPage22
 aPage23)))
 (branchAt 14336 (branchAt 13312 (branchAt 12800 aPage24
 aPage25)
 (branchAt 13824 aPage26
 aPage27))
 (branchAt 15360 (branchAt 14848 aPage28
 aPage29)
 (branchAt 15872 aPage30
 aPage31)))))
end SquareFreeLists.Bank
