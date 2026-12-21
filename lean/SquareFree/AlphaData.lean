import SquareFree.Values
import SquareFree.Alpha0
import SquareFree.Alpha1
import SquareFree.Alpha2
import SquareFree.Alpha3
import SquareFree.Alpha4
import SquareFree.Alpha5
import SquareFree.Alpha6
import SquareFree.Alpha7
import SquareFree.Alpha8
import SquareFree.Alpha9
import SquareFree.Alpha10
import SquareFree.Alpha11
import SquareFree.Alpha12
import SquareFree.Alpha13
import SquareFree.Alpha14
import SquareFree.Alpha15
import SquareFree.Alpha16
import SquareFree.Alpha17
import SquareFree.Alpha18
import SquareFree.Alpha19
import SquareFree.Alpha20
import SquareFree.Alpha21
import SquareFree.Alpha22
import SquareFree.Alpha23
import SquareFree.Alpha24
import SquareFree.Alpha25
import SquareFree.Alpha26
import SquareFree.Alpha27
import SquareFree.Alpha28
import SquareFree.Alpha29
import SquareFree.Alpha30
import SquareFree.Alpha31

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
