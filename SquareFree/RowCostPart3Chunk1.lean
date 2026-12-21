module

public import SquareFree.RowCostPart3Chunk0

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
theorem piece13312 : Interval 13312 13824 := by
  have h : segment 13312 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece13824 : Interval 13824 14336 := by
  have h : segment 13824 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

end SquareFreeLists.RowCost
