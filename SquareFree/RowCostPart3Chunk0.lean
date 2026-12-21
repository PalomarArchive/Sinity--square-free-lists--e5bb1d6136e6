module

public import SquareFree.RowCostPart2

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
theorem piece12288 : Interval 12288 12800 := by
  have h : segment 12288 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece12800 : Interval 12800 13312 := by
  have h : segment 12800 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

end SquareFreeLists.RowCost
