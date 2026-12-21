module

public import SquareFree.RowCostPart2Chunk0

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
theorem piece9216 : Interval 9216 9728 := by
  have h : segment 9216 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece9728 : Interval 9728 10240 := by
  have h : segment 9728 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

end SquareFreeLists.RowCost
