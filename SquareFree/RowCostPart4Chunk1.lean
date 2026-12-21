module

public import SquareFree.RowCostPart4Chunk0

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
theorem piece17408 : Interval 17408 17920 := by
  have h : segment 17408 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece17920 : Interval 17920 18432 := by
  have h : segment 17920 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

end SquareFreeLists.RowCost
