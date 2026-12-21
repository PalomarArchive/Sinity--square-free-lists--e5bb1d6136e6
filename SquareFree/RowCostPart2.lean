module

public import SquareFree.RowCostPart2Chunk2

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
theorem piece11264 : Interval 11264 11776 := by
  have h : segment 11264 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece11776 : Interval 11776 12288 := by
  have h : segment 11776 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu


end SquareFreeLists.RowCost
