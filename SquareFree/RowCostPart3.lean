module

public import SquareFree.RowCostPart3Chunk2

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
theorem piece15360 : Interval 15360 15872 := by
  have h : segment 15360 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece15872 : Interval 15872 16384 := by
  have h : segment 15872 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu


end SquareFreeLists.RowCost
