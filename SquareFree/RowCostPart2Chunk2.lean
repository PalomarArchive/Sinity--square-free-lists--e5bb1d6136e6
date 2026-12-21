module

public import SquareFree.RowCostPart2Chunk1

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
theorem piece10240 : Interval 10240 10752 := by
  have h : segment 10240 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece10752 : Interval 10752 11264 := by
  have h : segment 10752 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

end SquareFreeLists.RowCost
