module

public import SquareFree.RowCostPart3

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
theorem piece16384 : Interval 16384 16896 := by
  have h : segment 16384 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece16896 : Interval 16896 17408 := by
  have h : segment 16896 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

end SquareFreeLists.RowCost
