module

public import SquareFree.RowCostPart1

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
theorem piece8192 : Interval 8192 8704 := by
  have h : segment 8192 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece8704 : Interval 8704 9216 := by
  have h : segment 8704 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

end SquareFreeLists.RowCost
