module

public import SquareFree.RowCostPart3Chunk1

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
theorem piece14336 : Interval 14336 14848 := by
  have h : segment 14336 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece14848 : Interval 14848 15360 := by
  have h : segment 14848 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

end SquareFreeLists.RowCost
