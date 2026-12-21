module

public import SquareFree.RowCostPart6Chunk2

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
private theorem rowPiece27648 : Interval 27648 27744 := by
  have h : segment 27648 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece27744 : Interval 27744 27840 := by
  have h : segment 27744 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece27840 : Interval 27840 27936 := by
  have h : segment 27840 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece27936 : Interval 27936 27965 := by
  have h : segment 27936 29 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece27648 : Interval 27648 27965 := (join rowPiece27648 (join rowPiece27744 (join rowPiece27840 rowPiece27936)))


end SquareFreeLists.RowCost
