module

public import SquareFree.RowCostPart5Chunk1

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
private theorem rowPiece22528 : Interval 22528 22624 := by
  have h : segment 22528 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece22624 : Interval 22624 22720 := by
  have h : segment 22624 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece22720 : Interval 22720 22816 := by
  have h : segment 22720 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece22816 : Interval 22816 22912 := by
  have h : segment 22816 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece22912 : Interval 22912 23008 := by
  have h : segment 22912 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece23008 : Interval 23008 23040 := by
  have h : segment 23008 32 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece22528 : Interval 22528 23040 := (join rowPiece22528 (join rowPiece22624 (join rowPiece22720 (join rowPiece22816 (join rowPiece22912 rowPiece23008)))))

private theorem rowPiece23040 : Interval 23040 23136 := by
  have h : segment 23040 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece23136 : Interval 23136 23232 := by
  have h : segment 23136 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece23232 : Interval 23232 23328 := by
  have h : segment 23232 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece23328 : Interval 23328 23424 := by
  have h : segment 23328 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece23424 : Interval 23424 23520 := by
  have h : segment 23424 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece23520 : Interval 23520 23552 := by
  have h : segment 23520 32 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece23040 : Interval 23040 23552 := (join rowPiece23040 (join rowPiece23136 (join rowPiece23232 (join rowPiece23328 (join rowPiece23424 rowPiece23520)))))

end SquareFreeLists.RowCost
