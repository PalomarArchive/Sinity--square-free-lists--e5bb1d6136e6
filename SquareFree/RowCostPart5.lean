module

public import SquareFree.RowCostPart5Chunk2

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
private theorem rowPiece23552 : Interval 23552 23648 := by
  have h : segment 23552 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece23648 : Interval 23648 23744 := by
  have h : segment 23648 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece23744 : Interval 23744 23840 := by
  have h : segment 23744 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece23840 : Interval 23840 23936 := by
  have h : segment 23840 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece23936 : Interval 23936 24032 := by
  have h : segment 23936 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece24032 : Interval 24032 24064 := by
  have h : segment 24032 32 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece23552 : Interval 23552 24064 := (join rowPiece23552 (join rowPiece23648 (join rowPiece23744 (join rowPiece23840 (join rowPiece23936 rowPiece24032)))))

private theorem rowPiece24064 : Interval 24064 24160 := by
  have h : segment 24064 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece24160 : Interval 24160 24256 := by
  have h : segment 24160 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece24256 : Interval 24256 24352 := by
  have h : segment 24256 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece24352 : Interval 24352 24448 := by
  have h : segment 24352 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece24448 : Interval 24448 24544 := by
  have h : segment 24448 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece24544 : Interval 24544 24576 := by
  have h : segment 24544 32 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece24064 : Interval 24064 24576 := (join rowPiece24064 (join rowPiece24160 (join rowPiece24256 (join rowPiece24352 (join rowPiece24448 rowPiece24544)))))


end SquareFreeLists.RowCost
