module

public import SquareFree.RowCostPart5

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
private theorem rowPiece24576 : Interval 24576 24672 := by
  have h : segment 24576 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece24672 : Interval 24672 24768 := by
  have h : segment 24672 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece24768 : Interval 24768 24864 := by
  have h : segment 24768 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece24864 : Interval 24864 24960 := by
  have h : segment 24864 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece24960 : Interval 24960 25056 := by
  have h : segment 24960 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece25056 : Interval 25056 25088 := by
  have h : segment 25056 32 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece24576 : Interval 24576 25088 := (join rowPiece24576 (join rowPiece24672 (join rowPiece24768 (join rowPiece24864 (join rowPiece24960 rowPiece25056)))))

private theorem rowPiece25088 : Interval 25088 25184 := by
  have h : segment 25088 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece25184 : Interval 25184 25280 := by
  have h : segment 25184 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece25280 : Interval 25280 25376 := by
  have h : segment 25280 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece25376 : Interval 25376 25472 := by
  have h : segment 25376 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece25472 : Interval 25472 25568 := by
  have h : segment 25472 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece25568 : Interval 25568 25600 := by
  have h : segment 25568 32 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece25088 : Interval 25088 25600 := (join rowPiece25088 (join rowPiece25184 (join rowPiece25280 (join rowPiece25376 (join rowPiece25472 rowPiece25568)))))

end SquareFreeLists.RowCost
