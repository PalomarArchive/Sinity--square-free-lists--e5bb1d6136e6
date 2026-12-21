module

public import SquareFree.RowCostPart4

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
private theorem rowPiece20480 : Interval 20480 20576 := by
  have h : segment 20480 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece20576 : Interval 20576 20672 := by
  have h : segment 20576 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece20672 : Interval 20672 20768 := by
  have h : segment 20672 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece20768 : Interval 20768 20864 := by
  have h : segment 20768 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece20864 : Interval 20864 20960 := by
  have h : segment 20864 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece20960 : Interval 20960 20992 := by
  have h : segment 20960 32 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece20480 : Interval 20480 20992 := (join rowPiece20480 (join rowPiece20576 (join rowPiece20672 (join rowPiece20768 (join rowPiece20864 rowPiece20960)))))

private theorem rowPiece20992 : Interval 20992 21088 := by
  have h : segment 20992 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece21088 : Interval 21088 21184 := by
  have h : segment 21088 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece21184 : Interval 21184 21280 := by
  have h : segment 21184 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece21280 : Interval 21280 21376 := by
  have h : segment 21280 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece21376 : Interval 21376 21472 := by
  have h : segment 21376 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece21472 : Interval 21472 21504 := by
  have h : segment 21472 32 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece20992 : Interval 20992 21504 := (join rowPiece20992 (join rowPiece21088 (join rowPiece21184 (join rowPiece21280 (join rowPiece21376 rowPiece21472)))))

end SquareFreeLists.RowCost
