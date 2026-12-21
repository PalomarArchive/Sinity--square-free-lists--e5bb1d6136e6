module

public import SquareFree.RowCostPart4Chunk2

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
private theorem rowPiece19456 : Interval 19456 19552 := by
  have h : segment 19456 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece19552 : Interval 19552 19648 := by
  have h : segment 19552 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece19648 : Interval 19648 19744 := by
  have h : segment 19648 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece19744 : Interval 19744 19840 := by
  have h : segment 19744 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece19840 : Interval 19840 19936 := by
  have h : segment 19840 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece19936 : Interval 19936 19968 := by
  have h : segment 19936 32 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece19456 : Interval 19456 19968 := (join rowPiece19456 (join rowPiece19552 (join rowPiece19648 (join rowPiece19744 (join rowPiece19840 rowPiece19936)))))

private theorem rowPiece19968 : Interval 19968 20064 := by
  have h : segment 19968 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece20064 : Interval 20064 20160 := by
  have h : segment 20064 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece20160 : Interval 20160 20256 := by
  have h : segment 20160 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece20256 : Interval 20256 20352 := by
  have h : segment 20256 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece20352 : Interval 20352 20448 := by
  have h : segment 20352 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece20448 : Interval 20448 20480 := by
  have h : segment 20448 32 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece19968 : Interval 19968 20480 := (join rowPiece19968 (join rowPiece20064 (join rowPiece20160 (join rowPiece20256 (join rowPiece20352 rowPiece20448)))))


end SquareFreeLists.RowCost
