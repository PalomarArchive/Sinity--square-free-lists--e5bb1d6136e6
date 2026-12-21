module

public import SquareFree.RowCostPart5Chunk0

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
private theorem rowPiece21504 : Interval 21504 21600 := by
  have h : segment 21504 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece21600 : Interval 21600 21696 := by
  have h : segment 21600 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece21696 : Interval 21696 21792 := by
  have h : segment 21696 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece21792 : Interval 21792 21888 := by
  have h : segment 21792 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece21888 : Interval 21888 21984 := by
  have h : segment 21888 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece21984 : Interval 21984 22016 := by
  have h : segment 21984 32 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece21504 : Interval 21504 22016 := (join rowPiece21504 (join rowPiece21600 (join rowPiece21696 (join rowPiece21792 (join rowPiece21888 rowPiece21984)))))

private theorem rowPiece22016 : Interval 22016 22112 := by
  have h : segment 22016 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece22112 : Interval 22112 22208 := by
  have h : segment 22112 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece22208 : Interval 22208 22304 := by
  have h : segment 22208 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece22304 : Interval 22304 22400 := by
  have h : segment 22304 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece22400 : Interval 22400 22496 := by
  have h : segment 22400 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece22496 : Interval 22496 22528 := by
  have h : segment 22496 32 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece22016 : Interval 22016 22528 := (join rowPiece22016 (join rowPiece22112 (join rowPiece22208 (join rowPiece22304 (join rowPiece22400 rowPiece22496)))))

end SquareFreeLists.RowCost
