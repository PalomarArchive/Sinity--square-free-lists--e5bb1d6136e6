module

public import SquareFree.RowCostPart6Chunk0

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
private theorem rowPiece25600 : Interval 25600 25696 := by
  have h : segment 25600 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece25696 : Interval 25696 25792 := by
  have h : segment 25696 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece25792 : Interval 25792 25888 := by
  have h : segment 25792 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece25888 : Interval 25888 25984 := by
  have h : segment 25888 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece25984 : Interval 25984 26080 := by
  have h : segment 25984 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece26080 : Interval 26080 26112 := by
  have h : segment 26080 32 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece25600 : Interval 25600 26112 := (join rowPiece25600 (join rowPiece25696 (join rowPiece25792 (join rowPiece25888 (join rowPiece25984 rowPiece26080)))))

private theorem rowPiece26112 : Interval 26112 26208 := by
  have h : segment 26112 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece26208 : Interval 26208 26304 := by
  have h : segment 26208 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece26304 : Interval 26304 26400 := by
  have h : segment 26304 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece26400 : Interval 26400 26496 := by
  have h : segment 26400 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece26496 : Interval 26496 26592 := by
  have h : segment 26496 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece26592 : Interval 26592 26624 := by
  have h : segment 26592 32 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece26112 : Interval 26112 26624 := (join rowPiece26112 (join rowPiece26208 (join rowPiece26304 (join rowPiece26400 (join rowPiece26496 rowPiece26592)))))

end SquareFreeLists.RowCost
