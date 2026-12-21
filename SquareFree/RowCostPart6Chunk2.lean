module

public import SquareFree.RowCostPart6Chunk1

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
private theorem rowPiece26624 : Interval 26624 26720 := by
  have h : segment 26624 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece26720 : Interval 26720 26816 := by
  have h : segment 26720 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece26816 : Interval 26816 26912 := by
  have h : segment 26816 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece26912 : Interval 26912 27008 := by
  have h : segment 26912 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece27008 : Interval 27008 27104 := by
  have h : segment 27008 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece27104 : Interval 27104 27136 := by
  have h : segment 27104 32 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece26624 : Interval 26624 27136 := (join rowPiece26624 (join rowPiece26720 (join rowPiece26816 (join rowPiece26912 (join rowPiece27008 rowPiece27104)))))

private theorem rowPiece27136 : Interval 27136 27232 := by
  have h : segment 27136 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece27232 : Interval 27232 27328 := by
  have h : segment 27232 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece27328 : Interval 27328 27424 := by
  have h : segment 27328 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece27424 : Interval 27424 27520 := by
  have h : segment 27424 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece27520 : Interval 27520 27616 := by
  have h : segment 27520 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece27616 : Interval 27616 27648 := by
  have h : segment 27616 32 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece27136 : Interval 27136 27648 := (join rowPiece27136 (join rowPiece27232 (join rowPiece27328 (join rowPiece27424 (join rowPiece27520 rowPiece27616)))))

end SquareFreeLists.RowCost
