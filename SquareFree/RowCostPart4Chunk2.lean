module

public import SquareFree.RowCostPart4Chunk1

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
private theorem rowPiece18432 : Interval 18432 18528 := by
  have h : segment 18432 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece18528 : Interval 18528 18624 := by
  have h : segment 18528 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece18624 : Interval 18624 18720 := by
  have h : segment 18624 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece18720 : Interval 18720 18816 := by
  have h : segment 18720 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece18816 : Interval 18816 18912 := by
  have h : segment 18816 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece18912 : Interval 18912 18944 := by
  have h : segment 18912 32 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece18432 : Interval 18432 18944 := (join rowPiece18432 (join rowPiece18528 (join rowPiece18624 (join rowPiece18720 (join rowPiece18816 rowPiece18912)))))

private theorem rowPiece18944 : Interval 18944 19040 := by
  have h : segment 18944 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece19040 : Interval 19040 19136 := by
  have h : segment 19040 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece19136 : Interval 19136 19232 := by
  have h : segment 19136 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece19232 : Interval 19232 19328 := by
  have h : segment 19232 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece19328 : Interval 19328 19424 := by
  have h : segment 19328 96 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

private theorem rowPiece19424 : Interval 19424 19456 := by
  have h : segment 19424 32 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece18944 : Interval 18944 19456 := (join rowPiece18944 (join rowPiece19040 (join rowPiece19136 (join rowPiece19232 (join rowPiece19328 rowPiece19424)))))

end SquareFreeLists.RowCost
