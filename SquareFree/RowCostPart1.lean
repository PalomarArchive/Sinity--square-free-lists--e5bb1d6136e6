module

public import SquareFree.RowCostPart0

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
theorem piece4096 : Interval 4096 4608 := by
  have h : segment 4096 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece4608 : Interval 4608 5120 := by
  have h : segment 4608 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece5120 : Interval 5120 5632 := by
  have h : segment 5120 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece5632 : Interval 5632 6144 := by
  have h : segment 5632 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece6144 : Interval 6144 6656 := by
  have h : segment 6144 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece6656 : Interval 6656 7168 := by
  have h : segment 6656 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece7168 : Interval 7168 7680 := by
  have h : segment 7168 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece7680 : Interval 7680 8192 := by
  have h : segment 7680 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu


end SquareFreeLists.RowCost
