module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2665_0_0 : part store 2665 0 0 143 = true := by decide +kernel
private theorem piece2665_0_143 : part store 2665 0 143 144 = true := by decide +kernel
private theorem piece2665_0_287 : part store 2665 0 287 144 = true := by decide +kernel
private theorem piece2665_0_431 : part store 2665 0 431 144 = true := by decide +kernel
private theorem piece2665_0_575 : rest store 2665 0 575 = true := by decide +kernel
private theorem piece2665_1_0 : part store 2665 1 0 143 = true := by decide +kernel
private theorem piece2665_1_143 : part store 2665 1 143 144 = true := by decide +kernel
private theorem piece2665_1_287 : part store 2665 1 287 144 = true := by decide +kernel
private theorem piece2665_1_431 : part store 2665 1 431 144 = true := by decide +kernel
private theorem piece2665_1_575 : rest store 2665 1 575 = true := by decide +kernel
private theorem piece2665_2_0 : part store 2665 2 0 143 = true := by decide +kernel
private theorem piece2665_2_143 : part store 2665 2 143 144 = true := by decide +kernel
private theorem piece2665_2_287 : part store 2665 2 287 144 = true := by decide +kernel
private theorem piece2665_2_431 : part store 2665 2 431 144 = true := by decide +kernel
private theorem piece2665_2_575 : rest store 2665 2 575 = true := by decide +kernel
private theorem piece2665_3_0 : part store 2665 3 0 143 = true := by decide +kernel
private theorem piece2665_3_143 : part store 2665 3 143 144 = true := by decide +kernel
private theorem piece2665_3_287 : part store 2665 3 287 144 = true := by decide +kernel
private theorem piece2665_3_431 : part store 2665 3 431 144 = true := by decide +kernel
private theorem piece2665_3_575 : rest store 2665 3 575 = true := by decide +kernel
private theorem piece2665_4_0 : part store 2665 4 0 143 = true := by decide +kernel
private theorem piece2665_4_143 : part store 2665 4 143 144 = true := by decide +kernel
private theorem piece2665_4_287 : part store 2665 4 287 144 = true := by decide +kernel
private theorem piece2665_4_431 : part store 2665 4 431 144 = true := by decide +kernel
private theorem piece2665_4_575 : rest store 2665 4 575 = true := by decide +kernel
private theorem piece2665_5_0 : part store 2665 5 0 143 = true := by decide +kernel
private theorem piece2665_5_143 : part store 2665 5 143 144 = true := by decide +kernel
private theorem piece2665_5_287 : part store 2665 5 287 144 = true := by decide +kernel
private theorem piece2665_5_431 : part store 2665 5 431 144 = true := by decide +kernel
private theorem piece2665_5_575 : rest store 2665 5 575 = true := by decide +kernel
private theorem piece2665_6_0 : part store 2665 6 0 143 = true := by decide +kernel
private theorem piece2665_6_143 : part store 2665 6 143 144 = true := by decide +kernel
private theorem piece2665_6_287 : part store 2665 6 287 144 = true := by decide +kernel
private theorem piece2665_6_431 : part store 2665 6 431 144 = true := by decide +kernel
private theorem piece2665_6_575 : rest store 2665 6 575 = true := by decide +kernel
private theorem piece2665_7_0 : part store 2665 7 0 143 = true := by decide +kernel
private theorem piece2665_7_143 : part store 2665 7 143 144 = true := by decide +kernel
private theorem piece2665_7_287 : part store 2665 7 287 144 = true := by decide +kernel
private theorem piece2665_7_431 : part store 2665 7 431 144 = true := by decide +kernel
private theorem piece2665_7_575 : rest store 2665 7 575 = true := by decide +kernel
private theorem frame2665 : portion store 2665 1 := (portion.one (i:=2665) (n:=8) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2665_0_0
(rest.prepend (a:=143) (n:=144) piece2665_0_143
(rest.prepend (a:=287) (n:=144) piece2665_0_287
(rest.prepend (a:=431) (n:=144) piece2665_0_431
piece2665_0_575)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2665_1_0
(rest.prepend (a:=143) (n:=144) piece2665_1_143
(rest.prepend (a:=287) (n:=144) piece2665_1_287
(rest.prepend (a:=431) (n:=144) piece2665_1_431
piece2665_1_575))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2665_2_0
(rest.prepend (a:=143) (n:=144) piece2665_2_143
(rest.prepend (a:=287) (n:=144) piece2665_2_287
(rest.prepend (a:=431) (n:=144) piece2665_2_431
piece2665_2_575)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2665_3_0
(rest.prepend (a:=143) (n:=144) piece2665_3_143
(rest.prepend (a:=287) (n:=144) piece2665_3_287
(rest.prepend (a:=431) (n:=144) piece2665_3_431
piece2665_3_575)))))))
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2665_4_0
(rest.prepend (a:=143) (n:=144) piece2665_4_143
(rest.prepend (a:=287) (n:=144) piece2665_4_287
(rest.prepend (a:=431) (n:=144) piece2665_4_431
piece2665_4_575)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2665_5_0
(rest.prepend (a:=143) (n:=144) piece2665_5_143
(rest.prepend (a:=287) (n:=144) piece2665_5_287
(rest.prepend (a:=431) (n:=144) piece2665_5_431
piece2665_5_575))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2665_6_0
(rest.prepend (a:=143) (n:=144) piece2665_6_143
(rest.prepend (a:=287) (n:=144) piece2665_6_287
(rest.prepend (a:=431) (n:=144) piece2665_6_431
piece2665_6_575)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2665_7_0
(rest.prepend (a:=143) (n:=144) piece2665_7_143
(rest.prepend (a:=287) (n:=144) piece2665_7_287
(rest.prepend (a:=431) (n:=144) piece2665_7_431
piece2665_7_575)))))))) (by decide +kernel))
private theorem piece2666_0_0 : part store 2666 0 0 86 = true := by decide +kernel
private theorem piece2666_0_86 : rest store 2666 0 86 = true := by decide +kernel
private theorem piece2666_1_0 : part store 2666 1 0 86 = true := by decide +kernel
private theorem piece2666_1_86 : rest store 2666 1 86 = true := by decide +kernel
private theorem piece2666_2_0 : part store 2666 2 0 86 = true := by decide +kernel
private theorem piece2666_2_86 : rest store 2666 2 86 = true := by decide +kernel
private theorem piece2666_3_0 : part store 2666 3 0 86 = true := by decide +kernel
private theorem piece2666_3_86 : rest store 2666 3 86 = true := by decide +kernel
private theorem piece2666_4_0 : part store 2666 4 0 86 = true := by decide +kernel
private theorem piece2666_4_86 : rest store 2666 4 86 = true := by decide +kernel
private theorem piece2666_5_0 : part store 2666 5 0 86 = true := by decide +kernel
private theorem piece2666_5_86 : rest store 2666 5 86 = true := by decide +kernel
private theorem piece2666_6_0 : part store 2666 6 0 86 = true := by decide +kernel
private theorem piece2666_6_86 : rest store 2666 6 86 = true := by decide +kernel
private theorem piece2666_7_0 : part store 2666 7 0 86 = true := by decide +kernel
private theorem piece2666_7_86 : rest store 2666 7 86 = true := by decide +kernel
private theorem frame2666 : portion store 2666 1 := (portion.one (i:=2666) (n:=8) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2666_0_0
piece2666_0_86))
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2666_1_0
piece2666_1_86)))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2666_2_0
piece2666_2_86))
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2666_3_0
piece2666_3_86))))
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2666_4_0
piece2666_4_86))
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2666_5_0
piece2666_5_86)))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2666_6_0
piece2666_6_86))
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2666_7_0
piece2666_7_86))))) (by decide +kernel))
private theorem piece2667_0_0 : rest store 2667 0 0 = true := by decide +kernel
private theorem piece2667_1_0 : rest store 2667 1 0 = true := by decide +kernel
private theorem frame2667 : portion store 2667 1 := (portion.one (i:=2667) (n:=2) (tailChecks.join
(tailChecks.one piece2667_0_0)
(tailChecks.one piece2667_1_0)) (by decide +kernel))
private theorem frame2668 : portion store 2668 1 := (portion.one (i:=2668) (n:=1) (tailChecks.one (show rest store 2668 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2669_0_0 : rest store 2669 0 0 = true := by decide +kernel
private theorem piece2669_1_0 : rest store 2669 1 0 = true := by decide +kernel
private theorem piece2669_2_0 : rest store 2669 2 0 = true := by decide +kernel
private theorem piece2669_3_0 : rest store 2669 3 0 = true := by decide +kernel
private theorem piece2669_4_0 : rest store 2669 4 0 = true := by decide +kernel
private theorem frame2669 : portion store 2669 1 := (portion.one (i:=2669) (n:=5) (tailChecks.join
(tailChecks.join
(tailChecks.one piece2669_0_0)
(tailChecks.one piece2669_1_0))
(tailChecks.join
(tailChecks.one piece2669_2_0)
(tailChecks.join
(tailChecks.one piece2669_3_0)
(tailChecks.one piece2669_4_0)))) (by decide +kernel))
theorem part39 : portion store 2665 5 := (portion.join
(portion.join
frame2665
frame2666)
(portion.join
frame2667
(portion.join
frame2668
frame2669)))
end SquareFreeLists.QueryBatch
