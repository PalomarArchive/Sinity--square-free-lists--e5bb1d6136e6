module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2648_0_0 : part store 2648 0 0 143 = true := by decide +kernel
private theorem piece2648_0_143 : part store 2648 0 143 144 = true := by decide +kernel
private theorem piece2648_0_287 : part store 2648 0 287 144 = true := by decide +kernel
private theorem piece2648_0_431 : part store 2648 0 431 144 = true := by decide +kernel
private theorem piece2648_0_575 : rest store 2648 0 575 = true := by decide +kernel
private theorem piece2648_1_0 : part store 2648 1 0 143 = true := by decide +kernel
private theorem piece2648_1_143 : part store 2648 1 143 144 = true := by decide +kernel
private theorem piece2648_1_287 : part store 2648 1 287 144 = true := by decide +kernel
private theorem piece2648_1_431 : part store 2648 1 431 144 = true := by decide +kernel
private theorem piece2648_1_575 : rest store 2648 1 575 = true := by decide +kernel
private theorem piece2648_2_0 : part store 2648 2 0 143 = true := by decide +kernel
private theorem piece2648_2_143 : part store 2648 2 143 144 = true := by decide +kernel
private theorem piece2648_2_287 : part store 2648 2 287 144 = true := by decide +kernel
private theorem piece2648_2_431 : part store 2648 2 431 144 = true := by decide +kernel
private theorem piece2648_2_575 : rest store 2648 2 575 = true := by decide +kernel
private theorem piece2648_3_0 : part store 2648 3 0 143 = true := by decide +kernel
private theorem piece2648_3_143 : part store 2648 3 143 144 = true := by decide +kernel
private theorem piece2648_3_287 : part store 2648 3 287 144 = true := by decide +kernel
private theorem piece2648_3_431 : part store 2648 3 431 144 = true := by decide +kernel
private theorem piece2648_3_575 : rest store 2648 3 575 = true := by decide +kernel
private theorem piece2648_4_0 : part store 2648 4 0 143 = true := by decide +kernel
private theorem piece2648_4_143 : part store 2648 4 143 144 = true := by decide +kernel
private theorem piece2648_4_287 : part store 2648 4 287 144 = true := by decide +kernel
private theorem piece2648_4_431 : part store 2648 4 431 144 = true := by decide +kernel
private theorem piece2648_4_575 : rest store 2648 4 575 = true := by decide +kernel
private theorem piece2648_5_0 : part store 2648 5 0 143 = true := by decide +kernel
private theorem piece2648_5_143 : part store 2648 5 143 144 = true := by decide +kernel
private theorem piece2648_5_287 : part store 2648 5 287 144 = true := by decide +kernel
private theorem piece2648_5_431 : part store 2648 5 431 144 = true := by decide +kernel
private theorem piece2648_5_575 : rest store 2648 5 575 = true := by decide +kernel
private theorem piece2648_6_0 : part store 2648 6 0 143 = true := by decide +kernel
private theorem piece2648_6_143 : part store 2648 6 143 144 = true := by decide +kernel
private theorem piece2648_6_287 : part store 2648 6 287 144 = true := by decide +kernel
private theorem piece2648_6_431 : part store 2648 6 431 144 = true := by decide +kernel
private theorem piece2648_6_575 : rest store 2648 6 575 = true := by decide +kernel
private theorem piece2648_7_0 : part store 2648 7 0 143 = true := by decide +kernel
private theorem piece2648_7_143 : part store 2648 7 143 144 = true := by decide +kernel
private theorem piece2648_7_287 : part store 2648 7 287 144 = true := by decide +kernel
private theorem piece2648_7_431 : part store 2648 7 431 144 = true := by decide +kernel
private theorem piece2648_7_575 : rest store 2648 7 575 = true := by decide +kernel
private theorem frame2648 : portion store 2648 1 := (portion.one (i:=2648) (n:=8) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2648_0_0
(rest.prepend (a:=143) (n:=144) piece2648_0_143
(rest.prepend (a:=287) (n:=144) piece2648_0_287
(rest.prepend (a:=431) (n:=144) piece2648_0_431
piece2648_0_575)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2648_1_0
(rest.prepend (a:=143) (n:=144) piece2648_1_143
(rest.prepend (a:=287) (n:=144) piece2648_1_287
(rest.prepend (a:=431) (n:=144) piece2648_1_431
piece2648_1_575))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2648_2_0
(rest.prepend (a:=143) (n:=144) piece2648_2_143
(rest.prepend (a:=287) (n:=144) piece2648_2_287
(rest.prepend (a:=431) (n:=144) piece2648_2_431
piece2648_2_575)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2648_3_0
(rest.prepend (a:=143) (n:=144) piece2648_3_143
(rest.prepend (a:=287) (n:=144) piece2648_3_287
(rest.prepend (a:=431) (n:=144) piece2648_3_431
piece2648_3_575)))))))
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2648_4_0
(rest.prepend (a:=143) (n:=144) piece2648_4_143
(rest.prepend (a:=287) (n:=144) piece2648_4_287
(rest.prepend (a:=431) (n:=144) piece2648_4_431
piece2648_4_575)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2648_5_0
(rest.prepend (a:=143) (n:=144) piece2648_5_143
(rest.prepend (a:=287) (n:=144) piece2648_5_287
(rest.prepend (a:=431) (n:=144) piece2648_5_431
piece2648_5_575))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2648_6_0
(rest.prepend (a:=143) (n:=144) piece2648_6_143
(rest.prepend (a:=287) (n:=144) piece2648_6_287
(rest.prepend (a:=431) (n:=144) piece2648_6_431
piece2648_6_575)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2648_7_0
(rest.prepend (a:=143) (n:=144) piece2648_7_143
(rest.prepend (a:=287) (n:=144) piece2648_7_287
(rest.prepend (a:=431) (n:=144) piece2648_7_431
piece2648_7_575)))))))) (by decide +kernel))
private theorem piece2649_0_0 : part store 2649 0 0 86 = true := by decide +kernel
private theorem piece2649_0_86 : rest store 2649 0 86 = true := by decide +kernel
private theorem piece2649_1_0 : part store 2649 1 0 86 = true := by decide +kernel
private theorem piece2649_1_86 : rest store 2649 1 86 = true := by decide +kernel
private theorem piece2649_2_0 : part store 2649 2 0 86 = true := by decide +kernel
private theorem piece2649_2_86 : rest store 2649 2 86 = true := by decide +kernel
private theorem piece2649_3_0 : part store 2649 3 0 86 = true := by decide +kernel
private theorem piece2649_3_86 : rest store 2649 3 86 = true := by decide +kernel
private theorem piece2649_4_0 : part store 2649 4 0 86 = true := by decide +kernel
private theorem piece2649_4_86 : rest store 2649 4 86 = true := by decide +kernel
private theorem piece2649_5_0 : part store 2649 5 0 86 = true := by decide +kernel
private theorem piece2649_5_86 : rest store 2649 5 86 = true := by decide +kernel
private theorem piece2649_6_0 : part store 2649 6 0 86 = true := by decide +kernel
private theorem piece2649_6_86 : rest store 2649 6 86 = true := by decide +kernel
private theorem piece2649_7_0 : part store 2649 7 0 86 = true := by decide +kernel
private theorem piece2649_7_86 : rest store 2649 7 86 = true := by decide +kernel
private theorem frame2649 : portion store 2649 1 := (portion.one (i:=2649) (n:=8) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2649_0_0
piece2649_0_86))
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2649_1_0
piece2649_1_86)))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2649_2_0
piece2649_2_86))
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2649_3_0
piece2649_3_86))))
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2649_4_0
piece2649_4_86))
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2649_5_0
piece2649_5_86)))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2649_6_0
piece2649_6_86))
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2649_7_0
piece2649_7_86))))) (by decide +kernel))
private theorem piece2650_0_0 : rest store 2650 0 0 = true := by decide +kernel
private theorem piece2650_1_0 : rest store 2650 1 0 = true := by decide +kernel
private theorem frame2650 : portion store 2650 1 := (portion.one (i:=2650) (n:=2) (tailChecks.join
(tailChecks.one piece2650_0_0)
(tailChecks.one piece2650_1_0)) (by decide +kernel))
private theorem piece2651_0_0 : rest store 2651 0 0 = true := by decide +kernel
private theorem piece2651_1_0 : rest store 2651 1 0 = true := by decide +kernel
private theorem frame2651 : portion store 2651 1 := (portion.one (i:=2651) (n:=2) (tailChecks.join
(tailChecks.one piece2651_0_0)
(tailChecks.one piece2651_1_0)) (by decide +kernel))
private theorem piece2652_0_0 : rest store 2652 0 0 = true := by decide +kernel
private theorem piece2652_1_0 : rest store 2652 1 0 = true := by decide +kernel
private theorem piece2652_2_0 : rest store 2652 2 0 = true := by decide +kernel
private theorem piece2652_3_0 : rest store 2652 3 0 = true := by decide +kernel
private theorem frame2652 : portion store 2652 1 := (portion.one (i:=2652) (n:=4) (tailChecks.join
(tailChecks.join
(tailChecks.one piece2652_0_0)
(tailChecks.one piece2652_1_0))
(tailChecks.join
(tailChecks.one piece2652_2_0)
(tailChecks.one piece2652_3_0))) (by decide +kernel))
private theorem piece2653_0_0 : rest store 2653 0 0 = true := by decide +kernel
private theorem piece2653_1_0 : rest store 2653 1 0 = true := by decide +kernel
private theorem frame2653 : portion store 2653 1 := (portion.one (i:=2653) (n:=2) (tailChecks.join
(tailChecks.one piece2653_0_0)
(tailChecks.one piece2653_1_0)) (by decide +kernel))
theorem part34 : portion store 2648 6 := (portion.join
(portion.join
frame2648
(portion.join
frame2649
frame2650))
(portion.join
frame2651
(portion.join
frame2652
frame2653)))
end SquareFreeLists.QueryBatch
