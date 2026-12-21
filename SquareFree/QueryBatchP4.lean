module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece51_0_0 : rest store 51 0 0 = true := by decide +kernel
private theorem piece51_1_0 : rest store 51 1 0 = true := by decide +kernel
private theorem piece51_2_0 : rest store 51 2 0 = true := by decide +kernel
private theorem piece51_3_0 : rest store 51 3 0 = true := by decide +kernel
private theorem piece51_4_0 : rest store 51 4 0 = true := by decide +kernel
private theorem piece51_5_0 : rest store 51 5 0 = true := by decide +kernel
private theorem piece51_6_0 : rest store 51 6 0 = true := by decide +kernel
private theorem piece51_7_0 : rest store 51 7 0 = true := by decide +kernel
private theorem piece51_8_0 : rest store 51 8 0 = true := by decide +kernel
private theorem piece51_9_0 : rest store 51 9 0 = true := by decide +kernel
private theorem piece51_10_0 : rest store 51 10 0 = true := by decide +kernel
private theorem piece51_11_0 : rest store 51 11 0 = true := by decide +kernel
private theorem piece51_12_0 : rest store 51 12 0 = true := by decide +kernel
private theorem piece51_13_0 : rest store 51 13 0 = true := by decide +kernel
private theorem piece51_14_0 : rest store 51 14 0 = true := by decide +kernel
private theorem piece51_15_0 : rest store 51 15 0 = true := by decide +kernel
private theorem piece51_16_0 : rest store 51 16 0 = true := by decide +kernel
private theorem piece51_17_0 : rest store 51 17 0 = true := by decide +kernel
private theorem piece51_18_0 : rest store 51 18 0 = true := by decide +kernel
private theorem frame51 : portion store 51 1 := (portion.one (i:=51) (n:=19) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece51_0_0)
(tailChecks.one piece51_1_0))
(tailChecks.join
(tailChecks.one piece51_2_0)
(tailChecks.one piece51_3_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece51_4_0)
(tailChecks.one piece51_5_0))
(tailChecks.join
(tailChecks.one piece51_6_0)
(tailChecks.join
(tailChecks.one piece51_7_0)
(tailChecks.one piece51_8_0)))))
(tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece51_9_0)
(tailChecks.one piece51_10_0))
(tailChecks.join
(tailChecks.one piece51_11_0)
(tailChecks.join
(tailChecks.one piece51_12_0)
(tailChecks.one piece51_13_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece51_14_0)
(tailChecks.one piece51_15_0))
(tailChecks.join
(tailChecks.one piece51_16_0)
(tailChecks.join
(tailChecks.one piece51_17_0)
(tailChecks.one piece51_18_0)))))) (by decide +kernel))
private theorem piece52_0_0 : rest store 52 0 0 = true := by decide +kernel
private theorem piece52_1_0 : rest store 52 1 0 = true := by decide +kernel
private theorem piece52_2_0 : rest store 52 2 0 = true := by decide +kernel
private theorem piece52_3_0 : rest store 52 3 0 = true := by decide +kernel
private theorem piece52_4_0 : rest store 52 4 0 = true := by decide +kernel
private theorem piece52_5_0 : rest store 52 5 0 = true := by decide +kernel
private theorem piece52_6_0 : rest store 52 6 0 = true := by decide +kernel
private theorem piece52_7_0 : rest store 52 7 0 = true := by decide +kernel
private theorem piece52_8_0 : rest store 52 8 0 = true := by decide +kernel
private theorem piece52_9_0 : rest store 52 9 0 = true := by decide +kernel
private theorem frame52 : portion store 52 1 := (portion.one (i:=52) (n:=10) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece52_0_0)
(tailChecks.one piece52_1_0))
(tailChecks.join
(tailChecks.one piece52_2_0)
(tailChecks.join
(tailChecks.one piece52_3_0)
(tailChecks.one piece52_4_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece52_5_0)
(tailChecks.one piece52_6_0))
(tailChecks.join
(tailChecks.one piece52_7_0)
(tailChecks.join
(tailChecks.one piece52_8_0)
(tailChecks.one piece52_9_0))))) (by decide +kernel))
private theorem piece53_0_0 : rest store 53 0 0 = true := by decide +kernel
private theorem piece53_1_0 : rest store 53 1 0 = true := by decide +kernel
private theorem piece53_2_0 : rest store 53 2 0 = true := by decide +kernel
private theorem piece53_3_0 : rest store 53 3 0 = true := by decide +kernel
private theorem piece53_4_0 : rest store 53 4 0 = true := by decide +kernel
private theorem piece53_5_0 : rest store 53 5 0 = true := by decide +kernel
private theorem piece53_6_0 : rest store 53 6 0 = true := by decide +kernel
private theorem piece53_7_0 : rest store 53 7 0 = true := by decide +kernel
private theorem piece53_8_0 : rest store 53 8 0 = true := by decide +kernel
private theorem piece53_9_0 : rest store 53 9 0 = true := by decide +kernel
private theorem piece53_10_0 : rest store 53 10 0 = true := by decide +kernel
private theorem piece53_11_0 : rest store 53 11 0 = true := by decide +kernel
private theorem piece53_12_0 : rest store 53 12 0 = true := by decide +kernel
private theorem piece53_13_0 : rest store 53 13 0 = true := by decide +kernel
private theorem frame53 : portion store 53 1 := (portion.one (i:=53) (n:=14) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece53_0_0)
(tailChecks.join
(tailChecks.one piece53_1_0)
(tailChecks.one piece53_2_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece53_3_0)
(tailChecks.one piece53_4_0))
(tailChecks.join
(tailChecks.one piece53_5_0)
(tailChecks.one piece53_6_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece53_7_0)
(tailChecks.join
(tailChecks.one piece53_8_0)
(tailChecks.one piece53_9_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece53_10_0)
(tailChecks.one piece53_11_0))
(tailChecks.join
(tailChecks.one piece53_12_0)
(tailChecks.one piece53_13_0))))) (by decide +kernel))
private theorem piece54_0_0 : rest store 54 0 0 = true := by decide +kernel
private theorem piece54_1_0 : rest store 54 1 0 = true := by decide +kernel
private theorem piece54_2_0 : rest store 54 2 0 = true := by decide +kernel
private theorem piece54_3_0 : rest store 54 3 0 = true := by decide +kernel
private theorem piece54_4_0 : rest store 54 4 0 = true := by decide +kernel
private theorem piece54_5_0 : rest store 54 5 0 = true := by decide +kernel
private theorem piece54_6_0 : rest store 54 6 0 = true := by decide +kernel
private theorem frame54 : portion store 54 1 := (portion.one (i:=54) (n:=7) (tailChecks.join
(tailChecks.join
(tailChecks.one piece54_0_0)
(tailChecks.join
(tailChecks.one piece54_1_0)
(tailChecks.one piece54_2_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece54_3_0)
(tailChecks.one piece54_4_0))
(tailChecks.join
(tailChecks.one piece54_5_0)
(tailChecks.one piece54_6_0)))) (by decide +kernel))
private theorem piece55_0_0 : rest store 55 0 0 = true := by decide +kernel
private theorem piece55_1_0 : rest store 55 1 0 = true := by decide +kernel
private theorem piece55_2_0 : rest store 55 2 0 = true := by decide +kernel
private theorem piece55_3_0 : rest store 55 3 0 = true := by decide +kernel
private theorem piece55_4_0 : rest store 55 4 0 = true := by decide +kernel
private theorem piece55_5_0 : rest store 55 5 0 = true := by decide +kernel
private theorem piece55_6_0 : rest store 55 6 0 = true := by decide +kernel
private theorem frame55 : portion store 55 1 := (portion.one (i:=55) (n:=7) (tailChecks.join
(tailChecks.join
(tailChecks.one piece55_0_0)
(tailChecks.join
(tailChecks.one piece55_1_0)
(tailChecks.one piece55_2_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece55_3_0)
(tailChecks.one piece55_4_0))
(tailChecks.join
(tailChecks.one piece55_5_0)
(tailChecks.one piece55_6_0)))) (by decide +kernel))
private theorem piece56_0_0 : rest store 56 0 0 = true := by decide +kernel
private theorem piece56_1_0 : rest store 56 1 0 = true := by decide +kernel
private theorem piece56_2_0 : rest store 56 2 0 = true := by decide +kernel
private theorem piece56_3_0 : rest store 56 3 0 = true := by decide +kernel
private theorem piece56_4_0 : rest store 56 4 0 = true := by decide +kernel
private theorem piece56_5_0 : rest store 56 5 0 = true := by decide +kernel
private theorem piece56_6_0 : rest store 56 6 0 = true := by decide +kernel
private theorem piece56_7_0 : rest store 56 7 0 = true := by decide +kernel
private theorem piece56_8_0 : rest store 56 8 0 = true := by decide +kernel
private theorem piece56_9_0 : rest store 56 9 0 = true := by decide +kernel
private theorem piece56_10_0 : rest store 56 10 0 = true := by decide +kernel
private theorem piece56_11_0 : rest store 56 11 0 = true := by decide +kernel
private theorem piece56_12_0 : rest store 56 12 0 = true := by decide +kernel
private theorem piece56_13_0 : rest store 56 13 0 = true := by decide +kernel
private theorem piece56_14_0 : rest store 56 14 0 = true := by decide +kernel
private theorem piece56_15_0 : rest store 56 15 0 = true := by decide +kernel
private theorem piece56_16_0 : rest store 56 16 0 = true := by decide +kernel
private theorem piece56_17_0 : rest store 56 17 0 = true := by decide +kernel
private theorem frame56 : portion store 56 1 := (portion.one (i:=56) (n:=18) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece56_0_0)
(tailChecks.one piece56_1_0))
(tailChecks.join
(tailChecks.one piece56_2_0)
(tailChecks.one piece56_3_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece56_4_0)
(tailChecks.one piece56_5_0))
(tailChecks.join
(tailChecks.one piece56_6_0)
(tailChecks.join
(tailChecks.one piece56_7_0)
(tailChecks.one piece56_8_0)))))
(tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece56_9_0)
(tailChecks.one piece56_10_0))
(tailChecks.join
(tailChecks.one piece56_11_0)
(tailChecks.one piece56_12_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece56_13_0)
(tailChecks.one piece56_14_0))
(tailChecks.join
(tailChecks.one piece56_15_0)
(tailChecks.join
(tailChecks.one piece56_16_0)
(tailChecks.one piece56_17_0)))))) (by decide +kernel))
private theorem piece57_0_0 : rest store 57 0 0 = true := by decide +kernel
private theorem piece57_1_0 : rest store 57 1 0 = true := by decide +kernel
private theorem piece57_2_0 : rest store 57 2 0 = true := by decide +kernel
private theorem piece57_3_0 : rest store 57 3 0 = true := by decide +kernel
private theorem piece57_4_0 : rest store 57 4 0 = true := by decide +kernel
private theorem piece57_5_0 : rest store 57 5 0 = true := by decide +kernel
private theorem piece57_6_0 : rest store 57 6 0 = true := by decide +kernel
private theorem piece57_7_0 : rest store 57 7 0 = true := by decide +kernel
private theorem piece57_8_0 : rest store 57 8 0 = true := by decide +kernel
private theorem frame57 : portion store 57 1 := (portion.one (i:=57) (n:=9) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece57_0_0)
(tailChecks.one piece57_1_0))
(tailChecks.join
(tailChecks.one piece57_2_0)
(tailChecks.one piece57_3_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece57_4_0)
(tailChecks.one piece57_5_0))
(tailChecks.join
(tailChecks.one piece57_6_0)
(tailChecks.join
(tailChecks.one piece57_7_0)
(tailChecks.one piece57_8_0))))) (by decide +kernel))
theorem part4 : portion store 51 7 := (portion.join
(portion.join
frame51
(portion.join
frame52
frame53))
(portion.join
(portion.join
frame54
frame55)
(portion.join
frame56
frame57)))
end SquareFreeLists.QueryBatch
