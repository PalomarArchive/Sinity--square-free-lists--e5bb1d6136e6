module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece9_0_0 : rest store 9 0 0 = true := by decide +kernel
private theorem piece9_1_0 : rest store 9 1 0 = true := by decide +kernel
private theorem piece9_2_0 : rest store 9 2 0 = true := by decide +kernel
private theorem frame9 : portion store 9 1 := (portion.one (i:=9) (n:=3) (tailChecks.join
(tailChecks.one piece9_0_0)
(tailChecks.join
(tailChecks.one piece9_1_0)
(tailChecks.one piece9_2_0))) (by decide +kernel))
private theorem piece10_0_0 : rest store 10 0 0 = true := by decide +kernel
private theorem piece10_1_0 : rest store 10 1 0 = true := by decide +kernel
private theorem piece10_2_0 : rest store 10 2 0 = true := by decide +kernel
private theorem frame10 : portion store 10 1 := (portion.one (i:=10) (n:=3) (tailChecks.join
(tailChecks.one piece10_0_0)
(tailChecks.join
(tailChecks.one piece10_1_0)
(tailChecks.one piece10_2_0))) (by decide +kernel))
private theorem piece11_0_0 : rest store 11 0 0 = true := by decide +kernel
private theorem piece11_1_0 : rest store 11 1 0 = true := by decide +kernel
private theorem piece11_2_0 : rest store 11 2 0 = true := by decide +kernel
private theorem frame11 : portion store 11 1 := (portion.one (i:=11) (n:=3) (tailChecks.join
(tailChecks.one piece11_0_0)
(tailChecks.join
(tailChecks.one piece11_1_0)
(tailChecks.one piece11_2_0))) (by decide +kernel))
private theorem frame12 : portion store 12 1 := (portion.one (i:=12) (n:=1) (tailChecks.one (show rest store 12 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece13_0_0 : rest store 13 0 0 = true := by decide +kernel
private theorem piece13_1_0 : rest store 13 1 0 = true := by decide +kernel
private theorem frame13 : portion store 13 1 := (portion.one (i:=13) (n:=2) (tailChecks.join
(tailChecks.one piece13_0_0)
(tailChecks.one piece13_1_0)) (by decide +kernel))
private theorem piece14_0_0 : rest store 14 0 0 = true := by decide +kernel
private theorem piece14_1_0 : rest store 14 1 0 = true := by decide +kernel
private theorem frame14 : portion store 14 1 := (portion.one (i:=14) (n:=2) (tailChecks.join
(tailChecks.one piece14_0_0)
(tailChecks.one piece14_1_0)) (by decide +kernel))
private theorem piece15_0_0 : rest store 15 0 0 = true := by decide +kernel
private theorem piece15_1_0 : rest store 15 1 0 = true := by decide +kernel
private theorem frame15 : portion store 15 1 := (portion.one (i:=15) (n:=2) (tailChecks.join
(tailChecks.one piece15_0_0)
(tailChecks.one piece15_1_0)) (by decide +kernel))
private theorem piece16_0_0 : rest store 16 0 0 = true := by decide +kernel
private theorem piece16_1_0 : rest store 16 1 0 = true := by decide +kernel
private theorem frame16 : portion store 16 1 := (portion.one (i:=16) (n:=2) (tailChecks.join
(tailChecks.one piece16_0_0)
(tailChecks.one piece16_1_0)) (by decide +kernel))
private theorem piece17_0_0 : rest store 17 0 0 = true := by decide +kernel
private theorem piece17_1_0 : rest store 17 1 0 = true := by decide +kernel
private theorem frame17 : portion store 17 1 := (portion.one (i:=17) (n:=2) (tailChecks.join
(tailChecks.one piece17_0_0)
(tailChecks.one piece17_1_0)) (by decide +kernel))
private theorem piece18_0_0 : rest store 18 0 0 = true := by decide +kernel
private theorem piece18_1_0 : rest store 18 1 0 = true := by decide +kernel
private theorem frame18 : portion store 18 1 := (portion.one (i:=18) (n:=2) (tailChecks.join
(tailChecks.one piece18_0_0)
(tailChecks.one piece18_1_0)) (by decide +kernel))
private theorem piece19_0_0 : rest store 19 0 0 = true := by decide +kernel
private theorem piece19_1_0 : rest store 19 1 0 = true := by decide +kernel
private theorem frame19 : portion store 19 1 := (portion.one (i:=19) (n:=2) (tailChecks.join
(tailChecks.one piece19_0_0)
(tailChecks.one piece19_1_0)) (by decide +kernel))
private theorem frame20 : portion store 20 1 := (portion.one (i:=20) (n:=1) (tailChecks.one (show rest store 20 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame21 : portion store 21 1 := (portion.one (i:=21) (n:=1) (tailChecks.one (show rest store 21 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame22 : portion store 22 1 := (portion.one (i:=22) (n:=1) (tailChecks.one (show rest store 22 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame23 : portion store 23 1 := (portion.one (i:=23) (n:=1) (tailChecks.one (show rest store 23 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame24 : portion store 24 1 := (portion.one (i:=24) (n:=1) (tailChecks.one (show rest store 24 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame25 : portion store 25 1 := (portion.one (i:=25) (n:=1) (tailChecks.one (show rest store 25 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece26_0_0 : rest store 26 0 0 = true := by decide +kernel
private theorem piece26_1_0 : rest store 26 1 0 = true := by decide +kernel
private theorem piece26_2_0 : rest store 26 2 0 = true := by decide +kernel
private theorem frame26 : portion store 26 1 := (portion.one (i:=26) (n:=3) (tailChecks.join
(tailChecks.one piece26_0_0)
(tailChecks.join
(tailChecks.one piece26_1_0)
(tailChecks.one piece26_2_0))) (by decide +kernel))
private theorem piece27_0_0 : rest store 27 0 0 = true := by decide +kernel
private theorem piece27_1_0 : rest store 27 1 0 = true := by decide +kernel
private theorem piece27_2_0 : rest store 27 2 0 = true := by decide +kernel
private theorem frame27 : portion store 27 1 := (portion.one (i:=27) (n:=3) (tailChecks.join
(tailChecks.one piece27_0_0)
(tailChecks.join
(tailChecks.one piece27_1_0)
(tailChecks.one piece27_2_0))) (by decide +kernel))
private theorem piece28_0_0 : rest store 28 0 0 = true := by decide +kernel
private theorem piece28_1_0 : rest store 28 1 0 = true := by decide +kernel
private theorem piece28_2_0 : rest store 28 2 0 = true := by decide +kernel
private theorem frame28 : portion store 28 1 := (portion.one (i:=28) (n:=3) (tailChecks.join
(tailChecks.one piece28_0_0)
(tailChecks.join
(tailChecks.one piece28_1_0)
(tailChecks.one piece28_2_0))) (by decide +kernel))
private theorem piece29_0_0 : rest store 29 0 0 = true := by decide +kernel
private theorem piece29_1_0 : rest store 29 1 0 = true := by decide +kernel
private theorem piece29_2_0 : rest store 29 2 0 = true := by decide +kernel
private theorem frame29 : portion store 29 1 := (portion.one (i:=29) (n:=3) (tailChecks.join
(tailChecks.one piece29_0_0)
(tailChecks.join
(tailChecks.one piece29_1_0)
(tailChecks.one piece29_2_0))) (by decide +kernel))
private theorem piece30_0_0 : rest store 30 0 0 = true := by decide +kernel
private theorem piece30_1_0 : rest store 30 1 0 = true := by decide +kernel
private theorem frame30 : portion store 30 1 := (portion.one (i:=30) (n:=2) (tailChecks.join
(tailChecks.one piece30_0_0)
(tailChecks.one piece30_1_0)) (by decide +kernel))
private theorem piece31_0_0 : rest store 31 0 0 = true := by decide +kernel
private theorem piece31_1_0 : rest store 31 1 0 = true := by decide +kernel
private theorem frame31 : portion store 31 1 := (portion.one (i:=31) (n:=2) (tailChecks.join
(tailChecks.one piece31_0_0)
(tailChecks.one piece31_1_0)) (by decide +kernel))
private theorem piece32_0_0 : rest store 32 0 0 = true := by decide +kernel
private theorem piece32_1_0 : rest store 32 1 0 = true := by decide +kernel
private theorem frame32 : portion store 32 1 := (portion.one (i:=32) (n:=2) (tailChecks.join
(tailChecks.one piece32_0_0)
(tailChecks.one piece32_1_0)) (by decide +kernel))
private theorem piece33_0_0 : rest store 33 0 0 = true := by decide +kernel
private theorem piece33_1_0 : rest store 33 1 0 = true := by decide +kernel
private theorem frame33 : portion store 33 1 := (portion.one (i:=33) (n:=2) (tailChecks.join
(tailChecks.one piece33_0_0)
(tailChecks.one piece33_1_0)) (by decide +kernel))
private theorem piece34_0_0 : rest store 34 0 0 = true := by decide +kernel
private theorem piece34_1_0 : rest store 34 1 0 = true := by decide +kernel
private theorem frame34 : portion store 34 1 := (portion.one (i:=34) (n:=2) (tailChecks.join
(tailChecks.one piece34_0_0)
(tailChecks.one piece34_1_0)) (by decide +kernel))
private theorem piece35_0_0 : rest store 35 0 0 = true := by decide +kernel
private theorem piece35_1_0 : rest store 35 1 0 = true := by decide +kernel
private theorem frame35 : portion store 35 1 := (portion.one (i:=35) (n:=2) (tailChecks.join
(tailChecks.one piece35_0_0)
(tailChecks.one piece35_1_0)) (by decide +kernel))
private theorem piece36_0_0 : rest store 36 0 0 = true := by decide +kernel
private theorem piece36_1_0 : rest store 36 1 0 = true := by decide +kernel
private theorem piece36_2_0 : rest store 36 2 0 = true := by decide +kernel
private theorem frame36 : portion store 36 1 := (portion.one (i:=36) (n:=3) (tailChecks.join
(tailChecks.one piece36_0_0)
(tailChecks.join
(tailChecks.one piece36_1_0)
(tailChecks.one piece36_2_0))) (by decide +kernel))
private theorem piece37_0_0 : rest store 37 0 0 = true := by decide +kernel
private theorem piece37_1_0 : rest store 37 1 0 = true := by decide +kernel
private theorem piece37_2_0 : rest store 37 2 0 = true := by decide +kernel
private theorem frame37 : portion store 37 1 := (portion.one (i:=37) (n:=3) (tailChecks.join
(tailChecks.one piece37_0_0)
(tailChecks.join
(tailChecks.one piece37_1_0)
(tailChecks.one piece37_2_0))) (by decide +kernel))
private theorem piece38_0_0 : rest store 38 0 0 = true := by decide +kernel
private theorem piece38_1_0 : rest store 38 1 0 = true := by decide +kernel
private theorem piece38_2_0 : rest store 38 2 0 = true := by decide +kernel
private theorem frame38 : portion store 38 1 := (portion.one (i:=38) (n:=3) (tailChecks.join
(tailChecks.one piece38_0_0)
(tailChecks.join
(tailChecks.one piece38_1_0)
(tailChecks.one piece38_2_0))) (by decide +kernel))
private theorem frame39 : portion store 39 1 := (portion.one (i:=39) (n:=1) (tailChecks.one (show rest store 39 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame40 : portion store 40 1 := (portion.one (i:=40) (n:=1) (tailChecks.one (show rest store 40 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame41 : portion store 41 1 := (portion.one (i:=41) (n:=1) (tailChecks.one (show rest store 41 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame42 : portion store 42 1 := (portion.one (i:=42) (n:=1) (tailChecks.one (show rest store 42 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame43 : portion store 43 1 := (portion.one (i:=43) (n:=1) (tailChecks.one (show rest store 43 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame44 : portion store 44 1 := (portion.one (i:=44) (n:=1) (tailChecks.one (show rest store 44 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame45 : portion store 45 1 := (portion.one (i:=45) (n:=1) (tailChecks.one (show rest store 45 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece46_0_0 : rest store 46 0 0 = true := by decide +kernel
private theorem piece46_1_0 : rest store 46 1 0 = true := by decide +kernel
private theorem piece46_2_0 : rest store 46 2 0 = true := by decide +kernel
private theorem piece46_3_0 : rest store 46 3 0 = true := by decide +kernel
private theorem piece46_4_0 : rest store 46 4 0 = true := by decide +kernel
private theorem piece46_5_0 : rest store 46 5 0 = true := by decide +kernel
private theorem piece46_6_0 : rest store 46 6 0 = true := by decide +kernel
private theorem piece46_7_0 : rest store 46 7 0 = true := by decide +kernel
private theorem piece46_8_0 : rest store 46 8 0 = true := by decide +kernel
private theorem piece46_9_0 : rest store 46 9 0 = true := by decide +kernel
private theorem piece46_10_0 : rest store 46 10 0 = true := by decide +kernel
private theorem piece46_11_0 : rest store 46 11 0 = true := by decide +kernel
private theorem piece46_12_0 : rest store 46 12 0 = true := by decide +kernel
private theorem piece46_13_0 : rest store 46 13 0 = true := by decide +kernel
private theorem piece46_14_0 : rest store 46 14 0 = true := by decide +kernel
private theorem piece46_15_0 : rest store 46 15 0 = true := by decide +kernel
private theorem piece46_16_0 : rest store 46 16 0 = true := by decide +kernel
private theorem piece46_17_0 : rest store 46 17 0 = true := by decide +kernel
private theorem piece46_18_0 : rest store 46 18 0 = true := by decide +kernel
private theorem piece46_19_0 : rest store 46 19 0 = true := by decide +kernel
private theorem piece46_20_0 : rest store 46 20 0 = true := by decide +kernel
private theorem frame46 : portion store 46 1 := (portion.one (i:=46) (n:=21) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece46_0_0)
(tailChecks.one piece46_1_0))
(tailChecks.join
(tailChecks.one piece46_2_0)
(tailChecks.join
(tailChecks.one piece46_3_0)
(tailChecks.one piece46_4_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece46_5_0)
(tailChecks.one piece46_6_0))
(tailChecks.join
(tailChecks.one piece46_7_0)
(tailChecks.join
(tailChecks.one piece46_8_0)
(tailChecks.one piece46_9_0)))))
(tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece46_10_0)
(tailChecks.one piece46_11_0))
(tailChecks.join
(tailChecks.one piece46_12_0)
(tailChecks.join
(tailChecks.one piece46_13_0)
(tailChecks.one piece46_14_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece46_15_0)
(tailChecks.join
(tailChecks.one piece46_16_0)
(tailChecks.one piece46_17_0)))
(tailChecks.join
(tailChecks.one piece46_18_0)
(tailChecks.join
(tailChecks.one piece46_19_0)
(tailChecks.one piece46_20_0)))))) (by decide +kernel))
theorem part2 : portion store 9 38 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame9
frame10)
(portion.join
frame11
frame12))
(portion.join
(portion.join
frame13
frame14)
(portion.join
frame15
(portion.join
frame16
frame17))))
(portion.join
(portion.join
(portion.join
frame18
frame19)
(portion.join
frame20
(portion.join
frame21
frame22)))
(portion.join
(portion.join
frame23
frame24)
(portion.join
frame25
(portion.join
frame26
frame27)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame28
frame29)
(portion.join
frame30
frame31))
(portion.join
(portion.join
frame32
frame33)
(portion.join
frame34
(portion.join
frame35
frame36))))
(portion.join
(portion.join
(portion.join
frame37
frame38)
(portion.join
frame39
(portion.join
frame40
frame41)))
(portion.join
(portion.join
frame42
frame43)
(portion.join
frame44
(portion.join
frame45
frame46))))))
end SquareFreeLists.QueryBatch
