module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2656_0_0 : part store 2656 0 0 156 = true := by decide +kernel
private theorem piece2656_0_156 : part store 2656 0 156 156 = true := by decide +kernel
private theorem piece2656_0_312 : part store 2656 0 312 157 = true := by decide +kernel
private theorem piece2656_0_469 : part store 2656 0 469 156 = true := by decide +kernel
private theorem piece2656_0_625 : part store 2656 0 625 156 = true := by decide +kernel
private theorem piece2656_0_781 : rest store 2656 0 781 = true := by decide +kernel
private theorem piece2656_1_0 : part store 2656 1 0 156 = true := by decide +kernel
private theorem piece2656_1_156 : part store 2656 1 156 156 = true := by decide +kernel
private theorem piece2656_1_312 : part store 2656 1 312 157 = true := by decide +kernel
private theorem piece2656_1_469 : part store 2656 1 469 156 = true := by decide +kernel
private theorem piece2656_1_625 : part store 2656 1 625 156 = true := by decide +kernel
private theorem piece2656_1_781 : rest store 2656 1 781 = true := by decide +kernel
private theorem piece2656_2_0 : part store 2656 2 0 156 = true := by decide +kernel
private theorem piece2656_2_156 : part store 2656 2 156 156 = true := by decide +kernel
private theorem piece2656_2_312 : part store 2656 2 312 157 = true := by decide +kernel
private theorem piece2656_2_469 : part store 2656 2 469 156 = true := by decide +kernel
private theorem piece2656_2_625 : part store 2656 2 625 156 = true := by decide +kernel
private theorem piece2656_2_781 : rest store 2656 2 781 = true := by decide +kernel
private theorem piece2656_3_0 : part store 2656 3 0 156 = true := by decide +kernel
private theorem piece2656_3_156 : part store 2656 3 156 156 = true := by decide +kernel
private theorem piece2656_3_312 : part store 2656 3 312 157 = true := by decide +kernel
private theorem piece2656_3_469 : part store 2656 3 469 156 = true := by decide +kernel
private theorem piece2656_3_625 : part store 2656 3 625 156 = true := by decide +kernel
private theorem piece2656_3_781 : rest store 2656 3 781 = true := by decide +kernel
private theorem piece2656_4_0 : part store 2656 4 0 156 = true := by decide +kernel
private theorem piece2656_4_156 : part store 2656 4 156 156 = true := by decide +kernel
private theorem piece2656_4_312 : part store 2656 4 312 157 = true := by decide +kernel
private theorem piece2656_4_469 : part store 2656 4 469 156 = true := by decide +kernel
private theorem piece2656_4_625 : part store 2656 4 625 156 = true := by decide +kernel
private theorem piece2656_4_781 : rest store 2656 4 781 = true := by decide +kernel
private theorem frame2656 : portion store 2656 1 := (portion.one (i:=2656) (n:=5) (tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2656_0_0
(rest.prepend (a:=156) (n:=156) piece2656_0_156
(rest.prepend (a:=312) (n:=157) piece2656_0_312
(rest.prepend (a:=469) (n:=156) piece2656_0_469
(rest.prepend (a:=625) (n:=156) piece2656_0_625
piece2656_0_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2656_1_0
(rest.prepend (a:=156) (n:=156) piece2656_1_156
(rest.prepend (a:=312) (n:=157) piece2656_1_312
(rest.prepend (a:=469) (n:=156) piece2656_1_469
(rest.prepend (a:=625) (n:=156) piece2656_1_625
piece2656_1_781)))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2656_2_0
(rest.prepend (a:=156) (n:=156) piece2656_2_156
(rest.prepend (a:=312) (n:=157) piece2656_2_312
(rest.prepend (a:=469) (n:=156) piece2656_2_469
(rest.prepend (a:=625) (n:=156) piece2656_2_625
piece2656_2_781))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2656_3_0
(rest.prepend (a:=156) (n:=156) piece2656_3_156
(rest.prepend (a:=312) (n:=157) piece2656_3_312
(rest.prepend (a:=469) (n:=156) piece2656_3_469
(rest.prepend (a:=625) (n:=156) piece2656_3_625
piece2656_3_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2656_4_0
(rest.prepend (a:=156) (n:=156) piece2656_4_156
(rest.prepend (a:=312) (n:=157) piece2656_4_312
(rest.prepend (a:=469) (n:=156) piece2656_4_469
(rest.prepend (a:=625) (n:=156) piece2656_4_625
piece2656_4_781))))))))) (by decide +kernel))
private theorem piece2657_0_0 : part store 2657 0 0 143 = true := by decide +kernel
private theorem piece2657_0_143 : part store 2657 0 143 143 = true := by decide +kernel
private theorem piece2657_0_286 : part store 2657 0 286 143 = true := by decide +kernel
private theorem piece2657_0_429 : part store 2657 0 429 143 = true := by decide +kernel
private theorem piece2657_0_572 : rest store 2657 0 572 = true := by decide +kernel
private theorem piece2657_1_0 : part store 2657 1 0 143 = true := by decide +kernel
private theorem piece2657_1_143 : part store 2657 1 143 143 = true := by decide +kernel
private theorem piece2657_1_286 : part store 2657 1 286 143 = true := by decide +kernel
private theorem piece2657_1_429 : part store 2657 1 429 143 = true := by decide +kernel
private theorem piece2657_1_572 : rest store 2657 1 572 = true := by decide +kernel
private theorem piece2657_2_0 : part store 2657 2 0 143 = true := by decide +kernel
private theorem piece2657_2_143 : part store 2657 2 143 143 = true := by decide +kernel
private theorem piece2657_2_286 : part store 2657 2 286 143 = true := by decide +kernel
private theorem piece2657_2_429 : part store 2657 2 429 143 = true := by decide +kernel
private theorem piece2657_2_572 : rest store 2657 2 572 = true := by decide +kernel
private theorem piece2657_3_0 : part store 2657 3 0 143 = true := by decide +kernel
private theorem piece2657_3_143 : part store 2657 3 143 143 = true := by decide +kernel
private theorem piece2657_3_286 : part store 2657 3 286 143 = true := by decide +kernel
private theorem piece2657_3_429 : part store 2657 3 429 143 = true := by decide +kernel
private theorem piece2657_3_572 : rest store 2657 3 572 = true := by decide +kernel
private theorem piece2657_4_0 : part store 2657 4 0 143 = true := by decide +kernel
private theorem piece2657_4_143 : part store 2657 4 143 143 = true := by decide +kernel
private theorem piece2657_4_286 : part store 2657 4 286 143 = true := by decide +kernel
private theorem piece2657_4_429 : part store 2657 4 429 143 = true := by decide +kernel
private theorem piece2657_4_572 : rest store 2657 4 572 = true := by decide +kernel
private theorem frame2657 : portion store 2657 1 := (portion.one (i:=2657) (n:=5) (tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2657_0_0
(rest.prepend (a:=143) (n:=143) piece2657_0_143
(rest.prepend (a:=286) (n:=143) piece2657_0_286
(rest.prepend (a:=429) (n:=143) piece2657_0_429
piece2657_0_572)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2657_1_0
(rest.prepend (a:=143) (n:=143) piece2657_1_143
(rest.prepend (a:=286) (n:=143) piece2657_1_286
(rest.prepend (a:=429) (n:=143) piece2657_1_429
piece2657_1_572))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2657_2_0
(rest.prepend (a:=143) (n:=143) piece2657_2_143
(rest.prepend (a:=286) (n:=143) piece2657_2_286
(rest.prepend (a:=429) (n:=143) piece2657_2_429
piece2657_2_572)))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2657_3_0
(rest.prepend (a:=143) (n:=143) piece2657_3_143
(rest.prepend (a:=286) (n:=143) piece2657_3_286
(rest.prepend (a:=429) (n:=143) piece2657_3_429
piece2657_3_572)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2657_4_0
(rest.prepend (a:=143) (n:=143) piece2657_4_143
(rest.prepend (a:=286) (n:=143) piece2657_4_286
(rest.prepend (a:=429) (n:=143) piece2657_4_429
piece2657_4_572)))))))) (by decide +kernel))
private theorem piece2658_0_0 : part store 2658 0 0 86 = true := by decide +kernel
private theorem piece2658_0_86 : rest store 2658 0 86 = true := by decide +kernel
private theorem piece2658_1_0 : part store 2658 1 0 86 = true := by decide +kernel
private theorem piece2658_1_86 : rest store 2658 1 86 = true := by decide +kernel
private theorem frame2658 : portion store 2658 1 := (portion.one (i:=2658) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2658_0_0
piece2658_0_86))
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2658_1_0
piece2658_1_86))) (by decide +kernel))
private theorem frame2659 : portion store 2659 1 := (portion.one (i:=2659) (n:=1) (tailChecks.one (show rest store 2659 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2660_0_0 : rest store 2660 0 0 = true := by decide +kernel
private theorem piece2660_1_0 : rest store 2660 1 0 = true := by decide +kernel
private theorem frame2660 : portion store 2660 1 := (portion.one (i:=2660) (n:=2) (tailChecks.join
(tailChecks.one piece2660_0_0)
(tailChecks.one piece2660_1_0)) (by decide +kernel))
private theorem frame2661 : portion store 2661 1 := (portion.one (i:=2661) (n:=1) (tailChecks.one (show rest store 2661 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2662_0_0 : part store 2662 0 0 148 = true := by decide +kernel
private theorem piece2662_0_148 : part store 2662 0 148 148 = true := by decide +kernel
private theorem piece2662_0_296 : part store 2662 0 296 148 = true := by decide +kernel
private theorem piece2662_0_444 : part store 2662 0 444 148 = true := by decide +kernel
private theorem piece2662_0_592 : part store 2662 0 592 148 = true := by decide +kernel
private theorem piece2662_0_740 : rest store 2662 0 740 = true := by decide +kernel
private theorem frame2662 : portion store 2662 1 := (portion.one (i:=2662) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=148) piece2662_0_0
(rest.prepend (a:=148) (n:=148) piece2662_0_148
(rest.prepend (a:=296) (n:=148) piece2662_0_296
(rest.prepend (a:=444) (n:=148) piece2662_0_444
(rest.prepend (a:=592) (n:=148) piece2662_0_592
piece2662_0_740)))))) (by decide +kernel))
theorem part36 : portion store 2656 7 := (portion.join
(portion.join
frame2656
(portion.join
frame2657
frame2658))
(portion.join
(portion.join
frame2659
frame2660)
(portion.join
frame2661
frame2662)))
end SquareFreeLists.QueryBatch
