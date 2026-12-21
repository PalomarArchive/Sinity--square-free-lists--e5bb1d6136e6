module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2675_0_0 : part store 2675 0 0 156 = true := by decide +kernel
private theorem piece2675_0_156 : part store 2675 0 156 156 = true := by decide +kernel
private theorem piece2675_0_312 : part store 2675 0 312 157 = true := by decide +kernel
private theorem piece2675_0_469 : part store 2675 0 469 156 = true := by decide +kernel
private theorem piece2675_0_625 : part store 2675 0 625 156 = true := by decide +kernel
private theorem piece2675_0_781 : rest store 2675 0 781 = true := by decide +kernel
private theorem piece2675_1_0 : part store 2675 1 0 156 = true := by decide +kernel
private theorem piece2675_1_156 : part store 2675 1 156 156 = true := by decide +kernel
private theorem piece2675_1_312 : part store 2675 1 312 157 = true := by decide +kernel
private theorem piece2675_1_469 : part store 2675 1 469 156 = true := by decide +kernel
private theorem piece2675_1_625 : part store 2675 1 625 156 = true := by decide +kernel
private theorem piece2675_1_781 : rest store 2675 1 781 = true := by decide +kernel
private theorem piece2675_2_0 : part store 2675 2 0 156 = true := by decide +kernel
private theorem piece2675_2_156 : part store 2675 2 156 156 = true := by decide +kernel
private theorem piece2675_2_312 : part store 2675 2 312 157 = true := by decide +kernel
private theorem piece2675_2_469 : part store 2675 2 469 156 = true := by decide +kernel
private theorem piece2675_2_625 : part store 2675 2 625 156 = true := by decide +kernel
private theorem piece2675_2_781 : rest store 2675 2 781 = true := by decide +kernel
private theorem piece2675_3_0 : part store 2675 3 0 156 = true := by decide +kernel
private theorem piece2675_3_156 : part store 2675 3 156 156 = true := by decide +kernel
private theorem piece2675_3_312 : part store 2675 3 312 157 = true := by decide +kernel
private theorem piece2675_3_469 : part store 2675 3 469 156 = true := by decide +kernel
private theorem piece2675_3_625 : part store 2675 3 625 156 = true := by decide +kernel
private theorem piece2675_3_781 : rest store 2675 3 781 = true := by decide +kernel
private theorem piece2675_4_0 : part store 2675 4 0 156 = true := by decide +kernel
private theorem piece2675_4_156 : part store 2675 4 156 156 = true := by decide +kernel
private theorem piece2675_4_312 : part store 2675 4 312 157 = true := by decide +kernel
private theorem piece2675_4_469 : part store 2675 4 469 156 = true := by decide +kernel
private theorem piece2675_4_625 : part store 2675 4 625 156 = true := by decide +kernel
private theorem piece2675_4_781 : rest store 2675 4 781 = true := by decide +kernel
private theorem frame2675 : portion store 2675 1 := (portion.one (i:=2675) (n:=5) (tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2675_0_0
(rest.prepend (a:=156) (n:=156) piece2675_0_156
(rest.prepend (a:=312) (n:=157) piece2675_0_312
(rest.prepend (a:=469) (n:=156) piece2675_0_469
(rest.prepend (a:=625) (n:=156) piece2675_0_625
piece2675_0_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2675_1_0
(rest.prepend (a:=156) (n:=156) piece2675_1_156
(rest.prepend (a:=312) (n:=157) piece2675_1_312
(rest.prepend (a:=469) (n:=156) piece2675_1_469
(rest.prepend (a:=625) (n:=156) piece2675_1_625
piece2675_1_781)))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2675_2_0
(rest.prepend (a:=156) (n:=156) piece2675_2_156
(rest.prepend (a:=312) (n:=157) piece2675_2_312
(rest.prepend (a:=469) (n:=156) piece2675_2_469
(rest.prepend (a:=625) (n:=156) piece2675_2_625
piece2675_2_781))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2675_3_0
(rest.prepend (a:=156) (n:=156) piece2675_3_156
(rest.prepend (a:=312) (n:=157) piece2675_3_312
(rest.prepend (a:=469) (n:=156) piece2675_3_469
(rest.prepend (a:=625) (n:=156) piece2675_3_625
piece2675_3_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2675_4_0
(rest.prepend (a:=156) (n:=156) piece2675_4_156
(rest.prepend (a:=312) (n:=157) piece2675_4_312
(rest.prepend (a:=469) (n:=156) piece2675_4_469
(rest.prepend (a:=625) (n:=156) piece2675_4_625
piece2675_4_781))))))))) (by decide +kernel))
private theorem frame2676 : portion store 2676 1 := (portion.one (i:=2676) (n:=1) (tailChecks.one (show rest store 2676 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2677_0_0 : part store 2677 0 0 156 = true := by decide +kernel
private theorem piece2677_0_156 : part store 2677 0 156 156 = true := by decide +kernel
private theorem piece2677_0_312 : part store 2677 0 312 157 = true := by decide +kernel
private theorem piece2677_0_469 : part store 2677 0 469 156 = true := by decide +kernel
private theorem piece2677_0_625 : part store 2677 0 625 156 = true := by decide +kernel
private theorem piece2677_0_781 : rest store 2677 0 781 = true := by decide +kernel
private theorem piece2677_1_0 : part store 2677 1 0 156 = true := by decide +kernel
private theorem piece2677_1_156 : part store 2677 1 156 156 = true := by decide +kernel
private theorem piece2677_1_312 : part store 2677 1 312 157 = true := by decide +kernel
private theorem piece2677_1_469 : part store 2677 1 469 156 = true := by decide +kernel
private theorem piece2677_1_625 : part store 2677 1 625 156 = true := by decide +kernel
private theorem piece2677_1_781 : rest store 2677 1 781 = true := by decide +kernel
private theorem frame2677 : portion store 2677 1 := (portion.one (i:=2677) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2677_0_0
(rest.prepend (a:=156) (n:=156) piece2677_0_156
(rest.prepend (a:=312) (n:=157) piece2677_0_312
(rest.prepend (a:=469) (n:=156) piece2677_0_469
(rest.prepend (a:=625) (n:=156) piece2677_0_625
piece2677_0_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2677_1_0
(rest.prepend (a:=156) (n:=156) piece2677_1_156
(rest.prepend (a:=312) (n:=157) piece2677_1_312
(rest.prepend (a:=469) (n:=156) piece2677_1_469
(rest.prepend (a:=625) (n:=156) piece2677_1_625
piece2677_1_781))))))) (by decide +kernel))
private theorem piece2678_0_0 : part store 2678 0 0 145 = true := by decide +kernel
private theorem piece2678_0_145 : part store 2678 0 145 145 = true := by decide +kernel
private theorem piece2678_0_290 : part store 2678 0 290 145 = true := by decide +kernel
private theorem piece2678_0_435 : part store 2678 0 435 145 = true := by decide +kernel
private theorem piece2678_0_580 : part store 2678 0 580 145 = true := by decide +kernel
private theorem piece2678_0_725 : part store 2678 0 725 145 = true := by decide +kernel
private theorem piece2678_0_870 : part store 2678 0 870 145 = true := by decide +kernel
private theorem piece2678_0_1015 : rest store 2678 0 1015 = true := by decide +kernel
private theorem piece2678_1_0 : part store 2678 1 0 145 = true := by decide +kernel
private theorem piece2678_1_145 : part store 2678 1 145 145 = true := by decide +kernel
private theorem piece2678_1_290 : part store 2678 1 290 145 = true := by decide +kernel
private theorem piece2678_1_435 : part store 2678 1 435 145 = true := by decide +kernel
private theorem piece2678_1_580 : part store 2678 1 580 145 = true := by decide +kernel
private theorem piece2678_1_725 : part store 2678 1 725 145 = true := by decide +kernel
private theorem piece2678_1_870 : part store 2678 1 870 145 = true := by decide +kernel
private theorem piece2678_1_1015 : rest store 2678 1 1015 = true := by decide +kernel
private theorem frame2678 : portion store 2678 1 := (portion.one (i:=2678) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2678_0_0
(rest.prepend (a:=145) (n:=145) piece2678_0_145
(rest.prepend (a:=290) (n:=145) piece2678_0_290
(rest.prepend (a:=435) (n:=145) piece2678_0_435
(rest.prepend (a:=580) (n:=145) piece2678_0_580
(rest.prepend (a:=725) (n:=145) piece2678_0_725
(rest.prepend (a:=870) (n:=145) piece2678_0_870
piece2678_0_1015))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2678_1_0
(rest.prepend (a:=145) (n:=145) piece2678_1_145
(rest.prepend (a:=290) (n:=145) piece2678_1_290
(rest.prepend (a:=435) (n:=145) piece2678_1_435
(rest.prepend (a:=580) (n:=145) piece2678_1_580
(rest.prepend (a:=725) (n:=145) piece2678_1_725
(rest.prepend (a:=870) (n:=145) piece2678_1_870
piece2678_1_1015))))))))) (by decide +kernel))
theorem part45 : portion store 2675 4 := (portion.join
(portion.join
frame2675
frame2676)
(portion.join
frame2677
frame2678))
end SquareFreeLists.QueryBatch
