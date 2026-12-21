module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2672_0_0 : part store 2672 0 0 156 = true := by decide +kernel
private theorem piece2672_0_156 : part store 2672 0 156 156 = true := by decide +kernel
private theorem piece2672_0_312 : part store 2672 0 312 157 = true := by decide +kernel
private theorem piece2672_0_469 : part store 2672 0 469 156 = true := by decide +kernel
private theorem piece2672_0_625 : part store 2672 0 625 156 = true := by decide +kernel
private theorem piece2672_0_781 : rest store 2672 0 781 = true := by decide +kernel
private theorem piece2672_1_0 : part store 2672 1 0 156 = true := by decide +kernel
private theorem piece2672_1_156 : part store 2672 1 156 156 = true := by decide +kernel
private theorem piece2672_1_312 : part store 2672 1 312 157 = true := by decide +kernel
private theorem piece2672_1_469 : part store 2672 1 469 156 = true := by decide +kernel
private theorem piece2672_1_625 : part store 2672 1 625 156 = true := by decide +kernel
private theorem piece2672_1_781 : rest store 2672 1 781 = true := by decide +kernel
private theorem piece2672_2_0 : part store 2672 2 0 156 = true := by decide +kernel
private theorem piece2672_2_156 : part store 2672 2 156 156 = true := by decide +kernel
private theorem piece2672_2_312 : part store 2672 2 312 157 = true := by decide +kernel
private theorem piece2672_2_469 : part store 2672 2 469 156 = true := by decide +kernel
private theorem piece2672_2_625 : part store 2672 2 625 156 = true := by decide +kernel
private theorem piece2672_2_781 : rest store 2672 2 781 = true := by decide +kernel
private theorem piece2672_3_0 : part store 2672 3 0 156 = true := by decide +kernel
private theorem piece2672_3_156 : part store 2672 3 156 156 = true := by decide +kernel
private theorem piece2672_3_312 : part store 2672 3 312 157 = true := by decide +kernel
private theorem piece2672_3_469 : part store 2672 3 469 156 = true := by decide +kernel
private theorem piece2672_3_625 : part store 2672 3 625 156 = true := by decide +kernel
private theorem piece2672_3_781 : rest store 2672 3 781 = true := by decide +kernel
private theorem piece2672_4_0 : part store 2672 4 0 156 = true := by decide +kernel
private theorem piece2672_4_156 : part store 2672 4 156 156 = true := by decide +kernel
private theorem piece2672_4_312 : part store 2672 4 312 157 = true := by decide +kernel
private theorem piece2672_4_469 : part store 2672 4 469 156 = true := by decide +kernel
private theorem piece2672_4_625 : part store 2672 4 625 156 = true := by decide +kernel
private theorem piece2672_4_781 : rest store 2672 4 781 = true := by decide +kernel
private theorem piece2672_5_0 : part store 2672 5 0 156 = true := by decide +kernel
private theorem piece2672_5_156 : part store 2672 5 156 156 = true := by decide +kernel
private theorem piece2672_5_312 : part store 2672 5 312 157 = true := by decide +kernel
private theorem piece2672_5_469 : part store 2672 5 469 156 = true := by decide +kernel
private theorem piece2672_5_625 : part store 2672 5 625 156 = true := by decide +kernel
private theorem piece2672_5_781 : rest store 2672 5 781 = true := by decide +kernel
private theorem piece2672_6_0 : part store 2672 6 0 156 = true := by decide +kernel
private theorem piece2672_6_156 : part store 2672 6 156 156 = true := by decide +kernel
private theorem piece2672_6_312 : part store 2672 6 312 157 = true := by decide +kernel
private theorem piece2672_6_469 : part store 2672 6 469 156 = true := by decide +kernel
private theorem piece2672_6_625 : part store 2672 6 625 156 = true := by decide +kernel
private theorem piece2672_6_781 : rest store 2672 6 781 = true := by decide +kernel
private theorem piece2672_7_0 : part store 2672 7 0 156 = true := by decide +kernel
private theorem piece2672_7_156 : part store 2672 7 156 156 = true := by decide +kernel
private theorem piece2672_7_312 : part store 2672 7 312 157 = true := by decide +kernel
private theorem piece2672_7_469 : part store 2672 7 469 156 = true := by decide +kernel
private theorem piece2672_7_625 : part store 2672 7 625 156 = true := by decide +kernel
private theorem piece2672_7_781 : rest store 2672 7 781 = true := by decide +kernel
theorem part42 : portion store 2672 1 := (portion.one (i:=2672) (n:=8) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2672_0_0
(rest.prepend (a:=156) (n:=156) piece2672_0_156
(rest.prepend (a:=312) (n:=157) piece2672_0_312
(rest.prepend (a:=469) (n:=156) piece2672_0_469
(rest.prepend (a:=625) (n:=156) piece2672_0_625
piece2672_0_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2672_1_0
(rest.prepend (a:=156) (n:=156) piece2672_1_156
(rest.prepend (a:=312) (n:=157) piece2672_1_312
(rest.prepend (a:=469) (n:=156) piece2672_1_469
(rest.prepend (a:=625) (n:=156) piece2672_1_625
piece2672_1_781)))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2672_2_0
(rest.prepend (a:=156) (n:=156) piece2672_2_156
(rest.prepend (a:=312) (n:=157) piece2672_2_312
(rest.prepend (a:=469) (n:=156) piece2672_2_469
(rest.prepend (a:=625) (n:=156) piece2672_2_625
piece2672_2_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2672_3_0
(rest.prepend (a:=156) (n:=156) piece2672_3_156
(rest.prepend (a:=312) (n:=157) piece2672_3_312
(rest.prepend (a:=469) (n:=156) piece2672_3_469
(rest.prepend (a:=625) (n:=156) piece2672_3_625
piece2672_3_781))))))))
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2672_4_0
(rest.prepend (a:=156) (n:=156) piece2672_4_156
(rest.prepend (a:=312) (n:=157) piece2672_4_312
(rest.prepend (a:=469) (n:=156) piece2672_4_469
(rest.prepend (a:=625) (n:=156) piece2672_4_625
piece2672_4_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2672_5_0
(rest.prepend (a:=156) (n:=156) piece2672_5_156
(rest.prepend (a:=312) (n:=157) piece2672_5_312
(rest.prepend (a:=469) (n:=156) piece2672_5_469
(rest.prepend (a:=625) (n:=156) piece2672_5_625
piece2672_5_781)))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2672_6_0
(rest.prepend (a:=156) (n:=156) piece2672_6_156
(rest.prepend (a:=312) (n:=157) piece2672_6_312
(rest.prepend (a:=469) (n:=156) piece2672_6_469
(rest.prepend (a:=625) (n:=156) piece2672_6_625
piece2672_6_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2672_7_0
(rest.prepend (a:=156) (n:=156) piece2672_7_156
(rest.prepend (a:=312) (n:=157) piece2672_7_312
(rest.prepend (a:=469) (n:=156) piece2672_7_469
(rest.prepend (a:=625) (n:=156) piece2672_7_625
piece2672_7_781))))))))) (by decide +kernel))
end SquareFreeLists.QueryBatch
