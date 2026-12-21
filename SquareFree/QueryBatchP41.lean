module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2671_0_0 : part store 2671 0 0 156 = true := by decide +kernel
private theorem piece2671_0_156 : part store 2671 0 156 156 = true := by decide +kernel
private theorem piece2671_0_312 : part store 2671 0 312 157 = true := by decide +kernel
private theorem piece2671_0_469 : part store 2671 0 469 156 = true := by decide +kernel
private theorem piece2671_0_625 : part store 2671 0 625 156 = true := by decide +kernel
private theorem piece2671_0_781 : rest store 2671 0 781 = true := by decide +kernel
private theorem piece2671_1_0 : part store 2671 1 0 156 = true := by decide +kernel
private theorem piece2671_1_156 : part store 2671 1 156 156 = true := by decide +kernel
private theorem piece2671_1_312 : part store 2671 1 312 157 = true := by decide +kernel
private theorem piece2671_1_469 : part store 2671 1 469 156 = true := by decide +kernel
private theorem piece2671_1_625 : part store 2671 1 625 156 = true := by decide +kernel
private theorem piece2671_1_781 : rest store 2671 1 781 = true := by decide +kernel
private theorem piece2671_2_0 : part store 2671 2 0 156 = true := by decide +kernel
private theorem piece2671_2_156 : part store 2671 2 156 156 = true := by decide +kernel
private theorem piece2671_2_312 : part store 2671 2 312 157 = true := by decide +kernel
private theorem piece2671_2_469 : part store 2671 2 469 156 = true := by decide +kernel
private theorem piece2671_2_625 : part store 2671 2 625 156 = true := by decide +kernel
private theorem piece2671_2_781 : rest store 2671 2 781 = true := by decide +kernel
private theorem piece2671_3_0 : part store 2671 3 0 156 = true := by decide +kernel
private theorem piece2671_3_156 : part store 2671 3 156 156 = true := by decide +kernel
private theorem piece2671_3_312 : part store 2671 3 312 157 = true := by decide +kernel
private theorem piece2671_3_469 : part store 2671 3 469 156 = true := by decide +kernel
private theorem piece2671_3_625 : part store 2671 3 625 156 = true := by decide +kernel
private theorem piece2671_3_781 : rest store 2671 3 781 = true := by decide +kernel
private theorem piece2671_4_0 : part store 2671 4 0 156 = true := by decide +kernel
private theorem piece2671_4_156 : part store 2671 4 156 156 = true := by decide +kernel
private theorem piece2671_4_312 : part store 2671 4 312 157 = true := by decide +kernel
private theorem piece2671_4_469 : part store 2671 4 469 156 = true := by decide +kernel
private theorem piece2671_4_625 : part store 2671 4 625 156 = true := by decide +kernel
private theorem piece2671_4_781 : rest store 2671 4 781 = true := by decide +kernel
private theorem piece2671_5_0 : part store 2671 5 0 156 = true := by decide +kernel
private theorem piece2671_5_156 : part store 2671 5 156 156 = true := by decide +kernel
private theorem piece2671_5_312 : part store 2671 5 312 157 = true := by decide +kernel
private theorem piece2671_5_469 : part store 2671 5 469 156 = true := by decide +kernel
private theorem piece2671_5_625 : part store 2671 5 625 156 = true := by decide +kernel
private theorem piece2671_5_781 : rest store 2671 5 781 = true := by decide +kernel
private theorem piece2671_6_0 : part store 2671 6 0 156 = true := by decide +kernel
private theorem piece2671_6_156 : part store 2671 6 156 156 = true := by decide +kernel
private theorem piece2671_6_312 : part store 2671 6 312 157 = true := by decide +kernel
private theorem piece2671_6_469 : part store 2671 6 469 156 = true := by decide +kernel
private theorem piece2671_6_625 : part store 2671 6 625 156 = true := by decide +kernel
private theorem piece2671_6_781 : rest store 2671 6 781 = true := by decide +kernel
private theorem piece2671_7_0 : part store 2671 7 0 156 = true := by decide +kernel
private theorem piece2671_7_156 : part store 2671 7 156 156 = true := by decide +kernel
private theorem piece2671_7_312 : part store 2671 7 312 157 = true := by decide +kernel
private theorem piece2671_7_469 : part store 2671 7 469 156 = true := by decide +kernel
private theorem piece2671_7_625 : part store 2671 7 625 156 = true := by decide +kernel
private theorem piece2671_7_781 : rest store 2671 7 781 = true := by decide +kernel
private theorem piece2671_8_0 : part store 2671 8 0 156 = true := by decide +kernel
private theorem piece2671_8_156 : part store 2671 8 156 156 = true := by decide +kernel
private theorem piece2671_8_312 : part store 2671 8 312 157 = true := by decide +kernel
private theorem piece2671_8_469 : part store 2671 8 469 156 = true := by decide +kernel
private theorem piece2671_8_625 : part store 2671 8 625 156 = true := by decide +kernel
private theorem piece2671_8_781 : rest store 2671 8 781 = true := by decide +kernel
private theorem piece2671_9_0 : part store 2671 9 0 156 = true := by decide +kernel
private theorem piece2671_9_156 : part store 2671 9 156 156 = true := by decide +kernel
private theorem piece2671_9_312 : part store 2671 9 312 157 = true := by decide +kernel
private theorem piece2671_9_469 : part store 2671 9 469 156 = true := by decide +kernel
private theorem piece2671_9_625 : part store 2671 9 625 156 = true := by decide +kernel
private theorem piece2671_9_781 : rest store 2671 9 781 = true := by decide +kernel
private theorem piece2671_10_0 : part store 2671 10 0 156 = true := by decide +kernel
private theorem piece2671_10_156 : part store 2671 10 156 156 = true := by decide +kernel
private theorem piece2671_10_312 : part store 2671 10 312 157 = true := by decide +kernel
private theorem piece2671_10_469 : part store 2671 10 469 156 = true := by decide +kernel
private theorem piece2671_10_625 : part store 2671 10 625 156 = true := by decide +kernel
private theorem piece2671_10_781 : rest store 2671 10 781 = true := by decide +kernel
private theorem piece2671_11_0 : part store 2671 11 0 156 = true := by decide +kernel
private theorem piece2671_11_156 : part store 2671 11 156 156 = true := by decide +kernel
private theorem piece2671_11_312 : part store 2671 11 312 157 = true := by decide +kernel
private theorem piece2671_11_469 : part store 2671 11 469 156 = true := by decide +kernel
private theorem piece2671_11_625 : part store 2671 11 625 156 = true := by decide +kernel
private theorem piece2671_11_781 : rest store 2671 11 781 = true := by decide +kernel
private theorem piece2671_12_0 : part store 2671 12 0 156 = true := by decide +kernel
private theorem piece2671_12_156 : part store 2671 12 156 156 = true := by decide +kernel
private theorem piece2671_12_312 : part store 2671 12 312 157 = true := by decide +kernel
private theorem piece2671_12_469 : part store 2671 12 469 156 = true := by decide +kernel
private theorem piece2671_12_625 : part store 2671 12 625 156 = true := by decide +kernel
private theorem piece2671_12_781 : rest store 2671 12 781 = true := by decide +kernel
theorem part41 : portion store 2671 1 := (portion.one (i:=2671) (n:=13) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2671_0_0
(rest.prepend (a:=156) (n:=156) piece2671_0_156
(rest.prepend (a:=312) (n:=157) piece2671_0_312
(rest.prepend (a:=469) (n:=156) piece2671_0_469
(rest.prepend (a:=625) (n:=156) piece2671_0_625
piece2671_0_781))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2671_1_0
(rest.prepend (a:=156) (n:=156) piece2671_1_156
(rest.prepend (a:=312) (n:=157) piece2671_1_312
(rest.prepend (a:=469) (n:=156) piece2671_1_469
(rest.prepend (a:=625) (n:=156) piece2671_1_625
piece2671_1_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2671_2_0
(rest.prepend (a:=156) (n:=156) piece2671_2_156
(rest.prepend (a:=312) (n:=157) piece2671_2_312
(rest.prepend (a:=469) (n:=156) piece2671_2_469
(rest.prepend (a:=625) (n:=156) piece2671_2_625
piece2671_2_781))))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2671_3_0
(rest.prepend (a:=156) (n:=156) piece2671_3_156
(rest.prepend (a:=312) (n:=157) piece2671_3_312
(rest.prepend (a:=469) (n:=156) piece2671_3_469
(rest.prepend (a:=625) (n:=156) piece2671_3_625
piece2671_3_781))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2671_4_0
(rest.prepend (a:=156) (n:=156) piece2671_4_156
(rest.prepend (a:=312) (n:=157) piece2671_4_312
(rest.prepend (a:=469) (n:=156) piece2671_4_469
(rest.prepend (a:=625) (n:=156) piece2671_4_625
piece2671_4_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2671_5_0
(rest.prepend (a:=156) (n:=156) piece2671_5_156
(rest.prepend (a:=312) (n:=157) piece2671_5_312
(rest.prepend (a:=469) (n:=156) piece2671_5_469
(rest.prepend (a:=625) (n:=156) piece2671_5_625
piece2671_5_781)))))))))
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2671_6_0
(rest.prepend (a:=156) (n:=156) piece2671_6_156
(rest.prepend (a:=312) (n:=157) piece2671_6_312
(rest.prepend (a:=469) (n:=156) piece2671_6_469
(rest.prepend (a:=625) (n:=156) piece2671_6_625
piece2671_6_781))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2671_7_0
(rest.prepend (a:=156) (n:=156) piece2671_7_156
(rest.prepend (a:=312) (n:=157) piece2671_7_312
(rest.prepend (a:=469) (n:=156) piece2671_7_469
(rest.prepend (a:=625) (n:=156) piece2671_7_625
piece2671_7_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2671_8_0
(rest.prepend (a:=156) (n:=156) piece2671_8_156
(rest.prepend (a:=312) (n:=157) piece2671_8_312
(rest.prepend (a:=469) (n:=156) piece2671_8_469
(rest.prepend (a:=625) (n:=156) piece2671_8_625
piece2671_8_781))))))))
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2671_9_0
(rest.prepend (a:=156) (n:=156) piece2671_9_156
(rest.prepend (a:=312) (n:=157) piece2671_9_312
(rest.prepend (a:=469) (n:=156) piece2671_9_469
(rest.prepend (a:=625) (n:=156) piece2671_9_625
piece2671_9_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2671_10_0
(rest.prepend (a:=156) (n:=156) piece2671_10_156
(rest.prepend (a:=312) (n:=157) piece2671_10_312
(rest.prepend (a:=469) (n:=156) piece2671_10_469
(rest.prepend (a:=625) (n:=156) piece2671_10_625
piece2671_10_781)))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2671_11_0
(rest.prepend (a:=156) (n:=156) piece2671_11_156
(rest.prepend (a:=312) (n:=157) piece2671_11_312
(rest.prepend (a:=469) (n:=156) piece2671_11_469
(rest.prepend (a:=625) (n:=156) piece2671_11_625
piece2671_11_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2671_12_0
(rest.prepend (a:=156) (n:=156) piece2671_12_156
(rest.prepend (a:=312) (n:=157) piece2671_12_312
(rest.prepend (a:=469) (n:=156) piece2671_12_469
(rest.prepend (a:=625) (n:=156) piece2671_12_625
piece2671_12_781)))))))))) (by decide +kernel))
end SquareFreeLists.QueryBatch
