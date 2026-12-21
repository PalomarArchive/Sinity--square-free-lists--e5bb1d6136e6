module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2673_0_0 : part store 2673 0 0 156 = true := by decide +kernel
private theorem piece2673_0_156 : part store 2673 0 156 156 = true := by decide +kernel
private theorem piece2673_0_312 : part store 2673 0 312 157 = true := by decide +kernel
private theorem piece2673_0_469 : part store 2673 0 469 156 = true := by decide +kernel
private theorem piece2673_0_625 : part store 2673 0 625 156 = true := by decide +kernel
private theorem piece2673_0_781 : rest store 2673 0 781 = true := by decide +kernel
private theorem piece2673_1_0 : part store 2673 1 0 156 = true := by decide +kernel
private theorem piece2673_1_156 : part store 2673 1 156 156 = true := by decide +kernel
private theorem piece2673_1_312 : part store 2673 1 312 157 = true := by decide +kernel
private theorem piece2673_1_469 : part store 2673 1 469 156 = true := by decide +kernel
private theorem piece2673_1_625 : part store 2673 1 625 156 = true := by decide +kernel
private theorem piece2673_1_781 : rest store 2673 1 781 = true := by decide +kernel
private theorem piece2673_2_0 : part store 2673 2 0 156 = true := by decide +kernel
private theorem piece2673_2_156 : part store 2673 2 156 156 = true := by decide +kernel
private theorem piece2673_2_312 : part store 2673 2 312 157 = true := by decide +kernel
private theorem piece2673_2_469 : part store 2673 2 469 156 = true := by decide +kernel
private theorem piece2673_2_625 : part store 2673 2 625 156 = true := by decide +kernel
private theorem piece2673_2_781 : rest store 2673 2 781 = true := by decide +kernel
private theorem piece2673_3_0 : part store 2673 3 0 156 = true := by decide +kernel
private theorem piece2673_3_156 : part store 2673 3 156 156 = true := by decide +kernel
private theorem piece2673_3_312 : part store 2673 3 312 157 = true := by decide +kernel
private theorem piece2673_3_469 : part store 2673 3 469 156 = true := by decide +kernel
private theorem piece2673_3_625 : part store 2673 3 625 156 = true := by decide +kernel
private theorem piece2673_3_781 : rest store 2673 3 781 = true := by decide +kernel
private theorem piece2673_4_0 : part store 2673 4 0 156 = true := by decide +kernel
private theorem piece2673_4_156 : part store 2673 4 156 156 = true := by decide +kernel
private theorem piece2673_4_312 : part store 2673 4 312 157 = true := by decide +kernel
private theorem piece2673_4_469 : part store 2673 4 469 156 = true := by decide +kernel
private theorem piece2673_4_625 : part store 2673 4 625 156 = true := by decide +kernel
private theorem piece2673_4_781 : rest store 2673 4 781 = true := by decide +kernel
private theorem piece2673_5_0 : part store 2673 5 0 156 = true := by decide +kernel
private theorem piece2673_5_156 : part store 2673 5 156 156 = true := by decide +kernel
private theorem piece2673_5_312 : part store 2673 5 312 157 = true := by decide +kernel
private theorem piece2673_5_469 : part store 2673 5 469 156 = true := by decide +kernel
private theorem piece2673_5_625 : part store 2673 5 625 156 = true := by decide +kernel
private theorem piece2673_5_781 : rest store 2673 5 781 = true := by decide +kernel
theorem part43 : portion store 2673 1 := (portion.one (i:=2673) (n:=6) (tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2673_0_0
(rest.prepend (a:=156) (n:=156) piece2673_0_156
(rest.prepend (a:=312) (n:=157) piece2673_0_312
(rest.prepend (a:=469) (n:=156) piece2673_0_469
(rest.prepend (a:=625) (n:=156) piece2673_0_625
piece2673_0_781))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2673_1_0
(rest.prepend (a:=156) (n:=156) piece2673_1_156
(rest.prepend (a:=312) (n:=157) piece2673_1_312
(rest.prepend (a:=469) (n:=156) piece2673_1_469
(rest.prepend (a:=625) (n:=156) piece2673_1_625
piece2673_1_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2673_2_0
(rest.prepend (a:=156) (n:=156) piece2673_2_156
(rest.prepend (a:=312) (n:=157) piece2673_2_312
(rest.prepend (a:=469) (n:=156) piece2673_2_469
(rest.prepend (a:=625) (n:=156) piece2673_2_625
piece2673_2_781))))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2673_3_0
(rest.prepend (a:=156) (n:=156) piece2673_3_156
(rest.prepend (a:=312) (n:=157) piece2673_3_312
(rest.prepend (a:=469) (n:=156) piece2673_3_469
(rest.prepend (a:=625) (n:=156) piece2673_3_625
piece2673_3_781))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2673_4_0
(rest.prepend (a:=156) (n:=156) piece2673_4_156
(rest.prepend (a:=312) (n:=157) piece2673_4_312
(rest.prepend (a:=469) (n:=156) piece2673_4_469
(rest.prepend (a:=625) (n:=156) piece2673_4_625
piece2673_4_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2673_5_0
(rest.prepend (a:=156) (n:=156) piece2673_5_156
(rest.prepend (a:=312) (n:=157) piece2673_5_312
(rest.prepend (a:=469) (n:=156) piece2673_5_469
(rest.prepend (a:=625) (n:=156) piece2673_5_625
piece2673_5_781))))))))) (by decide +kernel))
end SquareFreeLists.QueryBatch
