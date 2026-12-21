module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2939_0_0 : part store 2939 0 0 156 = true := by decide +kernel
private theorem piece2939_0_156 : part store 2939 0 156 156 = true := by decide +kernel
private theorem piece2939_0_312 : part store 2939 0 312 156 = true := by decide +kernel
private theorem piece2939_0_468 : part store 2939 0 468 156 = true := by decide +kernel
private theorem piece2939_0_624 : part store 2939 0 624 156 = true := by decide +kernel
private theorem piece2939_0_780 : rest store 2939 0 780 = true := by decide +kernel
private theorem piece2939_1_0 : part store 2939 1 0 156 = true := by decide +kernel
private theorem piece2939_1_156 : part store 2939 1 156 156 = true := by decide +kernel
private theorem piece2939_1_312 : part store 2939 1 312 156 = true := by decide +kernel
private theorem piece2939_1_468 : part store 2939 1 468 156 = true := by decide +kernel
private theorem piece2939_1_624 : part store 2939 1 624 156 = true := by decide +kernel
private theorem piece2939_1_780 : rest store 2939 1 780 = true := by decide +kernel
private theorem piece2939_2_0 : part store 2939 2 0 156 = true := by decide +kernel
private theorem piece2939_2_156 : part store 2939 2 156 156 = true := by decide +kernel
private theorem piece2939_2_312 : part store 2939 2 312 156 = true := by decide +kernel
private theorem piece2939_2_468 : part store 2939 2 468 156 = true := by decide +kernel
private theorem piece2939_2_624 : part store 2939 2 624 156 = true := by decide +kernel
private theorem piece2939_2_780 : rest store 2939 2 780 = true := by decide +kernel
private theorem frame2939 : portion store 2939 1 := (portion.one (i:=2939) (n:=3) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2939_0_0
(rest.prepend (a:=156) (n:=156) piece2939_0_156
(rest.prepend (a:=312) (n:=156) piece2939_0_312
(rest.prepend (a:=468) (n:=156) piece2939_0_468
(rest.prepend (a:=624) (n:=156) piece2939_0_624
piece2939_0_780))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2939_1_0
(rest.prepend (a:=156) (n:=156) piece2939_1_156
(rest.prepend (a:=312) (n:=156) piece2939_1_312
(rest.prepend (a:=468) (n:=156) piece2939_1_468
(rest.prepend (a:=624) (n:=156) piece2939_1_624
piece2939_1_780))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2939_2_0
(rest.prepend (a:=156) (n:=156) piece2939_2_156
(rest.prepend (a:=312) (n:=156) piece2939_2_312
(rest.prepend (a:=468) (n:=156) piece2939_2_468
(rest.prepend (a:=624) (n:=156) piece2939_2_624
piece2939_2_780)))))))) (by decide +kernel))
private theorem piece2940_0_0 : part store 2940 0 0 156 = true := by decide +kernel
private theorem piece2940_0_156 : part store 2940 0 156 156 = true := by decide +kernel
private theorem piece2940_0_312 : part store 2940 0 312 156 = true := by decide +kernel
private theorem piece2940_0_468 : part store 2940 0 468 156 = true := by decide +kernel
private theorem piece2940_0_624 : part store 2940 0 624 156 = true := by decide +kernel
private theorem piece2940_0_780 : rest store 2940 0 780 = true := by decide +kernel
private theorem piece2940_1_0 : part store 2940 1 0 156 = true := by decide +kernel
private theorem piece2940_1_156 : part store 2940 1 156 156 = true := by decide +kernel
private theorem piece2940_1_312 : part store 2940 1 312 156 = true := by decide +kernel
private theorem piece2940_1_468 : part store 2940 1 468 156 = true := by decide +kernel
private theorem piece2940_1_624 : part store 2940 1 624 156 = true := by decide +kernel
private theorem piece2940_1_780 : rest store 2940 1 780 = true := by decide +kernel
private theorem frame2940 : portion store 2940 1 := (portion.one (i:=2940) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2940_0_0
(rest.prepend (a:=156) (n:=156) piece2940_0_156
(rest.prepend (a:=312) (n:=156) piece2940_0_312
(rest.prepend (a:=468) (n:=156) piece2940_0_468
(rest.prepend (a:=624) (n:=156) piece2940_0_624
piece2940_0_780))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2940_1_0
(rest.prepend (a:=156) (n:=156) piece2940_1_156
(rest.prepend (a:=312) (n:=156) piece2940_1_312
(rest.prepend (a:=468) (n:=156) piece2940_1_468
(rest.prepend (a:=624) (n:=156) piece2940_1_624
piece2940_1_780))))))) (by decide +kernel))
private theorem piece2941_0_0 : part store 2941 0 0 156 = true := by decide +kernel
private theorem piece2941_0_156 : part store 2941 0 156 156 = true := by decide +kernel
private theorem piece2941_0_312 : part store 2941 0 312 156 = true := by decide +kernel
private theorem piece2941_0_468 : part store 2941 0 468 156 = true := by decide +kernel
private theorem piece2941_0_624 : part store 2941 0 624 156 = true := by decide +kernel
private theorem piece2941_0_780 : rest store 2941 0 780 = true := by decide +kernel
private theorem piece2941_1_0 : part store 2941 1 0 156 = true := by decide +kernel
private theorem piece2941_1_156 : part store 2941 1 156 156 = true := by decide +kernel
private theorem piece2941_1_312 : part store 2941 1 312 156 = true := by decide +kernel
private theorem piece2941_1_468 : part store 2941 1 468 156 = true := by decide +kernel
private theorem piece2941_1_624 : part store 2941 1 624 156 = true := by decide +kernel
private theorem piece2941_1_780 : rest store 2941 1 780 = true := by decide +kernel
private theorem frame2941 : portion store 2941 1 := (portion.one (i:=2941) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2941_0_0
(rest.prepend (a:=156) (n:=156) piece2941_0_156
(rest.prepend (a:=312) (n:=156) piece2941_0_312
(rest.prepend (a:=468) (n:=156) piece2941_0_468
(rest.prepend (a:=624) (n:=156) piece2941_0_624
piece2941_0_780))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2941_1_0
(rest.prepend (a:=156) (n:=156) piece2941_1_156
(rest.prepend (a:=312) (n:=156) piece2941_1_312
(rest.prepend (a:=468) (n:=156) piece2941_1_468
(rest.prepend (a:=624) (n:=156) piece2941_1_624
piece2941_1_780))))))) (by decide +kernel))
private theorem piece2942_0_0 : part store 2942 0 0 156 = true := by decide +kernel
private theorem piece2942_0_156 : part store 2942 0 156 156 = true := by decide +kernel
private theorem piece2942_0_312 : part store 2942 0 312 156 = true := by decide +kernel
private theorem piece2942_0_468 : part store 2942 0 468 156 = true := by decide +kernel
private theorem piece2942_0_624 : part store 2942 0 624 156 = true := by decide +kernel
private theorem piece2942_0_780 : rest store 2942 0 780 = true := by decide +kernel
private theorem piece2942_1_0 : part store 2942 1 0 156 = true := by decide +kernel
private theorem piece2942_1_156 : part store 2942 1 156 156 = true := by decide +kernel
private theorem piece2942_1_312 : part store 2942 1 312 156 = true := by decide +kernel
private theorem piece2942_1_468 : part store 2942 1 468 156 = true := by decide +kernel
private theorem piece2942_1_624 : part store 2942 1 624 156 = true := by decide +kernel
private theorem piece2942_1_780 : rest store 2942 1 780 = true := by decide +kernel
private theorem frame2942 : portion store 2942 1 := (portion.one (i:=2942) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2942_0_0
(rest.prepend (a:=156) (n:=156) piece2942_0_156
(rest.prepend (a:=312) (n:=156) piece2942_0_312
(rest.prepend (a:=468) (n:=156) piece2942_0_468
(rest.prepend (a:=624) (n:=156) piece2942_0_624
piece2942_0_780))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2942_1_0
(rest.prepend (a:=156) (n:=156) piece2942_1_156
(rest.prepend (a:=312) (n:=156) piece2942_1_312
(rest.prepend (a:=468) (n:=156) piece2942_1_468
(rest.prepend (a:=624) (n:=156) piece2942_1_624
piece2942_1_780))))))) (by decide +kernel))
theorem part53 : portion store 2939 4 := (portion.join
(portion.join
frame2939
frame2940)
(portion.join
frame2941
frame2942))
end SquareFreeLists.QueryBatch
