module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2934_0_0 : part store 2934 0 0 145 = true := by decide +kernel
private theorem piece2934_0_145 : part store 2934 0 145 145 = true := by decide +kernel
private theorem piece2934_0_290 : part store 2934 0 290 145 = true := by decide +kernel
private theorem piece2934_0_435 : part store 2934 0 435 145 = true := by decide +kernel
private theorem piece2934_0_580 : part store 2934 0 580 145 = true := by decide +kernel
private theorem piece2934_0_725 : part store 2934 0 725 145 = true := by decide +kernel
private theorem piece2934_0_870 : part store 2934 0 870 145 = true := by decide +kernel
private theorem piece2934_0_1015 : rest store 2934 0 1015 = true := by decide +kernel
private theorem piece2934_1_0 : part store 2934 1 0 145 = true := by decide +kernel
private theorem piece2934_1_145 : part store 2934 1 145 145 = true := by decide +kernel
private theorem piece2934_1_290 : part store 2934 1 290 145 = true := by decide +kernel
private theorem piece2934_1_435 : part store 2934 1 435 145 = true := by decide +kernel
private theorem piece2934_1_580 : part store 2934 1 580 145 = true := by decide +kernel
private theorem piece2934_1_725 : part store 2934 1 725 145 = true := by decide +kernel
private theorem piece2934_1_870 : part store 2934 1 870 145 = true := by decide +kernel
private theorem piece2934_1_1015 : rest store 2934 1 1015 = true := by decide +kernel
private theorem piece2934_2_0 : part store 2934 2 0 145 = true := by decide +kernel
private theorem piece2934_2_145 : part store 2934 2 145 145 = true := by decide +kernel
private theorem piece2934_2_290 : part store 2934 2 290 145 = true := by decide +kernel
private theorem piece2934_2_435 : part store 2934 2 435 145 = true := by decide +kernel
private theorem piece2934_2_580 : part store 2934 2 580 145 = true := by decide +kernel
private theorem piece2934_2_725 : part store 2934 2 725 145 = true := by decide +kernel
private theorem piece2934_2_870 : part store 2934 2 870 145 = true := by decide +kernel
private theorem piece2934_2_1015 : rest store 2934 2 1015 = true := by decide +kernel
private theorem frame2934 : portion store 2934 1 := (portion.one (i:=2934) (n:=3) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2934_0_0
(rest.prepend (a:=145) (n:=145) piece2934_0_145
(rest.prepend (a:=290) (n:=145) piece2934_0_290
(rest.prepend (a:=435) (n:=145) piece2934_0_435
(rest.prepend (a:=580) (n:=145) piece2934_0_580
(rest.prepend (a:=725) (n:=145) piece2934_0_725
(rest.prepend (a:=870) (n:=145) piece2934_0_870
piece2934_0_1015))))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2934_1_0
(rest.prepend (a:=145) (n:=145) piece2934_1_145
(rest.prepend (a:=290) (n:=145) piece2934_1_290
(rest.prepend (a:=435) (n:=145) piece2934_1_435
(rest.prepend (a:=580) (n:=145) piece2934_1_580
(rest.prepend (a:=725) (n:=145) piece2934_1_725
(rest.prepend (a:=870) (n:=145) piece2934_1_870
piece2934_1_1015))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2934_2_0
(rest.prepend (a:=145) (n:=145) piece2934_2_145
(rest.prepend (a:=290) (n:=145) piece2934_2_290
(rest.prepend (a:=435) (n:=145) piece2934_2_435
(rest.prepend (a:=580) (n:=145) piece2934_2_580
(rest.prepend (a:=725) (n:=145) piece2934_2_725
(rest.prepend (a:=870) (n:=145) piece2934_2_870
piece2934_2_1015)))))))))) (by decide +kernel))
private theorem piece2935_0_0 : part store 2935 0 0 156 = true := by decide +kernel
private theorem piece2935_0_156 : part store 2935 0 156 156 = true := by decide +kernel
private theorem piece2935_0_312 : part store 2935 0 312 156 = true := by decide +kernel
private theorem piece2935_0_468 : part store 2935 0 468 156 = true := by decide +kernel
private theorem piece2935_0_624 : part store 2935 0 624 156 = true := by decide +kernel
private theorem piece2935_0_780 : rest store 2935 0 780 = true := by decide +kernel
private theorem piece2935_1_0 : part store 2935 1 0 156 = true := by decide +kernel
private theorem piece2935_1_156 : part store 2935 1 156 156 = true := by decide +kernel
private theorem piece2935_1_312 : part store 2935 1 312 156 = true := by decide +kernel
private theorem piece2935_1_468 : part store 2935 1 468 156 = true := by decide +kernel
private theorem piece2935_1_624 : part store 2935 1 624 156 = true := by decide +kernel
private theorem piece2935_1_780 : rest store 2935 1 780 = true := by decide +kernel
private theorem piece2935_2_0 : part store 2935 2 0 156 = true := by decide +kernel
private theorem piece2935_2_156 : part store 2935 2 156 156 = true := by decide +kernel
private theorem piece2935_2_312 : part store 2935 2 312 156 = true := by decide +kernel
private theorem piece2935_2_468 : part store 2935 2 468 156 = true := by decide +kernel
private theorem piece2935_2_624 : part store 2935 2 624 156 = true := by decide +kernel
private theorem piece2935_2_780 : rest store 2935 2 780 = true := by decide +kernel
private theorem frame2935 : portion store 2935 1 := (portion.one (i:=2935) (n:=3) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2935_0_0
(rest.prepend (a:=156) (n:=156) piece2935_0_156
(rest.prepend (a:=312) (n:=156) piece2935_0_312
(rest.prepend (a:=468) (n:=156) piece2935_0_468
(rest.prepend (a:=624) (n:=156) piece2935_0_624
piece2935_0_780))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2935_1_0
(rest.prepend (a:=156) (n:=156) piece2935_1_156
(rest.prepend (a:=312) (n:=156) piece2935_1_312
(rest.prepend (a:=468) (n:=156) piece2935_1_468
(rest.prepend (a:=624) (n:=156) piece2935_1_624
piece2935_1_780))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2935_2_0
(rest.prepend (a:=156) (n:=156) piece2935_2_156
(rest.prepend (a:=312) (n:=156) piece2935_2_312
(rest.prepend (a:=468) (n:=156) piece2935_2_468
(rest.prepend (a:=624) (n:=156) piece2935_2_624
piece2935_2_780)))))))) (by decide +kernel))
private theorem piece2936_0_0 : rest store 2936 0 0 = true := by decide +kernel
private theorem piece2936_1_0 : rest store 2936 1 0 = true := by decide +kernel
private theorem piece2936_2_0 : rest store 2936 2 0 = true := by decide +kernel
private theorem piece2936_3_0 : rest store 2936 3 0 = true := by decide +kernel
private theorem frame2936 : portion store 2936 1 := (portion.one (i:=2936) (n:=4) (tailChecks.join
(tailChecks.join
(tailChecks.one piece2936_0_0)
(tailChecks.one piece2936_1_0))
(tailChecks.join
(tailChecks.one piece2936_2_0)
(tailChecks.one piece2936_3_0))) (by decide +kernel))
private theorem piece2937_0_0 : rest store 2937 0 0 = true := by decide +kernel
private theorem piece2937_1_0 : rest store 2937 1 0 = true := by decide +kernel
private theorem piece2937_2_0 : rest store 2937 2 0 = true := by decide +kernel
private theorem frame2937 : portion store 2937 1 := (portion.one (i:=2937) (n:=3) (tailChecks.join
(tailChecks.one piece2937_0_0)
(tailChecks.join
(tailChecks.one piece2937_1_0)
(tailChecks.one piece2937_2_0))) (by decide +kernel))
private theorem piece2938_0_0 : rest store 2938 0 0 = true := by decide +kernel
private theorem piece2938_1_0 : rest store 2938 1 0 = true := by decide +kernel
private theorem piece2938_2_0 : rest store 2938 2 0 = true := by decide +kernel
private theorem piece2938_3_0 : rest store 2938 3 0 = true := by decide +kernel
private theorem piece2938_4_0 : rest store 2938 4 0 = true := by decide +kernel
private theorem piece2938_5_0 : rest store 2938 5 0 = true := by decide +kernel
private theorem piece2938_6_0 : rest store 2938 6 0 = true := by decide +kernel
private theorem piece2938_7_0 : rest store 2938 7 0 = true := by decide +kernel
private theorem piece2938_8_0 : rest store 2938 8 0 = true := by decide +kernel
private theorem piece2938_9_0 : rest store 2938 9 0 = true := by decide +kernel
private theorem piece2938_10_0 : rest store 2938 10 0 = true := by decide +kernel
private theorem piece2938_11_0 : rest store 2938 11 0 = true := by decide +kernel
private theorem piece2938_12_0 : rest store 2938 12 0 = true := by decide +kernel
private theorem frame2938 : portion store 2938 1 := (portion.one (i:=2938) (n:=13) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece2938_0_0)
(tailChecks.join
(tailChecks.one piece2938_1_0)
(tailChecks.one piece2938_2_0)))
(tailChecks.join
(tailChecks.one piece2938_3_0)
(tailChecks.join
(tailChecks.one piece2938_4_0)
(tailChecks.one piece2938_5_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece2938_6_0)
(tailChecks.join
(tailChecks.one piece2938_7_0)
(tailChecks.one piece2938_8_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece2938_9_0)
(tailChecks.one piece2938_10_0))
(tailChecks.join
(tailChecks.one piece2938_11_0)
(tailChecks.one piece2938_12_0))))) (by decide +kernel))
theorem part52 : portion store 2934 5 := (portion.join
(portion.join
frame2934
frame2935)
(portion.join
frame2936
(portion.join
frame2937
frame2938)))
end SquareFreeLists.QueryBatch
