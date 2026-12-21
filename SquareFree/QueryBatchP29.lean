module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2638_0_0 : part store 2638 0 0 145 = true := by decide +kernel
private theorem piece2638_0_145 : part store 2638 0 145 145 = true := by decide +kernel
private theorem piece2638_0_290 : part store 2638 0 290 145 = true := by decide +kernel
private theorem piece2638_0_435 : part store 2638 0 435 145 = true := by decide +kernel
private theorem piece2638_0_580 : part store 2638 0 580 145 = true := by decide +kernel
private theorem piece2638_0_725 : part store 2638 0 725 145 = true := by decide +kernel
private theorem piece2638_0_870 : part store 2638 0 870 145 = true := by decide +kernel
private theorem piece2638_0_1015 : rest store 2638 0 1015 = true := by decide +kernel
private theorem piece2638_1_0 : part store 2638 1 0 145 = true := by decide +kernel
private theorem piece2638_1_145 : part store 2638 1 145 145 = true := by decide +kernel
private theorem piece2638_1_290 : part store 2638 1 290 145 = true := by decide +kernel
private theorem piece2638_1_435 : part store 2638 1 435 145 = true := by decide +kernel
private theorem piece2638_1_580 : part store 2638 1 580 145 = true := by decide +kernel
private theorem piece2638_1_725 : part store 2638 1 725 145 = true := by decide +kernel
private theorem piece2638_1_870 : part store 2638 1 870 145 = true := by decide +kernel
private theorem piece2638_1_1015 : rest store 2638 1 1015 = true := by decide +kernel
private theorem piece2638_2_0 : part store 2638 2 0 145 = true := by decide +kernel
private theorem piece2638_2_145 : part store 2638 2 145 145 = true := by decide +kernel
private theorem piece2638_2_290 : part store 2638 2 290 145 = true := by decide +kernel
private theorem piece2638_2_435 : part store 2638 2 435 145 = true := by decide +kernel
private theorem piece2638_2_580 : part store 2638 2 580 145 = true := by decide +kernel
private theorem piece2638_2_725 : part store 2638 2 725 145 = true := by decide +kernel
private theorem piece2638_2_870 : part store 2638 2 870 145 = true := by decide +kernel
private theorem piece2638_2_1015 : rest store 2638 2 1015 = true := by decide +kernel
private theorem piece2638_3_0 : part store 2638 3 0 145 = true := by decide +kernel
private theorem piece2638_3_145 : part store 2638 3 145 145 = true := by decide +kernel
private theorem piece2638_3_290 : part store 2638 3 290 145 = true := by decide +kernel
private theorem piece2638_3_435 : part store 2638 3 435 145 = true := by decide +kernel
private theorem piece2638_3_580 : part store 2638 3 580 145 = true := by decide +kernel
private theorem piece2638_3_725 : part store 2638 3 725 145 = true := by decide +kernel
private theorem piece2638_3_870 : part store 2638 3 870 145 = true := by decide +kernel
private theorem piece2638_3_1015 : rest store 2638 3 1015 = true := by decide +kernel
private theorem piece2638_4_0 : part store 2638 4 0 145 = true := by decide +kernel
private theorem piece2638_4_145 : part store 2638 4 145 145 = true := by decide +kernel
private theorem piece2638_4_290 : part store 2638 4 290 145 = true := by decide +kernel
private theorem piece2638_4_435 : part store 2638 4 435 145 = true := by decide +kernel
private theorem piece2638_4_580 : part store 2638 4 580 145 = true := by decide +kernel
private theorem piece2638_4_725 : part store 2638 4 725 145 = true := by decide +kernel
private theorem piece2638_4_870 : part store 2638 4 870 145 = true := by decide +kernel
private theorem piece2638_4_1015 : rest store 2638 4 1015 = true := by decide +kernel
private theorem piece2638_5_0 : part store 2638 5 0 145 = true := by decide +kernel
private theorem piece2638_5_145 : part store 2638 5 145 145 = true := by decide +kernel
private theorem piece2638_5_290 : part store 2638 5 290 145 = true := by decide +kernel
private theorem piece2638_5_435 : part store 2638 5 435 145 = true := by decide +kernel
private theorem piece2638_5_580 : part store 2638 5 580 145 = true := by decide +kernel
private theorem piece2638_5_725 : part store 2638 5 725 145 = true := by decide +kernel
private theorem piece2638_5_870 : part store 2638 5 870 145 = true := by decide +kernel
private theorem piece2638_5_1015 : rest store 2638 5 1015 = true := by decide +kernel
private theorem piece2638_6_0 : part store 2638 6 0 145 = true := by decide +kernel
private theorem piece2638_6_145 : part store 2638 6 145 145 = true := by decide +kernel
private theorem piece2638_6_290 : part store 2638 6 290 145 = true := by decide +kernel
private theorem piece2638_6_435 : part store 2638 6 435 145 = true := by decide +kernel
private theorem piece2638_6_580 : part store 2638 6 580 145 = true := by decide +kernel
private theorem piece2638_6_725 : part store 2638 6 725 145 = true := by decide +kernel
private theorem piece2638_6_870 : part store 2638 6 870 145 = true := by decide +kernel
private theorem piece2638_6_1015 : rest store 2638 6 1015 = true := by decide +kernel
private theorem piece2638_7_0 : part store 2638 7 0 145 = true := by decide +kernel
private theorem piece2638_7_145 : part store 2638 7 145 145 = true := by decide +kernel
private theorem piece2638_7_290 : part store 2638 7 290 145 = true := by decide +kernel
private theorem piece2638_7_435 : part store 2638 7 435 145 = true := by decide +kernel
private theorem piece2638_7_580 : part store 2638 7 580 145 = true := by decide +kernel
private theorem piece2638_7_725 : part store 2638 7 725 145 = true := by decide +kernel
private theorem piece2638_7_870 : part store 2638 7 870 145 = true := by decide +kernel
private theorem piece2638_7_1015 : rest store 2638 7 1015 = true := by decide +kernel
private theorem piece2638_8_0 : part store 2638 8 0 145 = true := by decide +kernel
private theorem piece2638_8_145 : part store 2638 8 145 145 = true := by decide +kernel
private theorem piece2638_8_290 : part store 2638 8 290 145 = true := by decide +kernel
private theorem piece2638_8_435 : part store 2638 8 435 145 = true := by decide +kernel
private theorem piece2638_8_580 : part store 2638 8 580 145 = true := by decide +kernel
private theorem piece2638_8_725 : part store 2638 8 725 145 = true := by decide +kernel
private theorem piece2638_8_870 : part store 2638 8 870 145 = true := by decide +kernel
private theorem piece2638_8_1015 : rest store 2638 8 1015 = true := by decide +kernel
private theorem piece2638_9_0 : part store 2638 9 0 145 = true := by decide +kernel
private theorem piece2638_9_145 : part store 2638 9 145 145 = true := by decide +kernel
private theorem piece2638_9_290 : part store 2638 9 290 145 = true := by decide +kernel
private theorem piece2638_9_435 : part store 2638 9 435 145 = true := by decide +kernel
private theorem piece2638_9_580 : part store 2638 9 580 145 = true := by decide +kernel
private theorem piece2638_9_725 : part store 2638 9 725 145 = true := by decide +kernel
private theorem piece2638_9_870 : part store 2638 9 870 145 = true := by decide +kernel
private theorem piece2638_9_1015 : rest store 2638 9 1015 = true := by decide +kernel
private theorem piece2638_10_0 : part store 2638 10 0 145 = true := by decide +kernel
private theorem piece2638_10_145 : part store 2638 10 145 145 = true := by decide +kernel
private theorem piece2638_10_290 : part store 2638 10 290 145 = true := by decide +kernel
private theorem piece2638_10_435 : part store 2638 10 435 145 = true := by decide +kernel
private theorem piece2638_10_580 : part store 2638 10 580 145 = true := by decide +kernel
private theorem piece2638_10_725 : part store 2638 10 725 145 = true := by decide +kernel
private theorem piece2638_10_870 : part store 2638 10 870 145 = true := by decide +kernel
private theorem piece2638_10_1015 : rest store 2638 10 1015 = true := by decide +kernel
private theorem piece2638_11_0 : part store 2638 11 0 145 = true := by decide +kernel
private theorem piece2638_11_145 : part store 2638 11 145 145 = true := by decide +kernel
private theorem piece2638_11_290 : part store 2638 11 290 145 = true := by decide +kernel
private theorem piece2638_11_435 : part store 2638 11 435 145 = true := by decide +kernel
private theorem piece2638_11_580 : part store 2638 11 580 145 = true := by decide +kernel
private theorem piece2638_11_725 : part store 2638 11 725 145 = true := by decide +kernel
private theorem piece2638_11_870 : part store 2638 11 870 145 = true := by decide +kernel
private theorem piece2638_11_1015 : rest store 2638 11 1015 = true := by decide +kernel
private theorem piece2638_12_0 : part store 2638 12 0 145 = true := by decide +kernel
private theorem piece2638_12_145 : part store 2638 12 145 145 = true := by decide +kernel
private theorem piece2638_12_290 : part store 2638 12 290 145 = true := by decide +kernel
private theorem piece2638_12_435 : part store 2638 12 435 145 = true := by decide +kernel
private theorem piece2638_12_580 : part store 2638 12 580 145 = true := by decide +kernel
private theorem piece2638_12_725 : part store 2638 12 725 145 = true := by decide +kernel
private theorem piece2638_12_870 : part store 2638 12 870 145 = true := by decide +kernel
private theorem piece2638_12_1015 : rest store 2638 12 1015 = true := by decide +kernel
theorem part29 : portion store 2638 1 := (portion.one (i:=2638) (n:=13) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2638_0_0
(rest.prepend (a:=145) (n:=145) piece2638_0_145
(rest.prepend (a:=290) (n:=145) piece2638_0_290
(rest.prepend (a:=435) (n:=145) piece2638_0_435
(rest.prepend (a:=580) (n:=145) piece2638_0_580
(rest.prepend (a:=725) (n:=145) piece2638_0_725
(rest.prepend (a:=870) (n:=145) piece2638_0_870
piece2638_0_1015))))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2638_1_0
(rest.prepend (a:=145) (n:=145) piece2638_1_145
(rest.prepend (a:=290) (n:=145) piece2638_1_290
(rest.prepend (a:=435) (n:=145) piece2638_1_435
(rest.prepend (a:=580) (n:=145) piece2638_1_580
(rest.prepend (a:=725) (n:=145) piece2638_1_725
(rest.prepend (a:=870) (n:=145) piece2638_1_870
piece2638_1_1015))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2638_2_0
(rest.prepend (a:=145) (n:=145) piece2638_2_145
(rest.prepend (a:=290) (n:=145) piece2638_2_290
(rest.prepend (a:=435) (n:=145) piece2638_2_435
(rest.prepend (a:=580) (n:=145) piece2638_2_580
(rest.prepend (a:=725) (n:=145) piece2638_2_725
(rest.prepend (a:=870) (n:=145) piece2638_2_870
piece2638_2_1015))))))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2638_3_0
(rest.prepend (a:=145) (n:=145) piece2638_3_145
(rest.prepend (a:=290) (n:=145) piece2638_3_290
(rest.prepend (a:=435) (n:=145) piece2638_3_435
(rest.prepend (a:=580) (n:=145) piece2638_3_580
(rest.prepend (a:=725) (n:=145) piece2638_3_725
(rest.prepend (a:=870) (n:=145) piece2638_3_870
piece2638_3_1015))))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2638_4_0
(rest.prepend (a:=145) (n:=145) piece2638_4_145
(rest.prepend (a:=290) (n:=145) piece2638_4_290
(rest.prepend (a:=435) (n:=145) piece2638_4_435
(rest.prepend (a:=580) (n:=145) piece2638_4_580
(rest.prepend (a:=725) (n:=145) piece2638_4_725
(rest.prepend (a:=870) (n:=145) piece2638_4_870
piece2638_4_1015))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2638_5_0
(rest.prepend (a:=145) (n:=145) piece2638_5_145
(rest.prepend (a:=290) (n:=145) piece2638_5_290
(rest.prepend (a:=435) (n:=145) piece2638_5_435
(rest.prepend (a:=580) (n:=145) piece2638_5_580
(rest.prepend (a:=725) (n:=145) piece2638_5_725
(rest.prepend (a:=870) (n:=145) piece2638_5_870
piece2638_5_1015)))))))))))
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2638_6_0
(rest.prepend (a:=145) (n:=145) piece2638_6_145
(rest.prepend (a:=290) (n:=145) piece2638_6_290
(rest.prepend (a:=435) (n:=145) piece2638_6_435
(rest.prepend (a:=580) (n:=145) piece2638_6_580
(rest.prepend (a:=725) (n:=145) piece2638_6_725
(rest.prepend (a:=870) (n:=145) piece2638_6_870
piece2638_6_1015))))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2638_7_0
(rest.prepend (a:=145) (n:=145) piece2638_7_145
(rest.prepend (a:=290) (n:=145) piece2638_7_290
(rest.prepend (a:=435) (n:=145) piece2638_7_435
(rest.prepend (a:=580) (n:=145) piece2638_7_580
(rest.prepend (a:=725) (n:=145) piece2638_7_725
(rest.prepend (a:=870) (n:=145) piece2638_7_870
piece2638_7_1015))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2638_8_0
(rest.prepend (a:=145) (n:=145) piece2638_8_145
(rest.prepend (a:=290) (n:=145) piece2638_8_290
(rest.prepend (a:=435) (n:=145) piece2638_8_435
(rest.prepend (a:=580) (n:=145) piece2638_8_580
(rest.prepend (a:=725) (n:=145) piece2638_8_725
(rest.prepend (a:=870) (n:=145) piece2638_8_870
piece2638_8_1015))))))))))
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2638_9_0
(rest.prepend (a:=145) (n:=145) piece2638_9_145
(rest.prepend (a:=290) (n:=145) piece2638_9_290
(rest.prepend (a:=435) (n:=145) piece2638_9_435
(rest.prepend (a:=580) (n:=145) piece2638_9_580
(rest.prepend (a:=725) (n:=145) piece2638_9_725
(rest.prepend (a:=870) (n:=145) piece2638_9_870
piece2638_9_1015))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2638_10_0
(rest.prepend (a:=145) (n:=145) piece2638_10_145
(rest.prepend (a:=290) (n:=145) piece2638_10_290
(rest.prepend (a:=435) (n:=145) piece2638_10_435
(rest.prepend (a:=580) (n:=145) piece2638_10_580
(rest.prepend (a:=725) (n:=145) piece2638_10_725
(rest.prepend (a:=870) (n:=145) piece2638_10_870
piece2638_10_1015)))))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2638_11_0
(rest.prepend (a:=145) (n:=145) piece2638_11_145
(rest.prepend (a:=290) (n:=145) piece2638_11_290
(rest.prepend (a:=435) (n:=145) piece2638_11_435
(rest.prepend (a:=580) (n:=145) piece2638_11_580
(rest.prepend (a:=725) (n:=145) piece2638_11_725
(rest.prepend (a:=870) (n:=145) piece2638_11_870
piece2638_11_1015))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2638_12_0
(rest.prepend (a:=145) (n:=145) piece2638_12_145
(rest.prepend (a:=290) (n:=145) piece2638_12_290
(rest.prepend (a:=435) (n:=145) piece2638_12_435
(rest.prepend (a:=580) (n:=145) piece2638_12_580
(rest.prepend (a:=725) (n:=145) piece2638_12_725
(rest.prepend (a:=870) (n:=145) piece2638_12_870
piece2638_12_1015)))))))))))) (by decide +kernel))
end SquareFreeLists.QueryBatch
