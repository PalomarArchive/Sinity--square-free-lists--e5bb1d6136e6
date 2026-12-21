module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2663_0_0 : part store 2663 0 0 145 = true := by decide +kernel
private theorem piece2663_0_145 : part store 2663 0 145 145 = true := by decide +kernel
private theorem piece2663_0_290 : part store 2663 0 290 145 = true := by decide +kernel
private theorem piece2663_0_435 : part store 2663 0 435 145 = true := by decide +kernel
private theorem piece2663_0_580 : part store 2663 0 580 145 = true := by decide +kernel
private theorem piece2663_0_725 : part store 2663 0 725 145 = true := by decide +kernel
private theorem piece2663_0_870 : part store 2663 0 870 145 = true := by decide +kernel
private theorem piece2663_0_1015 : rest store 2663 0 1015 = true := by decide +kernel
private theorem piece2663_1_0 : part store 2663 1 0 145 = true := by decide +kernel
private theorem piece2663_1_145 : part store 2663 1 145 145 = true := by decide +kernel
private theorem piece2663_1_290 : part store 2663 1 290 145 = true := by decide +kernel
private theorem piece2663_1_435 : part store 2663 1 435 145 = true := by decide +kernel
private theorem piece2663_1_580 : part store 2663 1 580 145 = true := by decide +kernel
private theorem piece2663_1_725 : part store 2663 1 725 145 = true := by decide +kernel
private theorem piece2663_1_870 : part store 2663 1 870 145 = true := by decide +kernel
private theorem piece2663_1_1015 : rest store 2663 1 1015 = true := by decide +kernel
private theorem piece2663_2_0 : part store 2663 2 0 145 = true := by decide +kernel
private theorem piece2663_2_145 : part store 2663 2 145 145 = true := by decide +kernel
private theorem piece2663_2_290 : part store 2663 2 290 145 = true := by decide +kernel
private theorem piece2663_2_435 : part store 2663 2 435 145 = true := by decide +kernel
private theorem piece2663_2_580 : part store 2663 2 580 145 = true := by decide +kernel
private theorem piece2663_2_725 : part store 2663 2 725 145 = true := by decide +kernel
private theorem piece2663_2_870 : part store 2663 2 870 145 = true := by decide +kernel
private theorem piece2663_2_1015 : rest store 2663 2 1015 = true := by decide +kernel
private theorem piece2663_3_0 : part store 2663 3 0 145 = true := by decide +kernel
private theorem piece2663_3_145 : part store 2663 3 145 145 = true := by decide +kernel
private theorem piece2663_3_290 : part store 2663 3 290 145 = true := by decide +kernel
private theorem piece2663_3_435 : part store 2663 3 435 145 = true := by decide +kernel
private theorem piece2663_3_580 : part store 2663 3 580 145 = true := by decide +kernel
private theorem piece2663_3_725 : part store 2663 3 725 145 = true := by decide +kernel
private theorem piece2663_3_870 : part store 2663 3 870 145 = true := by decide +kernel
private theorem piece2663_3_1015 : rest store 2663 3 1015 = true := by decide +kernel
private theorem piece2663_4_0 : part store 2663 4 0 145 = true := by decide +kernel
private theorem piece2663_4_145 : part store 2663 4 145 145 = true := by decide +kernel
private theorem piece2663_4_290 : part store 2663 4 290 145 = true := by decide +kernel
private theorem piece2663_4_435 : part store 2663 4 435 145 = true := by decide +kernel
private theorem piece2663_4_580 : part store 2663 4 580 145 = true := by decide +kernel
private theorem piece2663_4_725 : part store 2663 4 725 145 = true := by decide +kernel
private theorem piece2663_4_870 : part store 2663 4 870 145 = true := by decide +kernel
private theorem piece2663_4_1015 : rest store 2663 4 1015 = true := by decide +kernel
private theorem piece2663_5_0 : part store 2663 5 0 145 = true := by decide +kernel
private theorem piece2663_5_145 : part store 2663 5 145 145 = true := by decide +kernel
private theorem piece2663_5_290 : part store 2663 5 290 145 = true := by decide +kernel
private theorem piece2663_5_435 : part store 2663 5 435 145 = true := by decide +kernel
private theorem piece2663_5_580 : part store 2663 5 580 145 = true := by decide +kernel
private theorem piece2663_5_725 : part store 2663 5 725 145 = true := by decide +kernel
private theorem piece2663_5_870 : part store 2663 5 870 145 = true := by decide +kernel
private theorem piece2663_5_1015 : rest store 2663 5 1015 = true := by decide +kernel
theorem part37 : portion store 2663 1 := (portion.one (i:=2663) (n:=6) (tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2663_0_0
(rest.prepend (a:=145) (n:=145) piece2663_0_145
(rest.prepend (a:=290) (n:=145) piece2663_0_290
(rest.prepend (a:=435) (n:=145) piece2663_0_435
(rest.prepend (a:=580) (n:=145) piece2663_0_580
(rest.prepend (a:=725) (n:=145) piece2663_0_725
(rest.prepend (a:=870) (n:=145) piece2663_0_870
piece2663_0_1015))))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2663_1_0
(rest.prepend (a:=145) (n:=145) piece2663_1_145
(rest.prepend (a:=290) (n:=145) piece2663_1_290
(rest.prepend (a:=435) (n:=145) piece2663_1_435
(rest.prepend (a:=580) (n:=145) piece2663_1_580
(rest.prepend (a:=725) (n:=145) piece2663_1_725
(rest.prepend (a:=870) (n:=145) piece2663_1_870
piece2663_1_1015))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2663_2_0
(rest.prepend (a:=145) (n:=145) piece2663_2_145
(rest.prepend (a:=290) (n:=145) piece2663_2_290
(rest.prepend (a:=435) (n:=145) piece2663_2_435
(rest.prepend (a:=580) (n:=145) piece2663_2_580
(rest.prepend (a:=725) (n:=145) piece2663_2_725
(rest.prepend (a:=870) (n:=145) piece2663_2_870
piece2663_2_1015))))))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2663_3_0
(rest.prepend (a:=145) (n:=145) piece2663_3_145
(rest.prepend (a:=290) (n:=145) piece2663_3_290
(rest.prepend (a:=435) (n:=145) piece2663_3_435
(rest.prepend (a:=580) (n:=145) piece2663_3_580
(rest.prepend (a:=725) (n:=145) piece2663_3_725
(rest.prepend (a:=870) (n:=145) piece2663_3_870
piece2663_3_1015))))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2663_4_0
(rest.prepend (a:=145) (n:=145) piece2663_4_145
(rest.prepend (a:=290) (n:=145) piece2663_4_290
(rest.prepend (a:=435) (n:=145) piece2663_4_435
(rest.prepend (a:=580) (n:=145) piece2663_4_580
(rest.prepend (a:=725) (n:=145) piece2663_4_725
(rest.prepend (a:=870) (n:=145) piece2663_4_870
piece2663_4_1015))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2663_5_0
(rest.prepend (a:=145) (n:=145) piece2663_5_145
(rest.prepend (a:=290) (n:=145) piece2663_5_290
(rest.prepend (a:=435) (n:=145) piece2663_5_435
(rest.prepend (a:=580) (n:=145) piece2663_5_580
(rest.prepend (a:=725) (n:=145) piece2663_5_725
(rest.prepend (a:=870) (n:=145) piece2663_5_870
piece2663_5_1015))))))))))) (by decide +kernel))
end SquareFreeLists.QueryBatch
