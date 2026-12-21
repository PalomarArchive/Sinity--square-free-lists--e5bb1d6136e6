module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2647_0_0 : part store 2647 0 0 145 = true := by decide +kernel
private theorem piece2647_0_145 : part store 2647 0 145 145 = true := by decide +kernel
private theorem piece2647_0_290 : part store 2647 0 290 145 = true := by decide +kernel
private theorem piece2647_0_435 : part store 2647 0 435 145 = true := by decide +kernel
private theorem piece2647_0_580 : part store 2647 0 580 145 = true := by decide +kernel
private theorem piece2647_0_725 : part store 2647 0 725 145 = true := by decide +kernel
private theorem piece2647_0_870 : part store 2647 0 870 145 = true := by decide +kernel
private theorem piece2647_0_1015 : rest store 2647 0 1015 = true := by decide +kernel
private theorem piece2647_1_0 : part store 2647 1 0 145 = true := by decide +kernel
private theorem piece2647_1_145 : part store 2647 1 145 145 = true := by decide +kernel
private theorem piece2647_1_290 : part store 2647 1 290 145 = true := by decide +kernel
private theorem piece2647_1_435 : part store 2647 1 435 145 = true := by decide +kernel
private theorem piece2647_1_580 : part store 2647 1 580 145 = true := by decide +kernel
private theorem piece2647_1_725 : part store 2647 1 725 145 = true := by decide +kernel
private theorem piece2647_1_870 : part store 2647 1 870 145 = true := by decide +kernel
private theorem piece2647_1_1015 : rest store 2647 1 1015 = true := by decide +kernel
private theorem piece2647_2_0 : part store 2647 2 0 145 = true := by decide +kernel
private theorem piece2647_2_145 : part store 2647 2 145 145 = true := by decide +kernel
private theorem piece2647_2_290 : part store 2647 2 290 145 = true := by decide +kernel
private theorem piece2647_2_435 : part store 2647 2 435 145 = true := by decide +kernel
private theorem piece2647_2_580 : part store 2647 2 580 145 = true := by decide +kernel
private theorem piece2647_2_725 : part store 2647 2 725 145 = true := by decide +kernel
private theorem piece2647_2_870 : part store 2647 2 870 145 = true := by decide +kernel
private theorem piece2647_2_1015 : rest store 2647 2 1015 = true := by decide +kernel
private theorem piece2647_3_0 : part store 2647 3 0 145 = true := by decide +kernel
private theorem piece2647_3_145 : part store 2647 3 145 145 = true := by decide +kernel
private theorem piece2647_3_290 : part store 2647 3 290 145 = true := by decide +kernel
private theorem piece2647_3_435 : part store 2647 3 435 145 = true := by decide +kernel
private theorem piece2647_3_580 : part store 2647 3 580 145 = true := by decide +kernel
private theorem piece2647_3_725 : part store 2647 3 725 145 = true := by decide +kernel
private theorem piece2647_3_870 : part store 2647 3 870 145 = true := by decide +kernel
private theorem piece2647_3_1015 : rest store 2647 3 1015 = true := by decide +kernel
private theorem piece2647_4_0 : part store 2647 4 0 145 = true := by decide +kernel
private theorem piece2647_4_145 : part store 2647 4 145 145 = true := by decide +kernel
private theorem piece2647_4_290 : part store 2647 4 290 145 = true := by decide +kernel
private theorem piece2647_4_435 : part store 2647 4 435 145 = true := by decide +kernel
private theorem piece2647_4_580 : part store 2647 4 580 145 = true := by decide +kernel
private theorem piece2647_4_725 : part store 2647 4 725 145 = true := by decide +kernel
private theorem piece2647_4_870 : part store 2647 4 870 145 = true := by decide +kernel
private theorem piece2647_4_1015 : rest store 2647 4 1015 = true := by decide +kernel
private theorem piece2647_5_0 : part store 2647 5 0 145 = true := by decide +kernel
private theorem piece2647_5_145 : part store 2647 5 145 145 = true := by decide +kernel
private theorem piece2647_5_290 : part store 2647 5 290 145 = true := by decide +kernel
private theorem piece2647_5_435 : part store 2647 5 435 145 = true := by decide +kernel
private theorem piece2647_5_580 : part store 2647 5 580 145 = true := by decide +kernel
private theorem piece2647_5_725 : part store 2647 5 725 145 = true := by decide +kernel
private theorem piece2647_5_870 : part store 2647 5 870 145 = true := by decide +kernel
private theorem piece2647_5_1015 : rest store 2647 5 1015 = true := by decide +kernel
theorem part33 : portion store 2647 1 := (portion.one (i:=2647) (n:=6) (tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2647_0_0
(rest.prepend (a:=145) (n:=145) piece2647_0_145
(rest.prepend (a:=290) (n:=145) piece2647_0_290
(rest.prepend (a:=435) (n:=145) piece2647_0_435
(rest.prepend (a:=580) (n:=145) piece2647_0_580
(rest.prepend (a:=725) (n:=145) piece2647_0_725
(rest.prepend (a:=870) (n:=145) piece2647_0_870
piece2647_0_1015))))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2647_1_0
(rest.prepend (a:=145) (n:=145) piece2647_1_145
(rest.prepend (a:=290) (n:=145) piece2647_1_290
(rest.prepend (a:=435) (n:=145) piece2647_1_435
(rest.prepend (a:=580) (n:=145) piece2647_1_580
(rest.prepend (a:=725) (n:=145) piece2647_1_725
(rest.prepend (a:=870) (n:=145) piece2647_1_870
piece2647_1_1015))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2647_2_0
(rest.prepend (a:=145) (n:=145) piece2647_2_145
(rest.prepend (a:=290) (n:=145) piece2647_2_290
(rest.prepend (a:=435) (n:=145) piece2647_2_435
(rest.prepend (a:=580) (n:=145) piece2647_2_580
(rest.prepend (a:=725) (n:=145) piece2647_2_725
(rest.prepend (a:=870) (n:=145) piece2647_2_870
piece2647_2_1015))))))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2647_3_0
(rest.prepend (a:=145) (n:=145) piece2647_3_145
(rest.prepend (a:=290) (n:=145) piece2647_3_290
(rest.prepend (a:=435) (n:=145) piece2647_3_435
(rest.prepend (a:=580) (n:=145) piece2647_3_580
(rest.prepend (a:=725) (n:=145) piece2647_3_725
(rest.prepend (a:=870) (n:=145) piece2647_3_870
piece2647_3_1015))))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2647_4_0
(rest.prepend (a:=145) (n:=145) piece2647_4_145
(rest.prepend (a:=290) (n:=145) piece2647_4_290
(rest.prepend (a:=435) (n:=145) piece2647_4_435
(rest.prepend (a:=580) (n:=145) piece2647_4_580
(rest.prepend (a:=725) (n:=145) piece2647_4_725
(rest.prepend (a:=870) (n:=145) piece2647_4_870
piece2647_4_1015))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2647_5_0
(rest.prepend (a:=145) (n:=145) piece2647_5_145
(rest.prepend (a:=290) (n:=145) piece2647_5_290
(rest.prepend (a:=435) (n:=145) piece2647_5_435
(rest.prepend (a:=580) (n:=145) piece2647_5_580
(rest.prepend (a:=725) (n:=145) piece2647_5_725
(rest.prepend (a:=870) (n:=145) piece2647_5_870
piece2647_5_1015))))))))))) (by decide +kernel))
end SquareFreeLists.QueryBatch
