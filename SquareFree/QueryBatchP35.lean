module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2654_0_0 : part store 2654 0 0 154 = true := by decide +kernel
private theorem piece2654_0_154 : part store 2654 0 154 154 = true := by decide +kernel
private theorem piece2654_0_308 : part store 2654 0 308 154 = true := by decide +kernel
private theorem piece2654_0_462 : part store 2654 0 462 154 = true := by decide +kernel
private theorem piece2654_0_616 : part store 2654 0 616 154 = true := by decide +kernel
private theorem piece2654_0_770 : rest store 2654 0 770 = true := by decide +kernel
private theorem frame2654 : portion store 2654 1 := (portion.one (i:=2654) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece2654_0_0
(rest.prepend (a:=154) (n:=154) piece2654_0_154
(rest.prepend (a:=308) (n:=154) piece2654_0_308
(rest.prepend (a:=462) (n:=154) piece2654_0_462
(rest.prepend (a:=616) (n:=154) piece2654_0_616
piece2654_0_770)))))) (by decide +kernel))
private theorem piece2655_0_0 : part store 2655 0 0 145 = true := by decide +kernel
private theorem piece2655_0_145 : part store 2655 0 145 145 = true := by decide +kernel
private theorem piece2655_0_290 : part store 2655 0 290 145 = true := by decide +kernel
private theorem piece2655_0_435 : part store 2655 0 435 145 = true := by decide +kernel
private theorem piece2655_0_580 : part store 2655 0 580 145 = true := by decide +kernel
private theorem piece2655_0_725 : part store 2655 0 725 145 = true := by decide +kernel
private theorem piece2655_0_870 : part store 2655 0 870 145 = true := by decide +kernel
private theorem piece2655_0_1015 : rest store 2655 0 1015 = true := by decide +kernel
private theorem piece2655_1_0 : part store 2655 1 0 145 = true := by decide +kernel
private theorem piece2655_1_145 : part store 2655 1 145 145 = true := by decide +kernel
private theorem piece2655_1_290 : part store 2655 1 290 145 = true := by decide +kernel
private theorem piece2655_1_435 : part store 2655 1 435 145 = true := by decide +kernel
private theorem piece2655_1_580 : part store 2655 1 580 145 = true := by decide +kernel
private theorem piece2655_1_725 : part store 2655 1 725 145 = true := by decide +kernel
private theorem piece2655_1_870 : part store 2655 1 870 145 = true := by decide +kernel
private theorem piece2655_1_1015 : rest store 2655 1 1015 = true := by decide +kernel
private theorem piece2655_2_0 : part store 2655 2 0 145 = true := by decide +kernel
private theorem piece2655_2_145 : part store 2655 2 145 145 = true := by decide +kernel
private theorem piece2655_2_290 : part store 2655 2 290 145 = true := by decide +kernel
private theorem piece2655_2_435 : part store 2655 2 435 145 = true := by decide +kernel
private theorem piece2655_2_580 : part store 2655 2 580 145 = true := by decide +kernel
private theorem piece2655_2_725 : part store 2655 2 725 145 = true := by decide +kernel
private theorem piece2655_2_870 : part store 2655 2 870 145 = true := by decide +kernel
private theorem piece2655_2_1015 : rest store 2655 2 1015 = true := by decide +kernel
private theorem piece2655_3_0 : part store 2655 3 0 145 = true := by decide +kernel
private theorem piece2655_3_145 : part store 2655 3 145 145 = true := by decide +kernel
private theorem piece2655_3_290 : part store 2655 3 290 145 = true := by decide +kernel
private theorem piece2655_3_435 : part store 2655 3 435 145 = true := by decide +kernel
private theorem piece2655_3_580 : part store 2655 3 580 145 = true := by decide +kernel
private theorem piece2655_3_725 : part store 2655 3 725 145 = true := by decide +kernel
private theorem piece2655_3_870 : part store 2655 3 870 145 = true := by decide +kernel
private theorem piece2655_3_1015 : rest store 2655 3 1015 = true := by decide +kernel
private theorem piece2655_4_0 : part store 2655 4 0 145 = true := by decide +kernel
private theorem piece2655_4_145 : part store 2655 4 145 145 = true := by decide +kernel
private theorem piece2655_4_290 : part store 2655 4 290 145 = true := by decide +kernel
private theorem piece2655_4_435 : part store 2655 4 435 145 = true := by decide +kernel
private theorem piece2655_4_580 : part store 2655 4 580 145 = true := by decide +kernel
private theorem piece2655_4_725 : part store 2655 4 725 145 = true := by decide +kernel
private theorem piece2655_4_870 : part store 2655 4 870 145 = true := by decide +kernel
private theorem piece2655_4_1015 : rest store 2655 4 1015 = true := by decide +kernel
private theorem frame2655 : portion store 2655 1 := (portion.one (i:=2655) (n:=5) (tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2655_0_0
(rest.prepend (a:=145) (n:=145) piece2655_0_145
(rest.prepend (a:=290) (n:=145) piece2655_0_290
(rest.prepend (a:=435) (n:=145) piece2655_0_435
(rest.prepend (a:=580) (n:=145) piece2655_0_580
(rest.prepend (a:=725) (n:=145) piece2655_0_725
(rest.prepend (a:=870) (n:=145) piece2655_0_870
piece2655_0_1015))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2655_1_0
(rest.prepend (a:=145) (n:=145) piece2655_1_145
(rest.prepend (a:=290) (n:=145) piece2655_1_290
(rest.prepend (a:=435) (n:=145) piece2655_1_435
(rest.prepend (a:=580) (n:=145) piece2655_1_580
(rest.prepend (a:=725) (n:=145) piece2655_1_725
(rest.prepend (a:=870) (n:=145) piece2655_1_870
piece2655_1_1015)))))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2655_2_0
(rest.prepend (a:=145) (n:=145) piece2655_2_145
(rest.prepend (a:=290) (n:=145) piece2655_2_290
(rest.prepend (a:=435) (n:=145) piece2655_2_435
(rest.prepend (a:=580) (n:=145) piece2655_2_580
(rest.prepend (a:=725) (n:=145) piece2655_2_725
(rest.prepend (a:=870) (n:=145) piece2655_2_870
piece2655_2_1015))))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2655_3_0
(rest.prepend (a:=145) (n:=145) piece2655_3_145
(rest.prepend (a:=290) (n:=145) piece2655_3_290
(rest.prepend (a:=435) (n:=145) piece2655_3_435
(rest.prepend (a:=580) (n:=145) piece2655_3_580
(rest.prepend (a:=725) (n:=145) piece2655_3_725
(rest.prepend (a:=870) (n:=145) piece2655_3_870
piece2655_3_1015))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2655_4_0
(rest.prepend (a:=145) (n:=145) piece2655_4_145
(rest.prepend (a:=290) (n:=145) piece2655_4_290
(rest.prepend (a:=435) (n:=145) piece2655_4_435
(rest.prepend (a:=580) (n:=145) piece2655_4_580
(rest.prepend (a:=725) (n:=145) piece2655_4_725
(rest.prepend (a:=870) (n:=145) piece2655_4_870
piece2655_4_1015))))))))))) (by decide +kernel))
theorem part35 : portion store 2654 2 := (portion.join
frame2654
frame2655)
end SquareFreeLists.QueryBatch
