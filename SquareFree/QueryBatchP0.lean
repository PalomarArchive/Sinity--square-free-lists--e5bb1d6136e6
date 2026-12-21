module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece0_0_0 : rest store 0 0 0 = true := by decide +kernel
private theorem piece0_1_0 : rest store 0 1 0 = true := by decide +kernel
private theorem piece0_2_0 : rest store 0 2 0 = true := by decide +kernel
private theorem piece0_3_0 : rest store 0 3 0 = true := by decide +kernel
private theorem piece0_4_0 : rest store 0 4 0 = true := by decide +kernel
private theorem piece0_5_0 : rest store 0 5 0 = true := by decide +kernel
private theorem piece0_6_0 : rest store 0 6 0 = true := by decide +kernel
private theorem piece0_7_0 : rest store 0 7 0 = true := by decide +kernel
private theorem piece0_8_0 : rest store 0 8 0 = true := by decide +kernel
private theorem piece0_9_0 : rest store 0 9 0 = true := by decide +kernel
private theorem piece0_10_0 : rest store 0 10 0 = true := by decide +kernel
private theorem frame0 : portion store 0 1 := (portion.one (i:=0) (n:=11) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece0_0_0)
(tailChecks.one piece0_1_0))
(tailChecks.join
(tailChecks.one piece0_2_0)
(tailChecks.join
(tailChecks.one piece0_3_0)
(tailChecks.one piece0_4_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece0_5_0)
(tailChecks.join
(tailChecks.one piece0_6_0)
(tailChecks.one piece0_7_0)))
(tailChecks.join
(tailChecks.one piece0_8_0)
(tailChecks.join
(tailChecks.one piece0_9_0)
(tailChecks.one piece0_10_0))))) (by decide +kernel))
private theorem piece1_0_0 : rest store 1 0 0 = true := by decide +kernel
private theorem piece1_1_0 : rest store 1 1 0 = true := by decide +kernel
private theorem piece1_2_0 : rest store 1 2 0 = true := by decide +kernel
private theorem piece1_3_0 : rest store 1 3 0 = true := by decide +kernel
private theorem piece1_4_0 : rest store 1 4 0 = true := by decide +kernel
private theorem piece1_5_0 : rest store 1 5 0 = true := by decide +kernel
private theorem piece1_6_0 : rest store 1 6 0 = true := by decide +kernel
private theorem piece1_7_0 : rest store 1 7 0 = true := by decide +kernel
private theorem piece1_8_0 : rest store 1 8 0 = true := by decide +kernel
private theorem piece1_9_0 : rest store 1 9 0 = true := by decide +kernel
private theorem piece1_10_0 : rest store 1 10 0 = true := by decide +kernel
private theorem piece1_11_0 : rest store 1 11 0 = true := by decide +kernel
private theorem piece1_12_0 : rest store 1 12 0 = true := by decide +kernel
private theorem piece1_13_0 : rest store 1 13 0 = true := by decide +kernel
private theorem frame1 : portion store 1 1 := (portion.one (i:=1) (n:=14) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1_0_0)
(tailChecks.join
(tailChecks.one piece1_1_0)
(tailChecks.one piece1_2_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1_3_0)
(tailChecks.one piece1_4_0))
(tailChecks.join
(tailChecks.one piece1_5_0)
(tailChecks.one piece1_6_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1_7_0)
(tailChecks.join
(tailChecks.one piece1_8_0)
(tailChecks.one piece1_9_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1_10_0)
(tailChecks.one piece1_11_0))
(tailChecks.join
(tailChecks.one piece1_12_0)
(tailChecks.one piece1_13_0))))) (by decide +kernel))
theorem part0 : portion store 0 2 := (portion.join
frame0
frame1)
end SquareFreeLists.QueryBatch
