module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece3136_0_0 : part store 3136 0 0 143 = true := by decide +kernel
private theorem piece3136_0_143 : part store 3136 0 143 143 = true := by decide +kernel
private theorem piece3136_0_286 : part store 3136 0 286 143 = true := by decide +kernel
private theorem piece3136_0_429 : part store 3136 0 429 143 = true := by decide +kernel
private theorem piece3136_0_572 : rest store 3136 0 572 = true := by decide +kernel
private theorem piece3136_1_0 : part store 3136 1 0 143 = true := by decide +kernel
private theorem piece3136_1_143 : part store 3136 1 143 143 = true := by decide +kernel
private theorem piece3136_1_286 : part store 3136 1 286 143 = true := by decide +kernel
private theorem piece3136_1_429 : part store 3136 1 429 143 = true := by decide +kernel
private theorem piece3136_1_572 : rest store 3136 1 572 = true := by decide +kernel
private theorem piece3136_2_0 : part store 3136 2 0 143 = true := by decide +kernel
private theorem piece3136_2_143 : part store 3136 2 143 143 = true := by decide +kernel
private theorem piece3136_2_286 : part store 3136 2 286 143 = true := by decide +kernel
private theorem piece3136_2_429 : part store 3136 2 429 143 = true := by decide +kernel
private theorem piece3136_2_572 : rest store 3136 2 572 = true := by decide +kernel
private theorem piece3136_3_0 : part store 3136 3 0 143 = true := by decide +kernel
private theorem piece3136_3_143 : part store 3136 3 143 143 = true := by decide +kernel
private theorem piece3136_3_286 : part store 3136 3 286 143 = true := by decide +kernel
private theorem piece3136_3_429 : part store 3136 3 429 143 = true := by decide +kernel
private theorem piece3136_3_572 : rest store 3136 3 572 = true := by decide +kernel
private theorem frame3136 : portion store 3136 1 := (portion.one (i:=3136) (n:=4) (tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece3136_0_0
(rest.prepend (a:=143) (n:=143) piece3136_0_143
(rest.prepend (a:=286) (n:=143) piece3136_0_286
(rest.prepend (a:=429) (n:=143) piece3136_0_429
piece3136_0_572)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece3136_1_0
(rest.prepend (a:=143) (n:=143) piece3136_1_143
(rest.prepend (a:=286) (n:=143) piece3136_1_286
(rest.prepend (a:=429) (n:=143) piece3136_1_429
piece3136_1_572))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece3136_2_0
(rest.prepend (a:=143) (n:=143) piece3136_2_143
(rest.prepend (a:=286) (n:=143) piece3136_2_286
(rest.prepend (a:=429) (n:=143) piece3136_2_429
piece3136_2_572)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece3136_3_0
(rest.prepend (a:=143) (n:=143) piece3136_3_143
(rest.prepend (a:=286) (n:=143) piece3136_3_286
(rest.prepend (a:=429) (n:=143) piece3136_3_429
piece3136_3_572))))))) (by decide +kernel))
private theorem piece3137_0_0 : part store 3137 0 0 81 = true := by decide +kernel
private theorem piece3137_0_81 : rest store 3137 0 81 = true := by decide +kernel
private theorem piece3137_1_0 : part store 3137 1 0 81 = true := by decide +kernel
private theorem piece3137_1_81 : rest store 3137 1 81 = true := by decide +kernel
private theorem piece3137_2_0 : part store 3137 2 0 81 = true := by decide +kernel
private theorem piece3137_2_81 : rest store 3137 2 81 = true := by decide +kernel
private theorem piece3137_3_0 : part store 3137 3 0 81 = true := by decide +kernel
private theorem piece3137_3_81 : rest store 3137 3 81 = true := by decide +kernel
private theorem frame3137 : portion store 3137 1 := (portion.one (i:=3137) (n:=4) (tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=81) piece3137_0_0
piece3137_0_81))
(tailChecks.one (rest.prepend (a:=0) (n:=81) piece3137_1_0
piece3137_1_81)))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=81) piece3137_2_0
piece3137_2_81))
(tailChecks.one (rest.prepend (a:=0) (n:=81) piece3137_3_0
piece3137_3_81)))) (by decide +kernel))
private theorem piece3138_0_0 : rest store 3138 0 0 = true := by decide +kernel
private theorem piece3138_1_0 : rest store 3138 1 0 = true := by decide +kernel
private theorem piece3138_2_0 : rest store 3138 2 0 = true := by decide +kernel
private theorem piece3138_3_0 : rest store 3138 3 0 = true := by decide +kernel
private theorem frame3138 : portion store 3138 1 := (portion.one (i:=3138) (n:=4) (tailChecks.join
(tailChecks.join
(tailChecks.one piece3138_0_0)
(tailChecks.one piece3138_1_0))
(tailChecks.join
(tailChecks.one piece3138_2_0)
(tailChecks.one piece3138_3_0))) (by decide +kernel))
private theorem piece3139_0_0 : rest store 3139 0 0 = true := by decide +kernel
private theorem piece3139_1_0 : rest store 3139 1 0 = true := by decide +kernel
private theorem piece3139_2_0 : rest store 3139 2 0 = true := by decide +kernel
private theorem piece3139_3_0 : rest store 3139 3 0 = true := by decide +kernel
private theorem frame3139 : portion store 3139 1 := (portion.one (i:=3139) (n:=4) (tailChecks.join
(tailChecks.join
(tailChecks.one piece3139_0_0)
(tailChecks.one piece3139_1_0))
(tailChecks.join
(tailChecks.one piece3139_2_0)
(tailChecks.one piece3139_3_0))) (by decide +kernel))
private theorem piece3140_0_0 : rest store 3140 0 0 = true := by decide +kernel
private theorem piece3140_1_0 : rest store 3140 1 0 = true := by decide +kernel
private theorem piece3140_2_0 : rest store 3140 2 0 = true := by decide +kernel
private theorem piece3140_3_0 : rest store 3140 3 0 = true := by decide +kernel
private theorem piece3140_4_0 : rest store 3140 4 0 = true := by decide +kernel
private theorem piece3140_5_0 : rest store 3140 5 0 = true := by decide +kernel
private theorem piece3140_6_0 : rest store 3140 6 0 = true := by decide +kernel
private theorem piece3140_7_0 : rest store 3140 7 0 = true := by decide +kernel
private theorem piece3140_8_0 : rest store 3140 8 0 = true := by decide +kernel
private theorem piece3140_9_0 : rest store 3140 9 0 = true := by decide +kernel
private theorem piece3140_10_0 : rest store 3140 10 0 = true := by decide +kernel
private theorem piece3140_11_0 : rest store 3140 11 0 = true := by decide +kernel
private theorem piece3140_12_0 : rest store 3140 12 0 = true := by decide +kernel
private theorem piece3140_13_0 : rest store 3140 13 0 = true := by decide +kernel
private theorem frame3140 : portion store 3140 1 := (portion.one (i:=3140) (n:=14) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece3140_0_0)
(tailChecks.join
(tailChecks.one piece3140_1_0)
(tailChecks.one piece3140_2_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece3140_3_0)
(tailChecks.one piece3140_4_0))
(tailChecks.join
(tailChecks.one piece3140_5_0)
(tailChecks.one piece3140_6_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece3140_7_0)
(tailChecks.join
(tailChecks.one piece3140_8_0)
(tailChecks.one piece3140_9_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece3140_10_0)
(tailChecks.one piece3140_11_0))
(tailChecks.join
(tailChecks.one piece3140_12_0)
(tailChecks.one piece3140_13_0))))) (by decide +kernel))
theorem part59 : portion store 3136 5 := (portion.join
(portion.join
frame3136
frame3137)
(portion.join
frame3138
(portion.join
frame3139
frame3140)))
end SquareFreeLists.QueryBatch
