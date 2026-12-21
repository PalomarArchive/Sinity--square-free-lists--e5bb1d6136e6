module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece3141_0_0 : part store 3141 0 0 155 = true := by decide +kernel
private theorem piece3141_0_155 : part store 3141 0 155 156 = true := by decide +kernel
private theorem piece3141_0_311 : part store 3141 0 311 156 = true := by decide +kernel
private theorem piece3141_0_467 : part store 3141 0 467 156 = true := by decide +kernel
private theorem piece3141_0_623 : part store 3141 0 623 156 = true := by decide +kernel
private theorem piece3141_0_779 : rest store 3141 0 779 = true := by decide +kernel
private theorem piece3141_1_0 : part store 3141 1 0 155 = true := by decide +kernel
private theorem piece3141_1_155 : part store 3141 1 155 156 = true := by decide +kernel
private theorem piece3141_1_311 : part store 3141 1 311 156 = true := by decide +kernel
private theorem piece3141_1_467 : part store 3141 1 467 156 = true := by decide +kernel
private theorem piece3141_1_623 : part store 3141 1 623 156 = true := by decide +kernel
private theorem piece3141_1_779 : rest store 3141 1 779 = true := by decide +kernel
private theorem piece3141_2_0 : part store 3141 2 0 155 = true := by decide +kernel
private theorem piece3141_2_155 : part store 3141 2 155 156 = true := by decide +kernel
private theorem piece3141_2_311 : part store 3141 2 311 156 = true := by decide +kernel
private theorem piece3141_2_467 : part store 3141 2 467 156 = true := by decide +kernel
private theorem piece3141_2_623 : part store 3141 2 623 156 = true := by decide +kernel
private theorem piece3141_2_779 : rest store 3141 2 779 = true := by decide +kernel
private theorem piece3141_3_0 : part store 3141 3 0 155 = true := by decide +kernel
private theorem piece3141_3_155 : part store 3141 3 155 156 = true := by decide +kernel
private theorem piece3141_3_311 : part store 3141 3 311 156 = true := by decide +kernel
private theorem piece3141_3_467 : part store 3141 3 467 156 = true := by decide +kernel
private theorem piece3141_3_623 : part store 3141 3 623 156 = true := by decide +kernel
private theorem piece3141_3_779 : rest store 3141 3 779 = true := by decide +kernel
private theorem frame3141 : portion store 3141 1 := (portion.one (i:=3141) (n:=4) (tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3141_0_0
(rest.prepend (a:=155) (n:=156) piece3141_0_155
(rest.prepend (a:=311) (n:=156) piece3141_0_311
(rest.prepend (a:=467) (n:=156) piece3141_0_467
(rest.prepend (a:=623) (n:=156) piece3141_0_623
piece3141_0_779))))))
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3141_1_0
(rest.prepend (a:=155) (n:=156) piece3141_1_155
(rest.prepend (a:=311) (n:=156) piece3141_1_311
(rest.prepend (a:=467) (n:=156) piece3141_1_467
(rest.prepend (a:=623) (n:=156) piece3141_1_623
piece3141_1_779)))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3141_2_0
(rest.prepend (a:=155) (n:=156) piece3141_2_155
(rest.prepend (a:=311) (n:=156) piece3141_2_311
(rest.prepend (a:=467) (n:=156) piece3141_2_467
(rest.prepend (a:=623) (n:=156) piece3141_2_623
piece3141_2_779))))))
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3141_3_0
(rest.prepend (a:=155) (n:=156) piece3141_3_155
(rest.prepend (a:=311) (n:=156) piece3141_3_311
(rest.prepend (a:=467) (n:=156) piece3141_3_467
(rest.prepend (a:=623) (n:=156) piece3141_3_623
piece3141_3_779)))))))) (by decide +kernel))
private theorem piece3142_0_0 : part store 3142 0 0 155 = true := by decide +kernel
private theorem piece3142_0_155 : part store 3142 0 155 156 = true := by decide +kernel
private theorem piece3142_0_311 : part store 3142 0 311 156 = true := by decide +kernel
private theorem piece3142_0_467 : part store 3142 0 467 156 = true := by decide +kernel
private theorem piece3142_0_623 : part store 3142 0 623 156 = true := by decide +kernel
private theorem piece3142_0_779 : rest store 3142 0 779 = true := by decide +kernel
private theorem piece3142_1_0 : part store 3142 1 0 155 = true := by decide +kernel
private theorem piece3142_1_155 : part store 3142 1 155 156 = true := by decide +kernel
private theorem piece3142_1_311 : part store 3142 1 311 156 = true := by decide +kernel
private theorem piece3142_1_467 : part store 3142 1 467 156 = true := by decide +kernel
private theorem piece3142_1_623 : part store 3142 1 623 156 = true := by decide +kernel
private theorem piece3142_1_779 : rest store 3142 1 779 = true := by decide +kernel
private theorem piece3142_2_0 : part store 3142 2 0 155 = true := by decide +kernel
private theorem piece3142_2_155 : part store 3142 2 155 156 = true := by decide +kernel
private theorem piece3142_2_311 : part store 3142 2 311 156 = true := by decide +kernel
private theorem piece3142_2_467 : part store 3142 2 467 156 = true := by decide +kernel
private theorem piece3142_2_623 : part store 3142 2 623 156 = true := by decide +kernel
private theorem piece3142_2_779 : rest store 3142 2 779 = true := by decide +kernel
private theorem frame3142 : portion store 3142 1 := (portion.one (i:=3142) (n:=3) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3142_0_0
(rest.prepend (a:=155) (n:=156) piece3142_0_155
(rest.prepend (a:=311) (n:=156) piece3142_0_311
(rest.prepend (a:=467) (n:=156) piece3142_0_467
(rest.prepend (a:=623) (n:=156) piece3142_0_623
piece3142_0_779))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3142_1_0
(rest.prepend (a:=155) (n:=156) piece3142_1_155
(rest.prepend (a:=311) (n:=156) piece3142_1_311
(rest.prepend (a:=467) (n:=156) piece3142_1_467
(rest.prepend (a:=623) (n:=156) piece3142_1_623
piece3142_1_779))))))
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3142_2_0
(rest.prepend (a:=155) (n:=156) piece3142_2_155
(rest.prepend (a:=311) (n:=156) piece3142_2_311
(rest.prepend (a:=467) (n:=156) piece3142_2_467
(rest.prepend (a:=623) (n:=156) piece3142_2_623
piece3142_2_779)))))))) (by decide +kernel))
private theorem piece3143_0_0 : part store 3143 0 0 155 = true := by decide +kernel
private theorem piece3143_0_155 : part store 3143 0 155 156 = true := by decide +kernel
private theorem piece3143_0_311 : part store 3143 0 311 156 = true := by decide +kernel
private theorem piece3143_0_467 : part store 3143 0 467 156 = true := by decide +kernel
private theorem piece3143_0_623 : part store 3143 0 623 156 = true := by decide +kernel
private theorem piece3143_0_779 : rest store 3143 0 779 = true := by decide +kernel
private theorem piece3143_1_0 : part store 3143 1 0 155 = true := by decide +kernel
private theorem piece3143_1_155 : part store 3143 1 155 156 = true := by decide +kernel
private theorem piece3143_1_311 : part store 3143 1 311 156 = true := by decide +kernel
private theorem piece3143_1_467 : part store 3143 1 467 156 = true := by decide +kernel
private theorem piece3143_1_623 : part store 3143 1 623 156 = true := by decide +kernel
private theorem piece3143_1_779 : rest store 3143 1 779 = true := by decide +kernel
private theorem frame3143 : portion store 3143 1 := (portion.one (i:=3143) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3143_0_0
(rest.prepend (a:=155) (n:=156) piece3143_0_155
(rest.prepend (a:=311) (n:=156) piece3143_0_311
(rest.prepend (a:=467) (n:=156) piece3143_0_467
(rest.prepend (a:=623) (n:=156) piece3143_0_623
piece3143_0_779))))))
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3143_1_0
(rest.prepend (a:=155) (n:=156) piece3143_1_155
(rest.prepend (a:=311) (n:=156) piece3143_1_311
(rest.prepend (a:=467) (n:=156) piece3143_1_467
(rest.prepend (a:=623) (n:=156) piece3143_1_623
piece3143_1_779))))))) (by decide +kernel))
theorem part60 : portion store 3141 3 := (portion.join
frame3141
(portion.join
frame3142
frame3143))
end SquareFreeLists.QueryBatch
