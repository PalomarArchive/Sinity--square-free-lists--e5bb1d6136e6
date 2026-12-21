module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece3144_0_0 : part store 3144 0 0 155 = true := by decide +kernel
private theorem piece3144_0_155 : part store 3144 0 155 156 = true := by decide +kernel
private theorem piece3144_0_311 : part store 3144 0 311 156 = true := by decide +kernel
private theorem piece3144_0_467 : part store 3144 0 467 156 = true := by decide +kernel
private theorem piece3144_0_623 : part store 3144 0 623 156 = true := by decide +kernel
private theorem piece3144_0_779 : rest store 3144 0 779 = true := by decide +kernel
private theorem piece3144_1_0 : part store 3144 1 0 155 = true := by decide +kernel
private theorem piece3144_1_155 : part store 3144 1 155 156 = true := by decide +kernel
private theorem piece3144_1_311 : part store 3144 1 311 156 = true := by decide +kernel
private theorem piece3144_1_467 : part store 3144 1 467 156 = true := by decide +kernel
private theorem piece3144_1_623 : part store 3144 1 623 156 = true := by decide +kernel
private theorem piece3144_1_779 : rest store 3144 1 779 = true := by decide +kernel
private theorem frame3144 : portion store 3144 1 := (portion.one (i:=3144) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3144_0_0
(rest.prepend (a:=155) (n:=156) piece3144_0_155
(rest.prepend (a:=311) (n:=156) piece3144_0_311
(rest.prepend (a:=467) (n:=156) piece3144_0_467
(rest.prepend (a:=623) (n:=156) piece3144_0_623
piece3144_0_779))))))
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3144_1_0
(rest.prepend (a:=155) (n:=156) piece3144_1_155
(rest.prepend (a:=311) (n:=156) piece3144_1_311
(rest.prepend (a:=467) (n:=156) piece3144_1_467
(rest.prepend (a:=623) (n:=156) piece3144_1_623
piece3144_1_779))))))) (by decide +kernel))
private theorem piece3145_0_0 : part store 3145 0 0 144 = true := by decide +kernel
private theorem piece3145_0_144 : part store 3145 0 144 145 = true := by decide +kernel
private theorem piece3145_0_289 : part store 3145 0 289 144 = true := by decide +kernel
private theorem piece3145_0_433 : part store 3145 0 433 145 = true := by decide +kernel
private theorem piece3145_0_578 : part store 3145 0 578 145 = true := by decide +kernel
private theorem piece3145_0_723 : part store 3145 0 723 144 = true := by decide +kernel
private theorem piece3145_0_867 : part store 3145 0 867 145 = true := by decide +kernel
private theorem piece3145_0_1012 : rest store 3145 0 1012 = true := by decide +kernel
private theorem piece3145_1_0 : part store 3145 1 0 144 = true := by decide +kernel
private theorem piece3145_1_144 : part store 3145 1 144 145 = true := by decide +kernel
private theorem piece3145_1_289 : part store 3145 1 289 144 = true := by decide +kernel
private theorem piece3145_1_433 : part store 3145 1 433 145 = true := by decide +kernel
private theorem piece3145_1_578 : part store 3145 1 578 145 = true := by decide +kernel
private theorem piece3145_1_723 : part store 3145 1 723 144 = true := by decide +kernel
private theorem piece3145_1_867 : part store 3145 1 867 145 = true := by decide +kernel
private theorem piece3145_1_1012 : rest store 3145 1 1012 = true := by decide +kernel
private theorem frame3145 : portion store 3145 1 := (portion.one (i:=3145) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=144) piece3145_0_0
(rest.prepend (a:=144) (n:=145) piece3145_0_144
(rest.prepend (a:=289) (n:=144) piece3145_0_289
(rest.prepend (a:=433) (n:=145) piece3145_0_433
(rest.prepend (a:=578) (n:=145) piece3145_0_578
(rest.prepend (a:=723) (n:=144) piece3145_0_723
(rest.prepend (a:=867) (n:=145) piece3145_0_867
piece3145_0_1012))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=144) piece3145_1_0
(rest.prepend (a:=144) (n:=145) piece3145_1_144
(rest.prepend (a:=289) (n:=144) piece3145_1_289
(rest.prepend (a:=433) (n:=145) piece3145_1_433
(rest.prepend (a:=578) (n:=145) piece3145_1_578
(rest.prepend (a:=723) (n:=144) piece3145_1_723
(rest.prepend (a:=867) (n:=145) piece3145_1_867
piece3145_1_1012))))))))) (by decide +kernel))
private theorem piece3146_0_0 : part store 3146 0 0 143 = true := by decide +kernel
private theorem piece3146_0_143 : part store 3146 0 143 143 = true := by decide +kernel
private theorem piece3146_0_286 : part store 3146 0 286 143 = true := by decide +kernel
private theorem piece3146_0_429 : part store 3146 0 429 143 = true := by decide +kernel
private theorem piece3146_0_572 : rest store 3146 0 572 = true := by decide +kernel
private theorem piece3146_1_0 : part store 3146 1 0 143 = true := by decide +kernel
private theorem piece3146_1_143 : part store 3146 1 143 143 = true := by decide +kernel
private theorem piece3146_1_286 : part store 3146 1 286 143 = true := by decide +kernel
private theorem piece3146_1_429 : part store 3146 1 429 143 = true := by decide +kernel
private theorem piece3146_1_572 : rest store 3146 1 572 = true := by decide +kernel
private theorem frame3146 : portion store 3146 1 := (portion.one (i:=3146) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece3146_0_0
(rest.prepend (a:=143) (n:=143) piece3146_0_143
(rest.prepend (a:=286) (n:=143) piece3146_0_286
(rest.prepend (a:=429) (n:=143) piece3146_0_429
piece3146_0_572)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece3146_1_0
(rest.prepend (a:=143) (n:=143) piece3146_1_143
(rest.prepend (a:=286) (n:=143) piece3146_1_286
(rest.prepend (a:=429) (n:=143) piece3146_1_429
piece3146_1_572)))))) (by decide +kernel))
private theorem piece3147_0_0 : part store 3147 0 0 81 = true := by decide +kernel
private theorem piece3147_0_81 : rest store 3147 0 81 = true := by decide +kernel
private theorem piece3147_1_0 : part store 3147 1 0 81 = true := by decide +kernel
private theorem piece3147_1_81 : rest store 3147 1 81 = true := by decide +kernel
private theorem frame3147 : portion store 3147 1 := (portion.one (i:=3147) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=81) piece3147_0_0
piece3147_0_81))
(tailChecks.one (rest.prepend (a:=0) (n:=81) piece3147_1_0
piece3147_1_81))) (by decide +kernel))
private theorem piece3148_0_0 : rest store 3148 0 0 = true := by decide +kernel
private theorem piece3148_1_0 : rest store 3148 1 0 = true := by decide +kernel
private theorem frame3148 : portion store 3148 1 := (portion.one (i:=3148) (n:=2) (tailChecks.join
(tailChecks.one piece3148_0_0)
(tailChecks.one piece3148_1_0)) (by decide +kernel))
private theorem piece3149_0_0 : rest store 3149 0 0 = true := by decide +kernel
private theorem piece3149_1_0 : rest store 3149 1 0 = true := by decide +kernel
private theorem frame3149 : portion store 3149 1 := (portion.one (i:=3149) (n:=2) (tailChecks.join
(tailChecks.one piece3149_0_0)
(tailChecks.one piece3149_1_0)) (by decide +kernel))
private theorem piece3150_0_0 : rest store 3150 0 0 = true := by decide +kernel
private theorem piece3150_1_0 : rest store 3150 1 0 = true := by decide +kernel
private theorem piece3150_2_0 : rest store 3150 2 0 = true := by decide +kernel
private theorem piece3150_3_0 : rest store 3150 3 0 = true := by decide +kernel
private theorem piece3150_4_0 : rest store 3150 4 0 = true := by decide +kernel
private theorem frame3150 : portion store 3150 1 := (portion.one (i:=3150) (n:=5) (tailChecks.join
(tailChecks.join
(tailChecks.one piece3150_0_0)
(tailChecks.one piece3150_1_0))
(tailChecks.join
(tailChecks.one piece3150_2_0)
(tailChecks.join
(tailChecks.one piece3150_3_0)
(tailChecks.one piece3150_4_0)))) (by decide +kernel))
private theorem piece3151_0_0 : rest store 3151 0 0 = true := by decide +kernel
private theorem piece3151_1_0 : rest store 3151 1 0 = true := by decide +kernel
private theorem frame3151 : portion store 3151 1 := (portion.one (i:=3151) (n:=2) (tailChecks.join
(tailChecks.one piece3151_0_0)
(tailChecks.one piece3151_1_0)) (by decide +kernel))
private theorem piece3152_0_0 : part store 3152 0 0 155 = true := by decide +kernel
private theorem piece3152_0_155 : part store 3152 0 155 156 = true := by decide +kernel
private theorem piece3152_0_311 : part store 3152 0 311 156 = true := by decide +kernel
private theorem piece3152_0_467 : part store 3152 0 467 156 = true := by decide +kernel
private theorem piece3152_0_623 : part store 3152 0 623 156 = true := by decide +kernel
private theorem piece3152_0_779 : rest store 3152 0 779 = true := by decide +kernel
private theorem piece3152_1_0 : part store 3152 1 0 155 = true := by decide +kernel
private theorem piece3152_1_155 : part store 3152 1 155 156 = true := by decide +kernel
private theorem piece3152_1_311 : part store 3152 1 311 156 = true := by decide +kernel
private theorem piece3152_1_467 : part store 3152 1 467 156 = true := by decide +kernel
private theorem piece3152_1_623 : part store 3152 1 623 156 = true := by decide +kernel
private theorem piece3152_1_779 : rest store 3152 1 779 = true := by decide +kernel
private theorem frame3152 : portion store 3152 1 := (portion.one (i:=3152) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3152_0_0
(rest.prepend (a:=155) (n:=156) piece3152_0_155
(rest.prepend (a:=311) (n:=156) piece3152_0_311
(rest.prepend (a:=467) (n:=156) piece3152_0_467
(rest.prepend (a:=623) (n:=156) piece3152_0_623
piece3152_0_779))))))
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3152_1_0
(rest.prepend (a:=155) (n:=156) piece3152_1_155
(rest.prepend (a:=311) (n:=156) piece3152_1_311
(rest.prepend (a:=467) (n:=156) piece3152_1_467
(rest.prepend (a:=623) (n:=156) piece3152_1_623
piece3152_1_779))))))) (by decide +kernel))
theorem part61 : portion store 3144 9 := (portion.join
(portion.join
(portion.join
frame3144
frame3145)
(portion.join
frame3146
frame3147))
(portion.join
(portion.join
frame3148
frame3149)
(portion.join
frame3150
(portion.join
frame3151
frame3152))))
end SquareFreeLists.QueryBatch
