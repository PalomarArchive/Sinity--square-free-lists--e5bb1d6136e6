module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece3153_0_0 : part store 3153 0 0 144 = true := by decide +kernel
private theorem piece3153_0_144 : part store 3153 0 144 145 = true := by decide +kernel
private theorem piece3153_0_289 : part store 3153 0 289 144 = true := by decide +kernel
private theorem piece3153_0_433 : part store 3153 0 433 145 = true := by decide +kernel
private theorem piece3153_0_578 : part store 3153 0 578 145 = true := by decide +kernel
private theorem piece3153_0_723 : part store 3153 0 723 144 = true := by decide +kernel
private theorem piece3153_0_867 : part store 3153 0 867 145 = true := by decide +kernel
private theorem piece3153_0_1012 : rest store 3153 0 1012 = true := by decide +kernel
private theorem piece3153_1_0 : part store 3153 1 0 144 = true := by decide +kernel
private theorem piece3153_1_144 : part store 3153 1 144 145 = true := by decide +kernel
private theorem piece3153_1_289 : part store 3153 1 289 144 = true := by decide +kernel
private theorem piece3153_1_433 : part store 3153 1 433 145 = true := by decide +kernel
private theorem piece3153_1_578 : part store 3153 1 578 145 = true := by decide +kernel
private theorem piece3153_1_723 : part store 3153 1 723 144 = true := by decide +kernel
private theorem piece3153_1_867 : part store 3153 1 867 145 = true := by decide +kernel
private theorem piece3153_1_1012 : rest store 3153 1 1012 = true := by decide +kernel
private theorem frame3153 : portion store 3153 1 := (portion.one (i:=3153) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=144) piece3153_0_0
(rest.prepend (a:=144) (n:=145) piece3153_0_144
(rest.prepend (a:=289) (n:=144) piece3153_0_289
(rest.prepend (a:=433) (n:=145) piece3153_0_433
(rest.prepend (a:=578) (n:=145) piece3153_0_578
(rest.prepend (a:=723) (n:=144) piece3153_0_723
(rest.prepend (a:=867) (n:=145) piece3153_0_867
piece3153_0_1012))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=144) piece3153_1_0
(rest.prepend (a:=144) (n:=145) piece3153_1_144
(rest.prepend (a:=289) (n:=144) piece3153_1_289
(rest.prepend (a:=433) (n:=145) piece3153_1_433
(rest.prepend (a:=578) (n:=145) piece3153_1_578
(rest.prepend (a:=723) (n:=144) piece3153_1_723
(rest.prepend (a:=867) (n:=145) piece3153_1_867
piece3153_1_1012))))))))) (by decide +kernel))
private theorem piece3154_0_0 : part store 3154 0 0 155 = true := by decide +kernel
private theorem piece3154_0_155 : part store 3154 0 155 156 = true := by decide +kernel
private theorem piece3154_0_311 : part store 3154 0 311 156 = true := by decide +kernel
private theorem piece3154_0_467 : part store 3154 0 467 156 = true := by decide +kernel
private theorem piece3154_0_623 : part store 3154 0 623 156 = true := by decide +kernel
private theorem piece3154_0_779 : rest store 3154 0 779 = true := by decide +kernel
private theorem piece3154_1_0 : part store 3154 1 0 155 = true := by decide +kernel
private theorem piece3154_1_155 : part store 3154 1 155 156 = true := by decide +kernel
private theorem piece3154_1_311 : part store 3154 1 311 156 = true := by decide +kernel
private theorem piece3154_1_467 : part store 3154 1 467 156 = true := by decide +kernel
private theorem piece3154_1_623 : part store 3154 1 623 156 = true := by decide +kernel
private theorem piece3154_1_779 : rest store 3154 1 779 = true := by decide +kernel
private theorem frame3154 : portion store 3154 1 := (portion.one (i:=3154) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3154_0_0
(rest.prepend (a:=155) (n:=156) piece3154_0_155
(rest.prepend (a:=311) (n:=156) piece3154_0_311
(rest.prepend (a:=467) (n:=156) piece3154_0_467
(rest.prepend (a:=623) (n:=156) piece3154_0_623
piece3154_0_779))))))
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3154_1_0
(rest.prepend (a:=155) (n:=156) piece3154_1_155
(rest.prepend (a:=311) (n:=156) piece3154_1_311
(rest.prepend (a:=467) (n:=156) piece3154_1_467
(rest.prepend (a:=623) (n:=156) piece3154_1_623
piece3154_1_779))))))) (by decide +kernel))
private theorem piece3155_0_0 : part store 3155 0 0 143 = true := by decide +kernel
private theorem piece3155_0_143 : part store 3155 0 143 143 = true := by decide +kernel
private theorem piece3155_0_286 : part store 3155 0 286 143 = true := by decide +kernel
private theorem piece3155_0_429 : part store 3155 0 429 143 = true := by decide +kernel
private theorem piece3155_0_572 : rest store 3155 0 572 = true := by decide +kernel
private theorem piece3155_1_0 : part store 3155 1 0 143 = true := by decide +kernel
private theorem piece3155_1_143 : part store 3155 1 143 143 = true := by decide +kernel
private theorem piece3155_1_286 : part store 3155 1 286 143 = true := by decide +kernel
private theorem piece3155_1_429 : part store 3155 1 429 143 = true := by decide +kernel
private theorem piece3155_1_572 : rest store 3155 1 572 = true := by decide +kernel
private theorem frame3155 : portion store 3155 1 := (portion.one (i:=3155) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece3155_0_0
(rest.prepend (a:=143) (n:=143) piece3155_0_143
(rest.prepend (a:=286) (n:=143) piece3155_0_286
(rest.prepend (a:=429) (n:=143) piece3155_0_429
piece3155_0_572)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece3155_1_0
(rest.prepend (a:=143) (n:=143) piece3155_1_143
(rest.prepend (a:=286) (n:=143) piece3155_1_286
(rest.prepend (a:=429) (n:=143) piece3155_1_429
piece3155_1_572)))))) (by decide +kernel))
private theorem piece3156_0_0 : part store 3156 0 0 84 = true := by decide +kernel
private theorem piece3156_0_84 : rest store 3156 0 84 = true := by decide +kernel
private theorem piece3156_1_0 : part store 3156 1 0 84 = true := by decide +kernel
private theorem piece3156_1_84 : rest store 3156 1 84 = true := by decide +kernel
private theorem frame3156 : portion store 3156 1 := (portion.one (i:=3156) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=84) piece3156_0_0
piece3156_0_84))
(tailChecks.one (rest.prepend (a:=0) (n:=84) piece3156_1_0
piece3156_1_84))) (by decide +kernel))
private theorem frame3157 : portion store 3157 1 := (portion.one (i:=3157) (n:=1) (tailChecks.one (show rest store 3157 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3158 : portion store 3158 1 := (portion.one (i:=3158) (n:=1) (tailChecks.one (show rest store 3158 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3159 : portion store 3159 1 := (portion.one (i:=3159) (n:=1) (tailChecks.one (show rest store 3159 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3160_0_0 : part store 3160 0 0 142 = true := by decide +kernel
private theorem piece3160_0_142 : part store 3160 0 142 143 = true := by decide +kernel
private theorem piece3160_0_285 : part store 3160 0 285 142 = true := by decide +kernel
private theorem piece3160_0_427 : part store 3160 0 427 143 = true := by decide +kernel
private theorem piece3160_0_570 : rest store 3160 0 570 = true := by decide +kernel
private theorem frame3160 : portion store 3160 1 := (portion.one (i:=3160) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece3160_0_0
(rest.prepend (a:=142) (n:=143) piece3160_0_142
(rest.prepend (a:=285) (n:=142) piece3160_0_285
(rest.prepend (a:=427) (n:=143) piece3160_0_427
piece3160_0_570))))) (by decide +kernel))
private theorem piece3161_0_0 : part store 3161 0 0 144 = true := by decide +kernel
private theorem piece3161_0_144 : part store 3161 0 144 145 = true := by decide +kernel
private theorem piece3161_0_289 : part store 3161 0 289 144 = true := by decide +kernel
private theorem piece3161_0_433 : part store 3161 0 433 145 = true := by decide +kernel
private theorem piece3161_0_578 : part store 3161 0 578 145 = true := by decide +kernel
private theorem piece3161_0_723 : part store 3161 0 723 144 = true := by decide +kernel
private theorem piece3161_0_867 : part store 3161 0 867 145 = true := by decide +kernel
private theorem piece3161_0_1012 : rest store 3161 0 1012 = true := by decide +kernel
private theorem piece3161_1_0 : part store 3161 1 0 144 = true := by decide +kernel
private theorem piece3161_1_144 : part store 3161 1 144 145 = true := by decide +kernel
private theorem piece3161_1_289 : part store 3161 1 289 144 = true := by decide +kernel
private theorem piece3161_1_433 : part store 3161 1 433 145 = true := by decide +kernel
private theorem piece3161_1_578 : part store 3161 1 578 145 = true := by decide +kernel
private theorem piece3161_1_723 : part store 3161 1 723 144 = true := by decide +kernel
private theorem piece3161_1_867 : part store 3161 1 867 145 = true := by decide +kernel
private theorem piece3161_1_1012 : rest store 3161 1 1012 = true := by decide +kernel
private theorem frame3161 : portion store 3161 1 := (portion.one (i:=3161) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=144) piece3161_0_0
(rest.prepend (a:=144) (n:=145) piece3161_0_144
(rest.prepend (a:=289) (n:=144) piece3161_0_289
(rest.prepend (a:=433) (n:=145) piece3161_0_433
(rest.prepend (a:=578) (n:=145) piece3161_0_578
(rest.prepend (a:=723) (n:=144) piece3161_0_723
(rest.prepend (a:=867) (n:=145) piece3161_0_867
piece3161_0_1012))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=144) piece3161_1_0
(rest.prepend (a:=144) (n:=145) piece3161_1_144
(rest.prepend (a:=289) (n:=144) piece3161_1_289
(rest.prepend (a:=433) (n:=145) piece3161_1_433
(rest.prepend (a:=578) (n:=145) piece3161_1_578
(rest.prepend (a:=723) (n:=144) piece3161_1_723
(rest.prepend (a:=867) (n:=145) piece3161_1_867
piece3161_1_1012))))))))) (by decide +kernel))
private theorem piece3162_0_0 : part store 3162 0 0 155 = true := by decide +kernel
private theorem piece3162_0_155 : part store 3162 0 155 156 = true := by decide +kernel
private theorem piece3162_0_311 : part store 3162 0 311 156 = true := by decide +kernel
private theorem piece3162_0_467 : part store 3162 0 467 156 = true := by decide +kernel
private theorem piece3162_0_623 : part store 3162 0 623 156 = true := by decide +kernel
private theorem piece3162_0_779 : rest store 3162 0 779 = true := by decide +kernel
private theorem piece3162_1_0 : part store 3162 1 0 155 = true := by decide +kernel
private theorem piece3162_1_155 : part store 3162 1 155 156 = true := by decide +kernel
private theorem piece3162_1_311 : part store 3162 1 311 156 = true := by decide +kernel
private theorem piece3162_1_467 : part store 3162 1 467 156 = true := by decide +kernel
private theorem piece3162_1_623 : part store 3162 1 623 156 = true := by decide +kernel
private theorem piece3162_1_779 : rest store 3162 1 779 = true := by decide +kernel
private theorem frame3162 : portion store 3162 1 := (portion.one (i:=3162) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3162_0_0
(rest.prepend (a:=155) (n:=156) piece3162_0_155
(rest.prepend (a:=311) (n:=156) piece3162_0_311
(rest.prepend (a:=467) (n:=156) piece3162_0_467
(rest.prepend (a:=623) (n:=156) piece3162_0_623
piece3162_0_779))))))
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3162_1_0
(rest.prepend (a:=155) (n:=156) piece3162_1_155
(rest.prepend (a:=311) (n:=156) piece3162_1_311
(rest.prepend (a:=467) (n:=156) piece3162_1_467
(rest.prepend (a:=623) (n:=156) piece3162_1_623
piece3162_1_779))))))) (by decide +kernel))
theorem part62 : portion store 3153 10 := (portion.join
(portion.join
(portion.join
frame3153
frame3154)
(portion.join
frame3155
(portion.join
frame3156
frame3157)))
(portion.join
(portion.join
frame3158
frame3159)
(portion.join
frame3160
(portion.join
frame3161
frame3162))))
end SquareFreeLists.QueryBatch
