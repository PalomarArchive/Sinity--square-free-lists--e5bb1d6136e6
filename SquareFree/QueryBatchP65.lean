module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece3259_0_0 : part store 3259 0 0 144 = true := by decide +kernel
private theorem piece3259_0_144 : part store 3259 0 144 145 = true := by decide +kernel
private theorem piece3259_0_289 : part store 3259 0 289 144 = true := by decide +kernel
private theorem piece3259_0_433 : part store 3259 0 433 145 = true := by decide +kernel
private theorem piece3259_0_578 : part store 3259 0 578 145 = true := by decide +kernel
private theorem piece3259_0_723 : part store 3259 0 723 144 = true := by decide +kernel
private theorem piece3259_0_867 : part store 3259 0 867 145 = true := by decide +kernel
private theorem piece3259_0_1012 : rest store 3259 0 1012 = true := by decide +kernel
private theorem frame3259 : portion store 3259 1 := (portion.one (i:=3259) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece3259_0_0
(rest.prepend (a:=144) (n:=145) piece3259_0_144
(rest.prepend (a:=289) (n:=144) piece3259_0_289
(rest.prepend (a:=433) (n:=145) piece3259_0_433
(rest.prepend (a:=578) (n:=145) piece3259_0_578
(rest.prepend (a:=723) (n:=144) piece3259_0_723
(rest.prepend (a:=867) (n:=145) piece3259_0_867
piece3259_0_1012)))))))) (by decide +kernel))
private theorem piece3260_0_0 : part store 3260 0 0 155 = true := by decide +kernel
private theorem piece3260_0_155 : part store 3260 0 155 156 = true := by decide +kernel
private theorem piece3260_0_311 : part store 3260 0 311 156 = true := by decide +kernel
private theorem piece3260_0_467 : part store 3260 0 467 156 = true := by decide +kernel
private theorem piece3260_0_623 : part store 3260 0 623 156 = true := by decide +kernel
private theorem piece3260_0_779 : rest store 3260 0 779 = true := by decide +kernel
private theorem frame3260 : portion store 3260 1 := (portion.one (i:=3260) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=155) piece3260_0_0
(rest.prepend (a:=155) (n:=156) piece3260_0_155
(rest.prepend (a:=311) (n:=156) piece3260_0_311
(rest.prepend (a:=467) (n:=156) piece3260_0_467
(rest.prepend (a:=623) (n:=156) piece3260_0_623
piece3260_0_779)))))) (by decide +kernel))
private theorem piece3261_0_0 : part store 3261 0 0 131 = true := by decide +kernel
private theorem piece3261_0_131 : part store 3261 0 131 131 = true := by decide +kernel
private theorem piece3261_0_262 : part store 3261 0 262 131 = true := by decide +kernel
private theorem piece3261_0_393 : part store 3261 0 393 131 = true := by decide +kernel
private theorem piece3261_0_524 : rest store 3261 0 524 = true := by decide +kernel
private theorem frame3261 : portion store 3261 1 := (portion.one (i:=3261) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=131) piece3261_0_0
(rest.prepend (a:=131) (n:=131) piece3261_0_131
(rest.prepend (a:=262) (n:=131) piece3261_0_262
(rest.prepend (a:=393) (n:=131) piece3261_0_393
piece3261_0_524))))) (by decide +kernel))
private theorem frame3262 : portion store 3262 1 := (portion.one (i:=3262) (n:=1) (tailChecks.one (show rest store 3262 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3263 : portion store 3263 1 := (portion.one (i:=3263) (n:=1) (tailChecks.one (show rest store 3263 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3264 : portion store 3264 1 := (portion.one (i:=3264) (n:=1) (tailChecks.one (show rest store 3264 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3265 : portion store 3265 1 := (portion.one (i:=3265) (n:=1) (tailChecks.one (show rest store 3265 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3266_0_0 : part store 3266 0 0 131 = true := by decide +kernel
private theorem piece3266_0_131 : part store 3266 0 131 131 = true := by decide +kernel
private theorem piece3266_0_262 : part store 3266 0 262 131 = true := by decide +kernel
private theorem piece3266_0_393 : part store 3266 0 393 131 = true := by decide +kernel
private theorem piece3266_0_524 : rest store 3266 0 524 = true := by decide +kernel
private theorem frame3266 : portion store 3266 1 := (portion.one (i:=3266) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=131) piece3266_0_0
(rest.prepend (a:=131) (n:=131) piece3266_0_131
(rest.prepend (a:=262) (n:=131) piece3266_0_262
(rest.prepend (a:=393) (n:=131) piece3266_0_393
piece3266_0_524))))) (by decide +kernel))
private theorem frame3267 : portion store 3267 1 := (portion.one (i:=3267) (n:=1) (tailChecks.one (show rest store 3267 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3268 : portion store 3268 1 := (portion.one (i:=3268) (n:=1) (tailChecks.one (show rest store 3268 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3269 : portion store 3269 1 := (portion.one (i:=3269) (n:=1) (tailChecks.one (show rest store 3269 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3270 : portion store 3270 1 := (portion.one (i:=3270) (n:=1) (tailChecks.one (show rest store 3270 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3271 : portion store 3271 1 := (portion.one (i:=3271) (n:=1) (tailChecks.one (show rest store 3271 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3272_0_0 : rest store 3272 0 0 = true := by decide +kernel
private theorem piece3272_1_0 : rest store 3272 1 0 = true := by decide +kernel
private theorem frame3272 : portion store 3272 1 := (portion.one (i:=3272) (n:=2) (tailChecks.join
(tailChecks.one piece3272_0_0)
(tailChecks.one piece3272_1_0)) (by decide +kernel))
private theorem frame3273 : portion store 3273 1 := (portion.one (i:=3273) (n:=1) (tailChecks.one (show rest store 3273 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3274 : portion store 3274 1 := (portion.one (i:=3274) (n:=1) (tailChecks.one (show rest store 3274 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3275 : portion store 3275 1 := (portion.one (i:=3275) (n:=1) (tailChecks.one (show rest store 3275 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3276 : portion store 3276 1 := (portion.one (i:=3276) (n:=1) (tailChecks.one (show rest store 3276 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3277_0_0 : part store 3277 0 0 111 = true := by decide +kernel
private theorem piece3277_0_111 : rest store 3277 0 111 = true := by decide +kernel
private theorem frame3277 : portion store 3277 1 := (portion.one (i:=3277) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=111) piece3277_0_0
piece3277_0_111)) (by decide +kernel))
private theorem frame3278 : portion store 3278 1 := (portion.one (i:=3278) (n:=1) (tailChecks.one (show rest store 3278 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3279 : portion store 3279 1 := (portion.one (i:=3279) (n:=1) (tailChecks.one (show rest store 3279 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3280_0_0 : part store 3280 0 0 111 = true := by decide +kernel
private theorem piece3280_0_111 : rest store 3280 0 111 = true := by decide +kernel
private theorem frame3280 : portion store 3280 1 := (portion.one (i:=3280) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=111) piece3280_0_0
piece3280_0_111)) (by decide +kernel))
private theorem frame3281 : portion store 3281 1 := (portion.one (i:=3281) (n:=1) (tailChecks.one (show rest store 3281 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3282 : portion store 3282 1 := (portion.one (i:=3282) (n:=1) (tailChecks.one (show rest store 3282 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3283_0_0 : part store 3283 0 0 123 = true := by decide +kernel
private theorem piece3283_0_123 : part store 3283 0 123 124 = true := by decide +kernel
private theorem piece3283_0_247 : part store 3283 0 247 123 = true := by decide +kernel
private theorem piece3283_0_370 : rest store 3283 0 370 = true := by decide +kernel
private theorem frame3283 : portion store 3283 1 := (portion.one (i:=3283) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=123) piece3283_0_0
(rest.prepend (a:=123) (n:=124) piece3283_0_123
(rest.prepend (a:=247) (n:=123) piece3283_0_247
piece3283_0_370)))) (by decide +kernel))
private theorem frame3284 : portion store 3284 1 := (portion.one (i:=3284) (n:=1) (tailChecks.one (show rest store 3284 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3285 : portion store 3285 1 := (portion.one (i:=3285) (n:=1) (tailChecks.one (show rest store 3285 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3286 : portion store 3286 1 := (portion.one (i:=3286) (n:=1) (tailChecks.one (show rest store 3286 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3287_0_0 : part store 3287 0 0 154 = true := by decide +kernel
private theorem piece3287_0_154 : part store 3287 0 154 154 = true := by decide +kernel
private theorem piece3287_0_308 : part store 3287 0 308 154 = true := by decide +kernel
private theorem piece3287_0_462 : part store 3287 0 462 154 = true := by decide +kernel
private theorem piece3287_0_616 : part store 3287 0 616 154 = true := by decide +kernel
private theorem piece3287_0_770 : rest store 3287 0 770 = true := by decide +kernel
private theorem frame3287 : portion store 3287 1 := (portion.one (i:=3287) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece3287_0_0
(rest.prepend (a:=154) (n:=154) piece3287_0_154
(rest.prepend (a:=308) (n:=154) piece3287_0_308
(rest.prepend (a:=462) (n:=154) piece3287_0_462
(rest.prepend (a:=616) (n:=154) piece3287_0_616
piece3287_0_770)))))) (by decide +kernel))
private theorem piece3288_0_0 : part store 3288 0 0 140 = true := by decide +kernel
private theorem piece3288_0_140 : part store 3288 0 140 141 = true := by decide +kernel
private theorem piece3288_0_281 : part store 3288 0 281 140 = true := by decide +kernel
private theorem piece3288_0_421 : part store 3288 0 421 141 = true := by decide +kernel
private theorem piece3288_0_562 : rest store 3288 0 562 = true := by decide +kernel
private theorem frame3288 : portion store 3288 1 := (portion.one (i:=3288) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece3288_0_0
(rest.prepend (a:=140) (n:=141) piece3288_0_140
(rest.prepend (a:=281) (n:=140) piece3288_0_281
(rest.prepend (a:=421) (n:=141) piece3288_0_421
piece3288_0_562))))) (by decide +kernel))
private theorem piece3289_0_0 : part store 3289 0 0 131 = true := by decide +kernel
private theorem piece3289_0_131 : part store 3289 0 131 131 = true := by decide +kernel
private theorem piece3289_0_262 : rest store 3289 0 262 = true := by decide +kernel
private theorem frame3289 : portion store 3289 1 := (portion.one (i:=3289) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=131) piece3289_0_0
(rest.prepend (a:=131) (n:=131) piece3289_0_131
piece3289_0_262))) (by decide +kernel))
private theorem piece3290_0_0 : part store 3290 0 0 155 = true := by decide +kernel
private theorem piece3290_0_155 : part store 3290 0 155 156 = true := by decide +kernel
private theorem piece3290_0_311 : part store 3290 0 311 156 = true := by decide +kernel
private theorem piece3290_0_467 : part store 3290 0 467 156 = true := by decide +kernel
private theorem piece3290_0_623 : part store 3290 0 623 156 = true := by decide +kernel
private theorem piece3290_0_779 : rest store 3290 0 779 = true := by decide +kernel
private theorem frame3290 : portion store 3290 1 := (portion.one (i:=3290) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=155) piece3290_0_0
(rest.prepend (a:=155) (n:=156) piece3290_0_155
(rest.prepend (a:=311) (n:=156) piece3290_0_311
(rest.prepend (a:=467) (n:=156) piece3290_0_467
(rest.prepend (a:=623) (n:=156) piece3290_0_623
piece3290_0_779)))))) (by decide +kernel))
private theorem piece3291_0_0 : part store 3291 0 0 85 = true := by decide +kernel
private theorem piece3291_0_85 : rest store 3291 0 85 = true := by decide +kernel
private theorem frame3291 : portion store 3291 1 := (portion.one (i:=3291) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece3291_0_0
piece3291_0_85)) (by decide +kernel))
private theorem frame3292 : portion store 3292 1 := (portion.one (i:=3292) (n:=1) (tailChecks.one (show rest store 3292 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3293 : portion store 3293 1 := (portion.one (i:=3293) (n:=1) (tailChecks.one (show rest store 3293 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3294 : portion store 3294 1 := (portion.one (i:=3294) (n:=1) (tailChecks.one (show rest store 3294 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3295 : portion store 3295 1 := (portion.one (i:=3295) (n:=1) (tailChecks.one (show rest store 3295 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3296_0_0 : part store 3296 0 0 104 = true := by decide +kernel
private theorem piece3296_0_104 : rest store 3296 0 104 = true := by decide +kernel
private theorem frame3296 : portion store 3296 1 := (portion.one (i:=3296) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=104) piece3296_0_0
piece3296_0_104)) (by decide +kernel))
private theorem frame3297 : portion store 3297 1 := (portion.one (i:=3297) (n:=1) (tailChecks.one (show rest store 3297 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3298 : portion store 3298 1 := (portion.one (i:=3298) (n:=1) (tailChecks.one (show rest store 3298 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3299 : portion store 3299 1 := (portion.one (i:=3299) (n:=1) (tailChecks.one (show rest store 3299 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3300 : portion store 3300 1 := (portion.one (i:=3300) (n:=1) (tailChecks.one (show rest store 3300 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3301 : portion store 3301 1 := (portion.one (i:=3301) (n:=1) (tailChecks.one (show rest store 3301 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3302_0_0 : part store 3302 0 0 144 = true := by decide +kernel
private theorem piece3302_0_144 : part store 3302 0 144 144 = true := by decide +kernel
private theorem piece3302_0_288 : rest store 3302 0 288 = true := by decide +kernel
private theorem frame3302 : portion store 3302 1 := (portion.one (i:=3302) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece3302_0_0
(rest.prepend (a:=144) (n:=144) piece3302_0_144
piece3302_0_288))) (by decide +kernel))
private theorem piece3303_0_0 : part store 3303 0 0 141 = true := by decide +kernel
private theorem piece3303_0_141 : part store 3303 0 141 142 = true := by decide +kernel
private theorem piece3303_0_283 : part store 3303 0 283 141 = true := by decide +kernel
private theorem piece3303_0_424 : rest store 3303 0 424 = true := by decide +kernel
private theorem frame3303 : portion store 3303 1 := (portion.one (i:=3303) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece3303_0_0
(rest.prepend (a:=141) (n:=142) piece3303_0_141
(rest.prepend (a:=283) (n:=141) piece3303_0_283
piece3303_0_424)))) (by decide +kernel))
private theorem piece3304_0_0 : part store 3304 0 0 151 = true := by decide +kernel
private theorem piece3304_0_151 : rest store 3304 0 151 = true := by decide +kernel
private theorem frame3304 : portion store 3304 1 := (portion.one (i:=3304) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece3304_0_0
piece3304_0_151)) (by decide +kernel))
private theorem frame3305 : portion store 3305 1 := (portion.one (i:=3305) (n:=1) (tailChecks.one (show rest store 3305 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3306 : portion store 3306 1 := (portion.one (i:=3306) (n:=1) (tailChecks.one (show rest store 3306 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3307 : portion store 3307 1 := (portion.one (i:=3307) (n:=1) (tailChecks.one (show rest store 3307 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3308 : portion store 3308 1 := (portion.one (i:=3308) (n:=1) (tailChecks.one (show rest store 3308 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3309 : portion store 3309 1 := (portion.one (i:=3309) (n:=1) (tailChecks.one (show rest store 3309 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3310_0_0 : rest store 3310 0 0 = true := by decide +kernel
private theorem piece3310_1_0 : rest store 3310 1 0 = true := by decide +kernel
private theorem frame3310 : portion store 3310 1 := (portion.one (i:=3310) (n:=2) (tailChecks.join
(tailChecks.one piece3310_0_0)
(tailChecks.one piece3310_1_0)) (by decide +kernel))
private theorem frame3311 : portion store 3311 1 := (portion.one (i:=3311) (n:=1) (tailChecks.one (show rest store 3311 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3312 : portion store 3312 1 := (portion.one (i:=3312) (n:=1) (tailChecks.one (show rest store 3312 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3313 : portion store 3313 1 := (portion.one (i:=3313) (n:=1) (tailChecks.one (show rest store 3313 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3314 : portion store 3314 1 := (portion.one (i:=3314) (n:=1) (tailChecks.one (show rest store 3314 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3315 : portion store 3315 1 := (portion.one (i:=3315) (n:=1) (tailChecks.one (show rest store 3315 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3316 : portion store 3316 1 := (portion.one (i:=3316) (n:=1) (tailChecks.one (show rest store 3316 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3317 : portion store 3317 1 := (portion.one (i:=3317) (n:=1) (tailChecks.one (show rest store 3317 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3318 : portion store 3318 1 := (portion.one (i:=3318) (n:=1) (tailChecks.one (show rest store 3318 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3319 : portion store 3319 1 := (portion.one (i:=3319) (n:=1) (tailChecks.one (show rest store 3319 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3320 : portion store 3320 1 := (portion.one (i:=3320) (n:=1) (tailChecks.one (show rest store 3320 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3321_0_0 : part store 3321 0 0 81 = true := by decide +kernel
private theorem piece3321_0_81 : rest store 3321 0 81 = true := by decide +kernel
private theorem frame3321 : portion store 3321 1 := (portion.one (i:=3321) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=81) piece3321_0_0
piece3321_0_81)) (by decide +kernel))
private theorem frame3322 : portion store 3322 1 := (portion.one (i:=3322) (n:=1) (tailChecks.one (show rest store 3322 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3323 : portion store 3323 1 := (portion.one (i:=3323) (n:=1) (tailChecks.one (show rest store 3323 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3324_0_0 : part store 3324 0 0 153 = true := by decide +kernel
private theorem piece3324_0_153 : part store 3324 0 153 154 = true := by decide +kernel
private theorem piece3324_0_307 : part store 3324 0 307 154 = true := by decide +kernel
private theorem piece3324_0_461 : part store 3324 0 461 154 = true := by decide +kernel
private theorem piece3324_0_615 : part store 3324 0 615 154 = true := by decide +kernel
private theorem piece3324_0_769 : rest store 3324 0 769 = true := by decide +kernel
private theorem frame3324 : portion store 3324 1 := (portion.one (i:=3324) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=153) piece3324_0_0
(rest.prepend (a:=153) (n:=154) piece3324_0_153
(rest.prepend (a:=307) (n:=154) piece3324_0_307
(rest.prepend (a:=461) (n:=154) piece3324_0_461
(rest.prepend (a:=615) (n:=154) piece3324_0_615
piece3324_0_769)))))) (by decide +kernel))
private theorem piece3325_0_0 : part store 3325 0 0 143 = true := by decide +kernel
private theorem piece3325_0_143 : part store 3325 0 143 143 = true := by decide +kernel
private theorem piece3325_0_286 : part store 3325 0 286 143 = true := by decide +kernel
private theorem piece3325_0_429 : part store 3325 0 429 143 = true := by decide +kernel
private theorem piece3325_0_572 : part store 3325 0 572 143 = true := by decide +kernel
private theorem piece3325_0_715 : part store 3325 0 715 143 = true := by decide +kernel
private theorem piece3325_0_858 : part store 3325 0 858 143 = true := by decide +kernel
private theorem piece3325_0_1001 : rest store 3325 0 1001 = true := by decide +kernel
private theorem frame3325 : portion store 3325 1 := (portion.one (i:=3325) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece3325_0_0
(rest.prepend (a:=143) (n:=143) piece3325_0_143
(rest.prepend (a:=286) (n:=143) piece3325_0_286
(rest.prepend (a:=429) (n:=143) piece3325_0_429
(rest.prepend (a:=572) (n:=143) piece3325_0_572
(rest.prepend (a:=715) (n:=143) piece3325_0_715
(rest.prepend (a:=858) (n:=143) piece3325_0_858
piece3325_0_1001)))))))) (by decide +kernel))
private theorem piece3326_0_0 : part store 3326 0 0 153 = true := by decide +kernel
private theorem piece3326_0_153 : part store 3326 0 153 154 = true := by decide +kernel
private theorem piece3326_0_307 : part store 3326 0 307 154 = true := by decide +kernel
private theorem piece3326_0_461 : part store 3326 0 461 154 = true := by decide +kernel
private theorem piece3326_0_615 : part store 3326 0 615 154 = true := by decide +kernel
private theorem piece3326_0_769 : rest store 3326 0 769 = true := by decide +kernel
private theorem frame3326 : portion store 3326 1 := (portion.one (i:=3326) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=153) piece3326_0_0
(rest.prepend (a:=153) (n:=154) piece3326_0_153
(rest.prepend (a:=307) (n:=154) piece3326_0_307
(rest.prepend (a:=461) (n:=154) piece3326_0_461
(rest.prepend (a:=615) (n:=154) piece3326_0_615
piece3326_0_769)))))) (by decide +kernel))
private theorem frame3327 : portion store 3327 1 := (portion.one (i:=3327) (n:=1) (tailChecks.one (show rest store 3327 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3328 : portion store 3328 1 := (portion.one (i:=3328) (n:=1) (tailChecks.one (show rest store 3328 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3329 : portion store 3329 1 := (portion.one (i:=3329) (n:=1) (tailChecks.one (show rest store 3329 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3330_0_0 : part store 3330 0 0 81 = true := by decide +kernel
private theorem piece3330_0_81 : rest store 3330 0 81 = true := by decide +kernel
private theorem frame3330 : portion store 3330 1 := (portion.one (i:=3330) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=81) piece3330_0_0
piece3330_0_81)) (by decide +kernel))
private theorem frame3331 : portion store 3331 1 := (portion.one (i:=3331) (n:=1) (tailChecks.one (show rest store 3331 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3332 : portion store 3332 1 := (portion.one (i:=3332) (n:=1) (tailChecks.one (show rest store 3332 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3333_0_0 : part store 3333 0 0 143 = true := by decide +kernel
private theorem piece3333_0_143 : part store 3333 0 143 143 = true := by decide +kernel
private theorem piece3333_0_286 : part store 3333 0 286 143 = true := by decide +kernel
private theorem piece3333_0_429 : part store 3333 0 429 143 = true := by decide +kernel
private theorem piece3333_0_572 : part store 3333 0 572 143 = true := by decide +kernel
private theorem piece3333_0_715 : part store 3333 0 715 143 = true := by decide +kernel
private theorem piece3333_0_858 : part store 3333 0 858 143 = true := by decide +kernel
private theorem piece3333_0_1001 : rest store 3333 0 1001 = true := by decide +kernel
private theorem frame3333 : portion store 3333 1 := (portion.one (i:=3333) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece3333_0_0
(rest.prepend (a:=143) (n:=143) piece3333_0_143
(rest.prepend (a:=286) (n:=143) piece3333_0_286
(rest.prepend (a:=429) (n:=143) piece3333_0_429
(rest.prepend (a:=572) (n:=143) piece3333_0_572
(rest.prepend (a:=715) (n:=143) piece3333_0_715
(rest.prepend (a:=858) (n:=143) piece3333_0_858
piece3333_0_1001)))))))) (by decide +kernel))
private theorem piece3334_0_0 : part store 3334 0 0 153 = true := by decide +kernel
private theorem piece3334_0_153 : part store 3334 0 153 154 = true := by decide +kernel
private theorem piece3334_0_307 : part store 3334 0 307 154 = true := by decide +kernel
private theorem piece3334_0_461 : part store 3334 0 461 154 = true := by decide +kernel
private theorem piece3334_0_615 : part store 3334 0 615 154 = true := by decide +kernel
private theorem piece3334_0_769 : rest store 3334 0 769 = true := by decide +kernel
private theorem frame3334 : portion store 3334 1 := (portion.one (i:=3334) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=153) piece3334_0_0
(rest.prepend (a:=153) (n:=154) piece3334_0_153
(rest.prepend (a:=307) (n:=154) piece3334_0_307
(rest.prepend (a:=461) (n:=154) piece3334_0_461
(rest.prepend (a:=615) (n:=154) piece3334_0_615
piece3334_0_769)))))) (by decide +kernel))
private theorem piece3335_0_0 : part store 3335 0 0 140 = true := by decide +kernel
private theorem piece3335_0_140 : part store 3335 0 140 141 = true := by decide +kernel
private theorem piece3335_0_281 : part store 3335 0 281 141 = true := by decide +kernel
private theorem piece3335_0_422 : part store 3335 0 422 141 = true := by decide +kernel
private theorem piece3335_0_563 : rest store 3335 0 563 = true := by decide +kernel
private theorem frame3335 : portion store 3335 1 := (portion.one (i:=3335) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece3335_0_0
(rest.prepend (a:=140) (n:=141) piece3335_0_140
(rest.prepend (a:=281) (n:=141) piece3335_0_281
(rest.prepend (a:=422) (n:=141) piece3335_0_422
piece3335_0_563))))) (by decide +kernel))
private theorem piece3336_0_0 : part store 3336 0 0 143 = true := by decide +kernel
private theorem piece3336_0_143 : part store 3336 0 143 143 = true := by decide +kernel
private theorem piece3336_0_286 : part store 3336 0 286 143 = true := by decide +kernel
private theorem piece3336_0_429 : part store 3336 0 429 143 = true := by decide +kernel
private theorem piece3336_0_572 : rest store 3336 0 572 = true := by decide +kernel
private theorem frame3336 : portion store 3336 1 := (portion.one (i:=3336) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece3336_0_0
(rest.prepend (a:=143) (n:=143) piece3336_0_143
(rest.prepend (a:=286) (n:=143) piece3336_0_286
(rest.prepend (a:=429) (n:=143) piece3336_0_429
piece3336_0_572))))) (by decide +kernel))
private theorem piece3337_0_0 : part store 3337 0 0 109 = true := by decide +kernel
private theorem piece3337_0_109 : rest store 3337 0 109 = true := by decide +kernel
private theorem frame3337 : portion store 3337 1 := (portion.one (i:=3337) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=109) piece3337_0_0
piece3337_0_109)) (by decide +kernel))
private theorem piece3338_0_0 : part store 3338 0 0 143 = true := by decide +kernel
private theorem piece3338_0_143 : part store 3338 0 143 143 = true := by decide +kernel
private theorem piece3338_0_286 : part store 3338 0 286 143 = true := by decide +kernel
private theorem piece3338_0_429 : part store 3338 0 429 143 = true := by decide +kernel
private theorem piece3338_0_572 : rest store 3338 0 572 = true := by decide +kernel
private theorem frame3338 : portion store 3338 1 := (portion.one (i:=3338) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece3338_0_0
(rest.prepend (a:=143) (n:=143) piece3338_0_143
(rest.prepend (a:=286) (n:=143) piece3338_0_286
(rest.prepend (a:=429) (n:=143) piece3338_0_429
piece3338_0_572))))) (by decide +kernel))
private theorem frame3339 : portion store 3339 1 := (portion.one (i:=3339) (n:=1) (tailChecks.one (show rest store 3339 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3340 : portion store 3340 1 := (portion.one (i:=3340) (n:=1) (tailChecks.one (show rest store 3340 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3341 : portion store 3341 1 := (portion.one (i:=3341) (n:=1) (tailChecks.one (show rest store 3341 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3342 : portion store 3342 1 := (portion.one (i:=3342) (n:=1) (tailChecks.one (show rest store 3342 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3343 : portion store 3343 1 := (portion.one (i:=3343) (n:=1) (tailChecks.one (show rest store 3343 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3344 : portion store 3344 1 := (portion.one (i:=3344) (n:=1) (tailChecks.one (show rest store 3344 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3345_0_0 : part store 3345 0 0 154 = true := by decide +kernel
private theorem piece3345_0_154 : part store 3345 0 154 154 = true := by decide +kernel
private theorem piece3345_0_308 : part store 3345 0 308 155 = true := by decide +kernel
private theorem piece3345_0_463 : part store 3345 0 463 154 = true := by decide +kernel
private theorem piece3345_0_617 : rest store 3345 0 617 = true := by decide +kernel
private theorem frame3345 : portion store 3345 1 := (portion.one (i:=3345) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece3345_0_0
(rest.prepend (a:=154) (n:=154) piece3345_0_154
(rest.prepend (a:=308) (n:=155) piece3345_0_308
(rest.prepend (a:=463) (n:=154) piece3345_0_463
piece3345_0_617))))) (by decide +kernel))
private theorem piece3346_0_0 : part store 3346 0 0 148 = true := by decide +kernel
private theorem piece3346_0_148 : part store 3346 0 148 148 = true := by decide +kernel
private theorem piece3346_0_296 : part store 3346 0 296 148 = true := by decide +kernel
private theorem piece3346_0_444 : rest store 3346 0 444 = true := by decide +kernel
private theorem frame3346 : portion store 3346 1 := (portion.one (i:=3346) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=148) piece3346_0_0
(rest.prepend (a:=148) (n:=148) piece3346_0_148
(rest.prepend (a:=296) (n:=148) piece3346_0_296
piece3346_0_444)))) (by decide +kernel))
private theorem piece3347_0_0 : part store 3347 0 0 147 = true := by decide +kernel
private theorem piece3347_0_147 : part store 3347 0 147 148 = true := by decide +kernel
private theorem piece3347_0_295 : part store 3347 0 295 147 = true := by decide +kernel
private theorem piece3347_0_442 : part store 3347 0 442 148 = true := by decide +kernel
private theorem piece3347_0_590 : part store 3347 0 590 147 = true := by decide +kernel
private theorem piece3347_0_737 : rest store 3347 0 737 = true := by decide +kernel
private theorem frame3347 : portion store 3347 1 := (portion.one (i:=3347) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=147) piece3347_0_0
(rest.prepend (a:=147) (n:=148) piece3347_0_147
(rest.prepend (a:=295) (n:=147) piece3347_0_295
(rest.prepend (a:=442) (n:=148) piece3347_0_442
(rest.prepend (a:=590) (n:=147) piece3347_0_590
piece3347_0_737)))))) (by decide +kernel))
private theorem frame3348 : portion store 3348 1 := (portion.one (i:=3348) (n:=1) (tailChecks.one (show rest store 3348 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3349 : portion store 3349 1 := (portion.one (i:=3349) (n:=1) (tailChecks.one (show rest store 3349 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3350_0_0 : part store 3350 0 0 147 = true := by decide +kernel
private theorem piece3350_0_147 : part store 3350 0 147 148 = true := by decide +kernel
private theorem piece3350_0_295 : part store 3350 0 295 147 = true := by decide +kernel
private theorem piece3350_0_442 : part store 3350 0 442 148 = true := by decide +kernel
private theorem piece3350_0_590 : part store 3350 0 590 147 = true := by decide +kernel
private theorem piece3350_0_737 : rest store 3350 0 737 = true := by decide +kernel
private theorem frame3350 : portion store 3350 1 := (portion.one (i:=3350) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=147) piece3350_0_0
(rest.prepend (a:=147) (n:=148) piece3350_0_147
(rest.prepend (a:=295) (n:=147) piece3350_0_295
(rest.prepend (a:=442) (n:=148) piece3350_0_442
(rest.prepend (a:=590) (n:=147) piece3350_0_590
piece3350_0_737)))))) (by decide +kernel))
private theorem frame3351 : portion store 3351 1 := (portion.one (i:=3351) (n:=1) (tailChecks.one (show rest store 3351 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3352 : portion store 3352 1 := (portion.one (i:=3352) (n:=1) (tailChecks.one (show rest store 3352 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3353 : portion store 3353 1 := (portion.one (i:=3353) (n:=1) (tailChecks.one (show rest store 3353 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3354 : portion store 3354 1 := (portion.one (i:=3354) (n:=1) (tailChecks.one (show rest store 3354 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3355_0_0 : part store 3355 0 0 155 = true := by decide +kernel
private theorem piece3355_0_155 : part store 3355 0 155 156 = true := by decide +kernel
private theorem piece3355_0_311 : part store 3355 0 311 155 = true := by decide +kernel
private theorem piece3355_0_466 : part store 3355 0 466 156 = true := by decide +kernel
private theorem piece3355_0_622 : rest store 3355 0 622 = true := by decide +kernel
private theorem frame3355 : portion store 3355 1 := (portion.one (i:=3355) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=155) piece3355_0_0
(rest.prepend (a:=155) (n:=156) piece3355_0_155
(rest.prepend (a:=311) (n:=155) piece3355_0_311
(rest.prepend (a:=466) (n:=156) piece3355_0_466
piece3355_0_622))))) (by decide +kernel))
private theorem frame3356 : portion store 3356 1 := (portion.one (i:=3356) (n:=1) (tailChecks.one (show rest store 3356 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3357 : portion store 3357 1 := (portion.one (i:=3357) (n:=1) (tailChecks.one (show rest store 3357 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3358 : portion store 3358 1 := (portion.one (i:=3358) (n:=1) (tailChecks.one (show rest store 3358 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3359 : portion store 3359 1 := (portion.one (i:=3359) (n:=1) (tailChecks.one (show rest store 3359 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3360 : portion store 3360 1 := (portion.one (i:=3360) (n:=1) (tailChecks.one (show rest store 3360 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3361 : portion store 3361 1 := (portion.one (i:=3361) (n:=1) (tailChecks.one (show rest store 3361 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3362 : portion store 3362 1 := (portion.one (i:=3362) (n:=1) (tailChecks.one (show rest store 3362 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3363 : portion store 3363 1 := (portion.one (i:=3363) (n:=1) (tailChecks.one (show rest store 3363 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3364 : portion store 3364 1 := (portion.one (i:=3364) (n:=1) (tailChecks.one (show rest store 3364 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3365 : portion store 3365 1 := (portion.one (i:=3365) (n:=1) (tailChecks.one (show rest store 3365 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3366 : portion store 3366 1 := (portion.one (i:=3366) (n:=1) (tailChecks.one (show rest store 3366 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3367 : portion store 3367 1 := (portion.one (i:=3367) (n:=1) (tailChecks.one (show rest store 3367 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3368 : portion store 3368 1 := (portion.one (i:=3368) (n:=1) (tailChecks.one (show rest store 3368 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3369 : portion store 3369 1 := (portion.one (i:=3369) (n:=1) (tailChecks.one (show rest store 3369 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3370 : portion store 3370 1 := (portion.one (i:=3370) (n:=1) (tailChecks.one (show rest store 3370 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3371 : portion store 3371 1 := (portion.one (i:=3371) (n:=1) (tailChecks.one (show rest store 3371 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3372 : portion store 3372 1 := (portion.one (i:=3372) (n:=1) (tailChecks.one (show rest store 3372 0 0 = true from by decide +kernel)) (by decide +kernel))
theorem part65 : portion store 3259 114 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame3259
(portion.join
frame3260
frame3261))
(portion.join
(portion.join
frame3262
frame3263)
(portion.join
frame3264
frame3265)))
(portion.join
(portion.join
frame3266
(portion.join
frame3267
frame3268))
(portion.join
(portion.join
frame3269
frame3270)
(portion.join
frame3271
frame3272))))
(portion.join
(portion.join
(portion.join
frame3273
(portion.join
frame3274
frame3275))
(portion.join
(portion.join
frame3276
frame3277)
(portion.join
frame3278
frame3279)))
(portion.join
(portion.join
frame3280
(portion.join
frame3281
frame3282))
(portion.join
(portion.join
frame3283
frame3284)
(portion.join
frame3285
frame3286)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame3287
(portion.join
frame3288
frame3289))
(portion.join
(portion.join
frame3290
frame3291)
(portion.join
frame3292
frame3293)))
(portion.join
(portion.join
frame3294
(portion.join
frame3295
frame3296))
(portion.join
(portion.join
frame3297
frame3298)
(portion.join
frame3299
frame3300))))
(portion.join
(portion.join
(portion.join
frame3301
(portion.join
frame3302
frame3303))
(portion.join
(portion.join
frame3304
frame3305)
(portion.join
frame3306
frame3307)))
(portion.join
(portion.join
(portion.join
frame3308
frame3309)
(portion.join
frame3310
frame3311))
(portion.join
(portion.join
frame3312
frame3313)
(portion.join
frame3314
frame3315))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame3316
(portion.join
frame3317
frame3318))
(portion.join
(portion.join
frame3319
frame3320)
(portion.join
frame3321
frame3322)))
(portion.join
(portion.join
frame3323
(portion.join
frame3324
frame3325))
(portion.join
(portion.join
frame3326
frame3327)
(portion.join
frame3328
frame3329))))
(portion.join
(portion.join
(portion.join
frame3330
(portion.join
frame3331
frame3332))
(portion.join
(portion.join
frame3333
frame3334)
(portion.join
frame3335
frame3336)))
(portion.join
(portion.join
frame3337
(portion.join
frame3338
frame3339))
(portion.join
(portion.join
frame3340
frame3341)
(portion.join
frame3342
frame3343)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame3344
(portion.join
frame3345
frame3346))
(portion.join
(portion.join
frame3347
frame3348)
(portion.join
frame3349
frame3350)))
(portion.join
(portion.join
frame3351
(portion.join
frame3352
frame3353))
(portion.join
(portion.join
frame3354
frame3355)
(portion.join
frame3356
frame3357))))
(portion.join
(portion.join
(portion.join
frame3358
(portion.join
frame3359
frame3360))
(portion.join
(portion.join
frame3361
frame3362)
(portion.join
frame3363
frame3364)))
(portion.join
(portion.join
(portion.join
frame3365
frame3366)
(portion.join
frame3367
frame3368))
(portion.join
(portion.join
frame3369
frame3370)
(portion.join
frame3371
frame3372)))))))
end SquareFreeLists.QueryBatch
