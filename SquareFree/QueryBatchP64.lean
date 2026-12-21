module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece3197_0_0 : part store 3197 0 0 147 = true := by decide +kernel
private theorem piece3197_0_147 : part store 3197 0 147 148 = true := by decide +kernel
private theorem piece3197_0_295 : part store 3197 0 295 147 = true := by decide +kernel
private theorem piece3197_0_442 : part store 3197 0 442 148 = true := by decide +kernel
private theorem piece3197_0_590 : part store 3197 0 590 147 = true := by decide +kernel
private theorem piece3197_0_737 : rest store 3197 0 737 = true := by decide +kernel
private theorem frame3197 : portion store 3197 1 := (portion.one (i:=3197) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=147) piece3197_0_0
(rest.prepend (a:=147) (n:=148) piece3197_0_147
(rest.prepend (a:=295) (n:=147) piece3197_0_295
(rest.prepend (a:=442) (n:=148) piece3197_0_442
(rest.prepend (a:=590) (n:=147) piece3197_0_590
piece3197_0_737)))))) (by decide +kernel))
private theorem piece3198_0_0 : part store 3198 0 0 147 = true := by decide +kernel
private theorem piece3198_0_147 : part store 3198 0 147 148 = true := by decide +kernel
private theorem piece3198_0_295 : part store 3198 0 295 147 = true := by decide +kernel
private theorem piece3198_0_442 : part store 3198 0 442 148 = true := by decide +kernel
private theorem piece3198_0_590 : part store 3198 0 590 147 = true := by decide +kernel
private theorem piece3198_0_737 : rest store 3198 0 737 = true := by decide +kernel
private theorem frame3198 : portion store 3198 1 := (portion.one (i:=3198) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=147) piece3198_0_0
(rest.prepend (a:=147) (n:=148) piece3198_0_147
(rest.prepend (a:=295) (n:=147) piece3198_0_295
(rest.prepend (a:=442) (n:=148) piece3198_0_442
(rest.prepend (a:=590) (n:=147) piece3198_0_590
piece3198_0_737)))))) (by decide +kernel))
private theorem piece3199_0_0 : part store 3199 0 0 159 = true := by decide +kernel
private theorem piece3199_0_159 : part store 3199 0 159 160 = true := by decide +kernel
private theorem piece3199_0_319 : part store 3199 0 319 160 = true := by decide +kernel
private theorem piece3199_0_479 : rest store 3199 0 479 = true := by decide +kernel
private theorem frame3199 : portion store 3199 1 := (portion.one (i:=3199) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=159) piece3199_0_0
(rest.prepend (a:=159) (n:=160) piece3199_0_159
(rest.prepend (a:=319) (n:=160) piece3199_0_319
piece3199_0_479)))) (by decide +kernel))
private theorem piece3200_0_0 : part store 3200 0 0 148 = true := by decide +kernel
private theorem piece3200_0_148 : part store 3200 0 148 148 = true := by decide +kernel
private theorem piece3200_0_296 : part store 3200 0 296 148 = true := by decide +kernel
private theorem piece3200_0_444 : part store 3200 0 444 148 = true := by decide +kernel
private theorem piece3200_0_592 : part store 3200 0 592 148 = true := by decide +kernel
private theorem piece3200_0_740 : rest store 3200 0 740 = true := by decide +kernel
private theorem frame3200 : portion store 3200 1 := (portion.one (i:=3200) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=148) piece3200_0_0
(rest.prepend (a:=148) (n:=148) piece3200_0_148
(rest.prepend (a:=296) (n:=148) piece3200_0_296
(rest.prepend (a:=444) (n:=148) piece3200_0_444
(rest.prepend (a:=592) (n:=148) piece3200_0_592
piece3200_0_740)))))) (by decide +kernel))
private theorem frame3201 : portion store 3201 1 := (portion.one (i:=3201) (n:=1) (tailChecks.one (show rest store 3201 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3202 : portion store 3202 1 := (portion.one (i:=3202) (n:=1) (tailChecks.one (show rest store 3202 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3203_0_0 : part store 3203 0 0 148 = true := by decide +kernel
private theorem piece3203_0_148 : part store 3203 0 148 148 = true := by decide +kernel
private theorem piece3203_0_296 : part store 3203 0 296 148 = true := by decide +kernel
private theorem piece3203_0_444 : part store 3203 0 444 148 = true := by decide +kernel
private theorem piece3203_0_592 : part store 3203 0 592 148 = true := by decide +kernel
private theorem piece3203_0_740 : rest store 3203 0 740 = true := by decide +kernel
private theorem frame3203 : portion store 3203 1 := (portion.one (i:=3203) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=148) piece3203_0_0
(rest.prepend (a:=148) (n:=148) piece3203_0_148
(rest.prepend (a:=296) (n:=148) piece3203_0_296
(rest.prepend (a:=444) (n:=148) piece3203_0_444
(rest.prepend (a:=592) (n:=148) piece3203_0_592
piece3203_0_740)))))) (by decide +kernel))
private theorem frame3204 : portion store 3204 1 := (portion.one (i:=3204) (n:=1) (tailChecks.one (show rest store 3204 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3205 : portion store 3205 1 := (portion.one (i:=3205) (n:=1) (tailChecks.one (show rest store 3205 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3206_0_0 : part store 3206 0 0 141 = true := by decide +kernel
private theorem piece3206_0_141 : part store 3206 0 141 141 = true := by decide +kernel
private theorem piece3206_0_282 : part store 3206 0 282 141 = true := by decide +kernel
private theorem piece3206_0_423 : part store 3206 0 423 141 = true := by decide +kernel
private theorem piece3206_0_564 : part store 3206 0 564 141 = true := by decide +kernel
private theorem piece3206_0_705 : part store 3206 0 705 141 = true := by decide +kernel
private theorem piece3206_0_846 : part store 3206 0 846 141 = true := by decide +kernel
private theorem piece3206_0_987 : rest store 3206 0 987 = true := by decide +kernel
private theorem frame3206 : portion store 3206 1 := (portion.one (i:=3206) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece3206_0_0
(rest.prepend (a:=141) (n:=141) piece3206_0_141
(rest.prepend (a:=282) (n:=141) piece3206_0_282
(rest.prepend (a:=423) (n:=141) piece3206_0_423
(rest.prepend (a:=564) (n:=141) piece3206_0_564
(rest.prepend (a:=705) (n:=141) piece3206_0_705
(rest.prepend (a:=846) (n:=141) piece3206_0_846
piece3206_0_987)))))))) (by decide +kernel))
private theorem piece3207_0_0 : part store 3207 0 0 151 = true := by decide +kernel
private theorem piece3207_0_151 : part store 3207 0 151 151 = true := by decide +kernel
private theorem piece3207_0_302 : part store 3207 0 302 151 = true := by decide +kernel
private theorem piece3207_0_453 : part store 3207 0 453 151 = true := by decide +kernel
private theorem piece3207_0_604 : part store 3207 0 604 151 = true := by decide +kernel
private theorem piece3207_0_755 : rest store 3207 0 755 = true := by decide +kernel
private theorem frame3207 : portion store 3207 1 := (portion.one (i:=3207) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece3207_0_0
(rest.prepend (a:=151) (n:=151) piece3207_0_151
(rest.prepend (a:=302) (n:=151) piece3207_0_302
(rest.prepend (a:=453) (n:=151) piece3207_0_453
(rest.prepend (a:=604) (n:=151) piece3207_0_604
piece3207_0_755)))))) (by decide +kernel))
private theorem piece3208_0_0 : part store 3208 0 0 158 = true := by decide +kernel
private theorem piece3208_0_158 : part store 3208 0 158 158 = true := by decide +kernel
private theorem piece3208_0_316 : part store 3208 0 316 158 = true := by decide +kernel
private theorem piece3208_0_474 : rest store 3208 0 474 = true := by decide +kernel
private theorem frame3208 : portion store 3208 1 := (portion.one (i:=3208) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=158) piece3208_0_0
(rest.prepend (a:=158) (n:=158) piece3208_0_158
(rest.prepend (a:=316) (n:=158) piece3208_0_316
piece3208_0_474)))) (by decide +kernel))
private theorem frame3209 : portion store 3209 1 := (portion.one (i:=3209) (n:=1) (tailChecks.one (show rest store 3209 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3210_0_0 : part store 3210 0 0 153 = true := by decide +kernel
private theorem piece3210_0_153 : part store 3210 0 153 154 = true := by decide +kernel
private theorem piece3210_0_307 : part store 3210 0 307 154 = true := by decide +kernel
private theorem piece3210_0_461 : part store 3210 0 461 153 = true := by decide +kernel
private theorem piece3210_0_614 : part store 3210 0 614 154 = true := by decide +kernel
private theorem piece3210_0_768 : rest store 3210 0 768 = true := by decide +kernel
private theorem frame3210 : portion store 3210 1 := (portion.one (i:=3210) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=153) piece3210_0_0
(rest.prepend (a:=153) (n:=154) piece3210_0_153
(rest.prepend (a:=307) (n:=154) piece3210_0_307
(rest.prepend (a:=461) (n:=153) piece3210_0_461
(rest.prepend (a:=614) (n:=154) piece3210_0_614
piece3210_0_768)))))) (by decide +kernel))
private theorem piece3211_0_0 : part store 3211 0 0 153 = true := by decide +kernel
private theorem piece3211_0_153 : part store 3211 0 153 154 = true := by decide +kernel
private theorem piece3211_0_307 : part store 3211 0 307 154 = true := by decide +kernel
private theorem piece3211_0_461 : part store 3211 0 461 153 = true := by decide +kernel
private theorem piece3211_0_614 : part store 3211 0 614 154 = true := by decide +kernel
private theorem piece3211_0_768 : rest store 3211 0 768 = true := by decide +kernel
private theorem frame3211 : portion store 3211 1 := (portion.one (i:=3211) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=153) piece3211_0_0
(rest.prepend (a:=153) (n:=154) piece3211_0_153
(rest.prepend (a:=307) (n:=154) piece3211_0_307
(rest.prepend (a:=461) (n:=153) piece3211_0_461
(rest.prepend (a:=614) (n:=154) piece3211_0_614
piece3211_0_768)))))) (by decide +kernel))
private theorem piece3212_0_0 : part store 3212 0 0 153 = true := by decide +kernel
private theorem piece3212_0_153 : part store 3212 0 153 154 = true := by decide +kernel
private theorem piece3212_0_307 : part store 3212 0 307 154 = true := by decide +kernel
private theorem piece3212_0_461 : part store 3212 0 461 153 = true := by decide +kernel
private theorem piece3212_0_614 : part store 3212 0 614 154 = true := by decide +kernel
private theorem piece3212_0_768 : rest store 3212 0 768 = true := by decide +kernel
private theorem frame3212 : portion store 3212 1 := (portion.one (i:=3212) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=153) piece3212_0_0
(rest.prepend (a:=153) (n:=154) piece3212_0_153
(rest.prepend (a:=307) (n:=154) piece3212_0_307
(rest.prepend (a:=461) (n:=153) piece3212_0_461
(rest.prepend (a:=614) (n:=154) piece3212_0_614
piece3212_0_768)))))) (by decide +kernel))
private theorem piece3213_0_0 : part store 3213 0 0 153 = true := by decide +kernel
private theorem piece3213_0_153 : part store 3213 0 153 154 = true := by decide +kernel
private theorem piece3213_0_307 : part store 3213 0 307 154 = true := by decide +kernel
private theorem piece3213_0_461 : part store 3213 0 461 153 = true := by decide +kernel
private theorem piece3213_0_614 : part store 3213 0 614 154 = true := by decide +kernel
private theorem piece3213_0_768 : rest store 3213 0 768 = true := by decide +kernel
private theorem frame3213 : portion store 3213 1 := (portion.one (i:=3213) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=153) piece3213_0_0
(rest.prepend (a:=153) (n:=154) piece3213_0_153
(rest.prepend (a:=307) (n:=154) piece3213_0_307
(rest.prepend (a:=461) (n:=153) piece3213_0_461
(rest.prepend (a:=614) (n:=154) piece3213_0_614
piece3213_0_768)))))) (by decide +kernel))
private theorem piece3214_0_0 : part store 3214 0 0 153 = true := by decide +kernel
private theorem piece3214_0_153 : part store 3214 0 153 154 = true := by decide +kernel
private theorem piece3214_0_307 : part store 3214 0 307 154 = true := by decide +kernel
private theorem piece3214_0_461 : part store 3214 0 461 153 = true := by decide +kernel
private theorem piece3214_0_614 : part store 3214 0 614 154 = true := by decide +kernel
private theorem piece3214_0_768 : rest store 3214 0 768 = true := by decide +kernel
private theorem frame3214 : portion store 3214 1 := (portion.one (i:=3214) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=153) piece3214_0_0
(rest.prepend (a:=153) (n:=154) piece3214_0_153
(rest.prepend (a:=307) (n:=154) piece3214_0_307
(rest.prepend (a:=461) (n:=153) piece3214_0_461
(rest.prepend (a:=614) (n:=154) piece3214_0_614
piece3214_0_768)))))) (by decide +kernel))
private theorem piece3215_0_0 : part store 3215 0 0 140 = true := by decide +kernel
private theorem piece3215_0_140 : part store 3215 0 140 141 = true := by decide +kernel
private theorem piece3215_0_281 : part store 3215 0 281 140 = true := by decide +kernel
private theorem piece3215_0_421 : part store 3215 0 421 141 = true := by decide +kernel
private theorem piece3215_0_562 : rest store 3215 0 562 = true := by decide +kernel
private theorem frame3215 : portion store 3215 1 := (portion.one (i:=3215) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece3215_0_0
(rest.prepend (a:=140) (n:=141) piece3215_0_140
(rest.prepend (a:=281) (n:=140) piece3215_0_281
(rest.prepend (a:=421) (n:=141) piece3215_0_421
piece3215_0_562))))) (by decide +kernel))
private theorem frame3216 : portion store 3216 1 := (portion.one (i:=3216) (n:=1) (tailChecks.one (show rest store 3216 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3217 : portion store 3217 1 := (portion.one (i:=3217) (n:=1) (tailChecks.one (show rest store 3217 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3218 : portion store 3218 1 := (portion.one (i:=3218) (n:=1) (tailChecks.one (show rest store 3218 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3219 : portion store 3219 1 := (portion.one (i:=3219) (n:=1) (tailChecks.one (show rest store 3219 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3220_0_0 : part store 3220 0 0 142 = true := by decide +kernel
private theorem piece3220_0_142 : part store 3220 0 142 143 = true := by decide +kernel
private theorem piece3220_0_285 : part store 3220 0 285 142 = true := by decide +kernel
private theorem piece3220_0_427 : part store 3220 0 427 143 = true := by decide +kernel
private theorem piece3220_0_570 : rest store 3220 0 570 = true := by decide +kernel
private theorem frame3220 : portion store 3220 1 := (portion.one (i:=3220) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece3220_0_0
(rest.prepend (a:=142) (n:=143) piece3220_0_142
(rest.prepend (a:=285) (n:=142) piece3220_0_285
(rest.prepend (a:=427) (n:=143) piece3220_0_427
piece3220_0_570))))) (by decide +kernel))
private theorem piece3221_0_0 : part store 3221 0 0 111 = true := by decide +kernel
private theorem piece3221_0_111 : rest store 3221 0 111 = true := by decide +kernel
private theorem frame3221 : portion store 3221 1 := (portion.one (i:=3221) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=111) piece3221_0_0
piece3221_0_111)) (by decide +kernel))
private theorem piece3222_0_0 : part store 3222 0 0 142 = true := by decide +kernel
private theorem piece3222_0_142 : part store 3222 0 142 143 = true := by decide +kernel
private theorem piece3222_0_285 : part store 3222 0 285 142 = true := by decide +kernel
private theorem piece3222_0_427 : part store 3222 0 427 143 = true := by decide +kernel
private theorem piece3222_0_570 : rest store 3222 0 570 = true := by decide +kernel
private theorem frame3222 : portion store 3222 1 := (portion.one (i:=3222) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece3222_0_0
(rest.prepend (a:=142) (n:=143) piece3222_0_142
(rest.prepend (a:=285) (n:=142) piece3222_0_285
(rest.prepend (a:=427) (n:=143) piece3222_0_427
piece3222_0_570))))) (by decide +kernel))
private theorem frame3223 : portion store 3223 1 := (portion.one (i:=3223) (n:=1) (tailChecks.one (show rest store 3223 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3224_0_0 : part store 3224 0 0 151 = true := by decide +kernel
private theorem piece3224_0_151 : part store 3224 0 151 151 = true := by decide +kernel
private theorem piece3224_0_302 : part store 3224 0 302 151 = true := by decide +kernel
private theorem piece3224_0_453 : part store 3224 0 453 151 = true := by decide +kernel
private theorem piece3224_0_604 : part store 3224 0 604 151 = true := by decide +kernel
private theorem piece3224_0_755 : rest store 3224 0 755 = true := by decide +kernel
private theorem frame3224 : portion store 3224 1 := (portion.one (i:=3224) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece3224_0_0
(rest.prepend (a:=151) (n:=151) piece3224_0_151
(rest.prepend (a:=302) (n:=151) piece3224_0_302
(rest.prepend (a:=453) (n:=151) piece3224_0_453
(rest.prepend (a:=604) (n:=151) piece3224_0_604
piece3224_0_755)))))) (by decide +kernel))
private theorem piece3225_0_0 : part store 3225 0 0 141 = true := by decide +kernel
private theorem piece3225_0_141 : part store 3225 0 141 141 = true := by decide +kernel
private theorem piece3225_0_282 : part store 3225 0 282 141 = true := by decide +kernel
private theorem piece3225_0_423 : part store 3225 0 423 141 = true := by decide +kernel
private theorem piece3225_0_564 : part store 3225 0 564 141 = true := by decide +kernel
private theorem piece3225_0_705 : part store 3225 0 705 141 = true := by decide +kernel
private theorem piece3225_0_846 : part store 3225 0 846 141 = true := by decide +kernel
private theorem piece3225_0_987 : rest store 3225 0 987 = true := by decide +kernel
private theorem frame3225 : portion store 3225 1 := (portion.one (i:=3225) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece3225_0_0
(rest.prepend (a:=141) (n:=141) piece3225_0_141
(rest.prepend (a:=282) (n:=141) piece3225_0_282
(rest.prepend (a:=423) (n:=141) piece3225_0_423
(rest.prepend (a:=564) (n:=141) piece3225_0_564
(rest.prepend (a:=705) (n:=141) piece3225_0_705
(rest.prepend (a:=846) (n:=141) piece3225_0_846
piece3225_0_987)))))))) (by decide +kernel))
private theorem piece3226_0_0 : part store 3226 0 0 151 = true := by decide +kernel
private theorem piece3226_0_151 : part store 3226 0 151 151 = true := by decide +kernel
private theorem piece3226_0_302 : part store 3226 0 302 151 = true := by decide +kernel
private theorem piece3226_0_453 : part store 3226 0 453 151 = true := by decide +kernel
private theorem piece3226_0_604 : part store 3226 0 604 151 = true := by decide +kernel
private theorem piece3226_0_755 : rest store 3226 0 755 = true := by decide +kernel
private theorem frame3226 : portion store 3226 1 := (portion.one (i:=3226) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece3226_0_0
(rest.prepend (a:=151) (n:=151) piece3226_0_151
(rest.prepend (a:=302) (n:=151) piece3226_0_302
(rest.prepend (a:=453) (n:=151) piece3226_0_453
(rest.prepend (a:=604) (n:=151) piece3226_0_604
piece3226_0_755)))))) (by decide +kernel))
private theorem piece3227_0_0 : part store 3227 0 0 131 = true := by decide +kernel
private theorem piece3227_0_131 : part store 3227 0 131 131 = true := by decide +kernel
private theorem piece3227_0_262 : part store 3227 0 262 131 = true := by decide +kernel
private theorem piece3227_0_393 : part store 3227 0 393 131 = true := by decide +kernel
private theorem piece3227_0_524 : rest store 3227 0 524 = true := by decide +kernel
private theorem frame3227 : portion store 3227 1 := (portion.one (i:=3227) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=131) piece3227_0_0
(rest.prepend (a:=131) (n:=131) piece3227_0_131
(rest.prepend (a:=262) (n:=131) piece3227_0_262
(rest.prepend (a:=393) (n:=131) piece3227_0_393
piece3227_0_524))))) (by decide +kernel))
private theorem frame3228 : portion store 3228 1 := (portion.one (i:=3228) (n:=1) (tailChecks.one (show rest store 3228 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3229 : portion store 3229 1 := (portion.one (i:=3229) (n:=1) (tailChecks.one (show rest store 3229 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3230 : portion store 3230 1 := (portion.one (i:=3230) (n:=1) (tailChecks.one (show rest store 3230 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3231 : portion store 3231 1 := (portion.one (i:=3231) (n:=1) (tailChecks.one (show rest store 3231 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3232_0_0 : part store 3232 0 0 151 = true := by decide +kernel
private theorem piece3232_0_151 : part store 3232 0 151 151 = true := by decide +kernel
private theorem piece3232_0_302 : part store 3232 0 302 151 = true := by decide +kernel
private theorem piece3232_0_453 : part store 3232 0 453 151 = true := by decide +kernel
private theorem piece3232_0_604 : part store 3232 0 604 151 = true := by decide +kernel
private theorem piece3232_0_755 : rest store 3232 0 755 = true := by decide +kernel
private theorem frame3232 : portion store 3232 1 := (portion.one (i:=3232) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece3232_0_0
(rest.prepend (a:=151) (n:=151) piece3232_0_151
(rest.prepend (a:=302) (n:=151) piece3232_0_302
(rest.prepend (a:=453) (n:=151) piece3232_0_453
(rest.prepend (a:=604) (n:=151) piece3232_0_604
piece3232_0_755)))))) (by decide +kernel))
private theorem piece3233_0_0 : part store 3233 0 0 141 = true := by decide +kernel
private theorem piece3233_0_141 : part store 3233 0 141 141 = true := by decide +kernel
private theorem piece3233_0_282 : part store 3233 0 282 141 = true := by decide +kernel
private theorem piece3233_0_423 : part store 3233 0 423 141 = true := by decide +kernel
private theorem piece3233_0_564 : part store 3233 0 564 141 = true := by decide +kernel
private theorem piece3233_0_705 : part store 3233 0 705 141 = true := by decide +kernel
private theorem piece3233_0_846 : part store 3233 0 846 141 = true := by decide +kernel
private theorem piece3233_0_987 : rest store 3233 0 987 = true := by decide +kernel
private theorem frame3233 : portion store 3233 1 := (portion.one (i:=3233) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece3233_0_0
(rest.prepend (a:=141) (n:=141) piece3233_0_141
(rest.prepend (a:=282) (n:=141) piece3233_0_282
(rest.prepend (a:=423) (n:=141) piece3233_0_423
(rest.prepend (a:=564) (n:=141) piece3233_0_564
(rest.prepend (a:=705) (n:=141) piece3233_0_705
(rest.prepend (a:=846) (n:=141) piece3233_0_846
piece3233_0_987)))))))) (by decide +kernel))
private theorem piece3234_0_0 : part store 3234 0 0 151 = true := by decide +kernel
private theorem piece3234_0_151 : part store 3234 0 151 151 = true := by decide +kernel
private theorem piece3234_0_302 : part store 3234 0 302 151 = true := by decide +kernel
private theorem piece3234_0_453 : part store 3234 0 453 151 = true := by decide +kernel
private theorem piece3234_0_604 : part store 3234 0 604 151 = true := by decide +kernel
private theorem piece3234_0_755 : rest store 3234 0 755 = true := by decide +kernel
private theorem frame3234 : portion store 3234 1 := (portion.one (i:=3234) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece3234_0_0
(rest.prepend (a:=151) (n:=151) piece3234_0_151
(rest.prepend (a:=302) (n:=151) piece3234_0_302
(rest.prepend (a:=453) (n:=151) piece3234_0_453
(rest.prepend (a:=604) (n:=151) piece3234_0_604
piece3234_0_755)))))) (by decide +kernel))
private theorem piece3235_0_0 : part store 3235 0 0 151 = true := by decide +kernel
private theorem piece3235_0_151 : part store 3235 0 151 151 = true := by decide +kernel
private theorem piece3235_0_302 : rest store 3235 0 302 = true := by decide +kernel
private theorem frame3235 : portion store 3235 1 := (portion.one (i:=3235) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece3235_0_0
(rest.prepend (a:=151) (n:=151) piece3235_0_151
piece3235_0_302))) (by decide +kernel))
private theorem piece3236_0_0 : part store 3236 0 0 80 = true := by decide +kernel
private theorem piece3236_0_80 : rest store 3236 0 80 = true := by decide +kernel
private theorem frame3236 : portion store 3236 1 := (portion.one (i:=3236) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=80) piece3236_0_0
piece3236_0_80)) (by decide +kernel))
private theorem frame3237 : portion store 3237 1 := (portion.one (i:=3237) (n:=1) (tailChecks.one (show rest store 3237 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3238 : portion store 3238 1 := (portion.one (i:=3238) (n:=1) (tailChecks.one (show rest store 3238 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3239_0_0 : part store 3239 0 0 151 = true := by decide +kernel
private theorem piece3239_0_151 : part store 3239 0 151 151 = true := by decide +kernel
private theorem piece3239_0_302 : part store 3239 0 302 151 = true := by decide +kernel
private theorem piece3239_0_453 : part store 3239 0 453 151 = true := by decide +kernel
private theorem piece3239_0_604 : part store 3239 0 604 151 = true := by decide +kernel
private theorem piece3239_0_755 : rest store 3239 0 755 = true := by decide +kernel
private theorem frame3239 : portion store 3239 1 := (portion.one (i:=3239) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece3239_0_0
(rest.prepend (a:=151) (n:=151) piece3239_0_151
(rest.prepend (a:=302) (n:=151) piece3239_0_302
(rest.prepend (a:=453) (n:=151) piece3239_0_453
(rest.prepend (a:=604) (n:=151) piece3239_0_604
piece3239_0_755)))))) (by decide +kernel))
private theorem piece3240_0_0 : part store 3240 0 0 141 = true := by decide +kernel
private theorem piece3240_0_141 : part store 3240 0 141 141 = true := by decide +kernel
private theorem piece3240_0_282 : part store 3240 0 282 141 = true := by decide +kernel
private theorem piece3240_0_423 : part store 3240 0 423 141 = true := by decide +kernel
private theorem piece3240_0_564 : part store 3240 0 564 141 = true := by decide +kernel
private theorem piece3240_0_705 : part store 3240 0 705 141 = true := by decide +kernel
private theorem piece3240_0_846 : part store 3240 0 846 141 = true := by decide +kernel
private theorem piece3240_0_987 : rest store 3240 0 987 = true := by decide +kernel
private theorem frame3240 : portion store 3240 1 := (portion.one (i:=3240) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece3240_0_0
(rest.prepend (a:=141) (n:=141) piece3240_0_141
(rest.prepend (a:=282) (n:=141) piece3240_0_282
(rest.prepend (a:=423) (n:=141) piece3240_0_423
(rest.prepend (a:=564) (n:=141) piece3240_0_564
(rest.prepend (a:=705) (n:=141) piece3240_0_705
(rest.prepend (a:=846) (n:=141) piece3240_0_846
piece3240_0_987)))))))) (by decide +kernel))
private theorem piece3241_0_0 : part store 3241 0 0 151 = true := by decide +kernel
private theorem piece3241_0_151 : part store 3241 0 151 151 = true := by decide +kernel
private theorem piece3241_0_302 : part store 3241 0 302 151 = true := by decide +kernel
private theorem piece3241_0_453 : part store 3241 0 453 151 = true := by decide +kernel
private theorem piece3241_0_604 : part store 3241 0 604 151 = true := by decide +kernel
private theorem piece3241_0_755 : rest store 3241 0 755 = true := by decide +kernel
private theorem frame3241 : portion store 3241 1 := (portion.one (i:=3241) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece3241_0_0
(rest.prepend (a:=151) (n:=151) piece3241_0_151
(rest.prepend (a:=302) (n:=151) piece3241_0_302
(rest.prepend (a:=453) (n:=151) piece3241_0_453
(rest.prepend (a:=604) (n:=151) piece3241_0_604
piece3241_0_755)))))) (by decide +kernel))
private theorem piece3242_0_0 : part store 3242 0 0 151 = true := by decide +kernel
private theorem piece3242_0_151 : part store 3242 0 151 151 = true := by decide +kernel
private theorem piece3242_0_302 : rest store 3242 0 302 = true := by decide +kernel
private theorem frame3242 : portion store 3242 1 := (portion.one (i:=3242) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece3242_0_0
(rest.prepend (a:=151) (n:=151) piece3242_0_151
piece3242_0_302))) (by decide +kernel))
private theorem piece3243_0_0 : part store 3243 0 0 80 = true := by decide +kernel
private theorem piece3243_0_80 : rest store 3243 0 80 = true := by decide +kernel
private theorem frame3243 : portion store 3243 1 := (portion.one (i:=3243) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=80) piece3243_0_0
piece3243_0_80)) (by decide +kernel))
private theorem frame3244 : portion store 3244 1 := (portion.one (i:=3244) (n:=1) (tailChecks.one (show rest store 3244 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3245 : portion store 3245 1 := (portion.one (i:=3245) (n:=1) (tailChecks.one (show rest store 3245 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3246_0_0 : part store 3246 0 0 144 = true := by decide +kernel
private theorem piece3246_0_144 : part store 3246 0 144 145 = true := by decide +kernel
private theorem piece3246_0_289 : part store 3246 0 289 144 = true := by decide +kernel
private theorem piece3246_0_433 : part store 3246 0 433 145 = true := by decide +kernel
private theorem piece3246_0_578 : part store 3246 0 578 145 = true := by decide +kernel
private theorem piece3246_0_723 : part store 3246 0 723 144 = true := by decide +kernel
private theorem piece3246_0_867 : part store 3246 0 867 145 = true := by decide +kernel
private theorem piece3246_0_1012 : rest store 3246 0 1012 = true := by decide +kernel
private theorem frame3246 : portion store 3246 1 := (portion.one (i:=3246) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece3246_0_0
(rest.prepend (a:=144) (n:=145) piece3246_0_144
(rest.prepend (a:=289) (n:=144) piece3246_0_289
(rest.prepend (a:=433) (n:=145) piece3246_0_433
(rest.prepend (a:=578) (n:=145) piece3246_0_578
(rest.prepend (a:=723) (n:=144) piece3246_0_723
(rest.prepend (a:=867) (n:=145) piece3246_0_867
piece3246_0_1012)))))))) (by decide +kernel))
private theorem piece3247_0_0 : part store 3247 0 0 155 = true := by decide +kernel
private theorem piece3247_0_155 : part store 3247 0 155 156 = true := by decide +kernel
private theorem piece3247_0_311 : part store 3247 0 311 156 = true := by decide +kernel
private theorem piece3247_0_467 : part store 3247 0 467 156 = true := by decide +kernel
private theorem piece3247_0_623 : part store 3247 0 623 156 = true := by decide +kernel
private theorem piece3247_0_779 : rest store 3247 0 779 = true := by decide +kernel
private theorem frame3247 : portion store 3247 1 := (portion.one (i:=3247) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=155) piece3247_0_0
(rest.prepend (a:=155) (n:=156) piece3247_0_155
(rest.prepend (a:=311) (n:=156) piece3247_0_311
(rest.prepend (a:=467) (n:=156) piece3247_0_467
(rest.prepend (a:=623) (n:=156) piece3247_0_623
piece3247_0_779)))))) (by decide +kernel))
private theorem piece3248_0_0 : part store 3248 0 0 154 = true := by decide +kernel
private theorem piece3248_0_154 : part store 3248 0 154 155 = true := by decide +kernel
private theorem piece3248_0_309 : part store 3248 0 309 155 = true := by decide +kernel
private theorem piece3248_0_464 : rest store 3248 0 464 = true := by decide +kernel
private theorem frame3248 : portion store 3248 1 := (portion.one (i:=3248) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece3248_0_0
(rest.prepend (a:=154) (n:=155) piece3248_0_154
(rest.prepend (a:=309) (n:=155) piece3248_0_309
piece3248_0_464)))) (by decide +kernel))
private theorem piece3249_0_0 : part store 3249 0 0 131 = true := by decide +kernel
private theorem piece3249_0_131 : part store 3249 0 131 132 = true := by decide +kernel
private theorem piece3249_0_263 : part store 3249 0 263 132 = true := by decide +kernel
private theorem piece3249_0_395 : part store 3249 0 395 132 = true := by decide +kernel
private theorem piece3249_0_527 : rest store 3249 0 527 = true := by decide +kernel
private theorem frame3249 : portion store 3249 1 := (portion.one (i:=3249) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=131) piece3249_0_0
(rest.prepend (a:=131) (n:=132) piece3249_0_131
(rest.prepend (a:=263) (n:=132) piece3249_0_263
(rest.prepend (a:=395) (n:=132) piece3249_0_395
piece3249_0_527))))) (by decide +kernel))
private theorem piece3250_0_0 : part store 3250 0 0 143 = true := by decide +kernel
private theorem piece3250_0_143 : part store 3250 0 143 143 = true := by decide +kernel
private theorem piece3250_0_286 : part store 3250 0 286 143 = true := by decide +kernel
private theorem piece3250_0_429 : part store 3250 0 429 143 = true := by decide +kernel
private theorem piece3250_0_572 : part store 3250 0 572 143 = true := by decide +kernel
private theorem piece3250_0_715 : part store 3250 0 715 143 = true := by decide +kernel
private theorem piece3250_0_858 : part store 3250 0 858 143 = true := by decide +kernel
private theorem piece3250_0_1001 : rest store 3250 0 1001 = true := by decide +kernel
private theorem frame3250 : portion store 3250 1 := (portion.one (i:=3250) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece3250_0_0
(rest.prepend (a:=143) (n:=143) piece3250_0_143
(rest.prepend (a:=286) (n:=143) piece3250_0_286
(rest.prepend (a:=429) (n:=143) piece3250_0_429
(rest.prepend (a:=572) (n:=143) piece3250_0_572
(rest.prepend (a:=715) (n:=143) piece3250_0_715
(rest.prepend (a:=858) (n:=143) piece3250_0_858
piece3250_0_1001)))))))) (by decide +kernel))
private theorem piece3251_0_0 : part store 3251 0 0 153 = true := by decide +kernel
private theorem piece3251_0_153 : part store 3251 0 153 154 = true := by decide +kernel
private theorem piece3251_0_307 : part store 3251 0 307 154 = true := by decide +kernel
private theorem piece3251_0_461 : part store 3251 0 461 154 = true := by decide +kernel
private theorem piece3251_0_615 : part store 3251 0 615 154 = true := by decide +kernel
private theorem piece3251_0_769 : rest store 3251 0 769 = true := by decide +kernel
private theorem frame3251 : portion store 3251 1 := (portion.one (i:=3251) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=153) piece3251_0_0
(rest.prepend (a:=153) (n:=154) piece3251_0_153
(rest.prepend (a:=307) (n:=154) piece3251_0_307
(rest.prepend (a:=461) (n:=154) piece3251_0_461
(rest.prepend (a:=615) (n:=154) piece3251_0_615
piece3251_0_769)))))) (by decide +kernel))
private theorem piece3252_0_0 : part store 3252 0 0 151 = true := by decide +kernel
private theorem piece3252_0_151 : part store 3252 0 151 151 = true := by decide +kernel
private theorem piece3252_0_302 : rest store 3252 0 302 = true := by decide +kernel
private theorem frame3252 : portion store 3252 1 := (portion.one (i:=3252) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece3252_0_0
(rest.prepend (a:=151) (n:=151) piece3252_0_151
piece3252_0_302))) (by decide +kernel))
private theorem frame3253 : portion store 3253 1 := (portion.one (i:=3253) (n:=1) (tailChecks.one (show rest store 3253 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3254 : portion store 3254 1 := (portion.one (i:=3254) (n:=1) (tailChecks.one (show rest store 3254 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3255_0_0 : part store 3255 0 0 155 = true := by decide +kernel
private theorem piece3255_0_155 : part store 3255 0 155 156 = true := by decide +kernel
private theorem piece3255_0_311 : part store 3255 0 311 156 = true := by decide +kernel
private theorem piece3255_0_467 : part store 3255 0 467 156 = true := by decide +kernel
private theorem piece3255_0_623 : part store 3255 0 623 156 = true := by decide +kernel
private theorem piece3255_0_779 : rest store 3255 0 779 = true := by decide +kernel
private theorem frame3255 : portion store 3255 1 := (portion.one (i:=3255) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=155) piece3255_0_0
(rest.prepend (a:=155) (n:=156) piece3255_0_155
(rest.prepend (a:=311) (n:=156) piece3255_0_311
(rest.prepend (a:=467) (n:=156) piece3255_0_467
(rest.prepend (a:=623) (n:=156) piece3255_0_623
piece3255_0_779)))))) (by decide +kernel))
private theorem piece3256_0_0 : part store 3256 0 0 131 = true := by decide +kernel
private theorem piece3256_0_131 : part store 3256 0 131 131 = true := by decide +kernel
private theorem piece3256_0_262 : part store 3256 0 262 131 = true := by decide +kernel
private theorem piece3256_0_393 : part store 3256 0 393 131 = true := by decide +kernel
private theorem piece3256_0_524 : rest store 3256 0 524 = true := by decide +kernel
private theorem frame3256 : portion store 3256 1 := (portion.one (i:=3256) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=131) piece3256_0_0
(rest.prepend (a:=131) (n:=131) piece3256_0_131
(rest.prepend (a:=262) (n:=131) piece3256_0_262
(rest.prepend (a:=393) (n:=131) piece3256_0_393
piece3256_0_524))))) (by decide +kernel))
private theorem frame3257 : portion store 3257 1 := (portion.one (i:=3257) (n:=1) (tailChecks.one (show rest store 3257 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3258_0_0 : part store 3258 0 0 155 = true := by decide +kernel
private theorem piece3258_0_155 : part store 3258 0 155 156 = true := by decide +kernel
private theorem piece3258_0_311 : part store 3258 0 311 156 = true := by decide +kernel
private theorem piece3258_0_467 : part store 3258 0 467 156 = true := by decide +kernel
private theorem piece3258_0_623 : part store 3258 0 623 156 = true := by decide +kernel
private theorem piece3258_0_779 : rest store 3258 0 779 = true := by decide +kernel
private theorem frame3258 : portion store 3258 1 := (portion.one (i:=3258) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=155) piece3258_0_0
(rest.prepend (a:=155) (n:=156) piece3258_0_155
(rest.prepend (a:=311) (n:=156) piece3258_0_311
(rest.prepend (a:=467) (n:=156) piece3258_0_467
(rest.prepend (a:=623) (n:=156) piece3258_0_623
piece3258_0_779)))))) (by decide +kernel))
theorem part64 : portion store 3197 62 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame3197
(portion.join
frame3198
frame3199))
(portion.join
(portion.join
frame3200
frame3201)
(portion.join
frame3202
frame3203)))
(portion.join
(portion.join
(portion.join
frame3204
frame3205)
(portion.join
frame3206
frame3207))
(portion.join
(portion.join
frame3208
frame3209)
(portion.join
frame3210
frame3211))))
(portion.join
(portion.join
(portion.join
(portion.join
frame3212
frame3213)
(portion.join
frame3214
frame3215))
(portion.join
(portion.join
frame3216
frame3217)
(portion.join
frame3218
frame3219)))
(portion.join
(portion.join
(portion.join
frame3220
frame3221)
(portion.join
frame3222
frame3223))
(portion.join
(portion.join
frame3224
frame3225)
(portion.join
frame3226
frame3227)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame3228
(portion.join
frame3229
frame3230))
(portion.join
(portion.join
frame3231
frame3232)
(portion.join
frame3233
frame3234)))
(portion.join
(portion.join
(portion.join
frame3235
frame3236)
(portion.join
frame3237
frame3238))
(portion.join
(portion.join
frame3239
frame3240)
(portion.join
frame3241
frame3242))))
(portion.join
(portion.join
(portion.join
(portion.join
frame3243
frame3244)
(portion.join
frame3245
frame3246))
(portion.join
(portion.join
frame3247
frame3248)
(portion.join
frame3249
frame3250)))
(portion.join
(portion.join
(portion.join
frame3251
frame3252)
(portion.join
frame3253
frame3254))
(portion.join
(portion.join
frame3255
frame3256)
(portion.join
frame3257
frame3258))))))
end SquareFreeLists.QueryBatch
