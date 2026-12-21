module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece3163_0_0 : part store 3163 0 0 143 = true := by decide +kernel
private theorem piece3163_0_143 : part store 3163 0 143 143 = true := by decide +kernel
private theorem piece3163_0_286 : part store 3163 0 286 143 = true := by decide +kernel
private theorem piece3163_0_429 : part store 3163 0 429 143 = true := by decide +kernel
private theorem piece3163_0_572 : rest store 3163 0 572 = true := by decide +kernel
private theorem piece3163_1_0 : part store 3163 1 0 143 = true := by decide +kernel
private theorem piece3163_1_143 : part store 3163 1 143 143 = true := by decide +kernel
private theorem piece3163_1_286 : part store 3163 1 286 143 = true := by decide +kernel
private theorem piece3163_1_429 : part store 3163 1 429 143 = true := by decide +kernel
private theorem piece3163_1_572 : rest store 3163 1 572 = true := by decide +kernel
private theorem frame3163 : portion store 3163 1 := (portion.one (i:=3163) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece3163_0_0
(rest.prepend (a:=143) (n:=143) piece3163_0_143
(rest.prepend (a:=286) (n:=143) piece3163_0_286
(rest.prepend (a:=429) (n:=143) piece3163_0_429
piece3163_0_572)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece3163_1_0
(rest.prepend (a:=143) (n:=143) piece3163_1_143
(rest.prepend (a:=286) (n:=143) piece3163_1_286
(rest.prepend (a:=429) (n:=143) piece3163_1_429
piece3163_1_572)))))) (by decide +kernel))
private theorem piece3164_0_0 : part store 3164 0 0 81 = true := by decide +kernel
private theorem piece3164_0_81 : rest store 3164 0 81 = true := by decide +kernel
private theorem piece3164_1_0 : part store 3164 1 0 81 = true := by decide +kernel
private theorem piece3164_1_81 : rest store 3164 1 81 = true := by decide +kernel
private theorem frame3164 : portion store 3164 1 := (portion.one (i:=3164) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=81) piece3164_0_0
piece3164_0_81))
(tailChecks.one (rest.prepend (a:=0) (n:=81) piece3164_1_0
piece3164_1_81))) (by decide +kernel))
private theorem piece3165_0_0 : rest store 3165 0 0 = true := by decide +kernel
private theorem piece3165_1_0 : rest store 3165 1 0 = true := by decide +kernel
private theorem frame3165 : portion store 3165 1 := (portion.one (i:=3165) (n:=2) (tailChecks.join
(tailChecks.one piece3165_0_0)
(tailChecks.one piece3165_1_0)) (by decide +kernel))
private theorem piece3166_0_0 : rest store 3166 0 0 = true := by decide +kernel
private theorem piece3166_1_0 : rest store 3166 1 0 = true := by decide +kernel
private theorem frame3166 : portion store 3166 1 := (portion.one (i:=3166) (n:=2) (tailChecks.join
(tailChecks.one piece3166_0_0)
(tailChecks.one piece3166_1_0)) (by decide +kernel))
private theorem piece3167_0_0 : rest store 3167 0 0 = true := by decide +kernel
private theorem piece3167_1_0 : rest store 3167 1 0 = true := by decide +kernel
private theorem piece3167_2_0 : rest store 3167 2 0 = true := by decide +kernel
private theorem piece3167_3_0 : rest store 3167 3 0 = true := by decide +kernel
private theorem piece3167_4_0 : rest store 3167 4 0 = true := by decide +kernel
private theorem piece3167_5_0 : rest store 3167 5 0 = true := by decide +kernel
private theorem frame3167 : portion store 3167 1 := (portion.one (i:=3167) (n:=6) (tailChecks.join
(tailChecks.join
(tailChecks.one piece3167_0_0)
(tailChecks.join
(tailChecks.one piece3167_1_0)
(tailChecks.one piece3167_2_0)))
(tailChecks.join
(tailChecks.one piece3167_3_0)
(tailChecks.join
(tailChecks.one piece3167_4_0)
(tailChecks.one piece3167_5_0)))) (by decide +kernel))
private theorem piece3168_0_0 : part store 3168 0 0 155 = true := by decide +kernel
private theorem piece3168_0_155 : part store 3168 0 155 156 = true := by decide +kernel
private theorem piece3168_0_311 : part store 3168 0 311 156 = true := by decide +kernel
private theorem piece3168_0_467 : part store 3168 0 467 156 = true := by decide +kernel
private theorem piece3168_0_623 : part store 3168 0 623 156 = true := by decide +kernel
private theorem piece3168_0_779 : rest store 3168 0 779 = true := by decide +kernel
private theorem piece3168_1_0 : part store 3168 1 0 155 = true := by decide +kernel
private theorem piece3168_1_155 : part store 3168 1 155 156 = true := by decide +kernel
private theorem piece3168_1_311 : part store 3168 1 311 156 = true := by decide +kernel
private theorem piece3168_1_467 : part store 3168 1 467 156 = true := by decide +kernel
private theorem piece3168_1_623 : part store 3168 1 623 156 = true := by decide +kernel
private theorem piece3168_1_779 : rest store 3168 1 779 = true := by decide +kernel
private theorem frame3168 : portion store 3168 1 := (portion.one (i:=3168) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3168_0_0
(rest.prepend (a:=155) (n:=156) piece3168_0_155
(rest.prepend (a:=311) (n:=156) piece3168_0_311
(rest.prepend (a:=467) (n:=156) piece3168_0_467
(rest.prepend (a:=623) (n:=156) piece3168_0_623
piece3168_0_779))))))
(tailChecks.one (rest.prepend (a:=0) (n:=155) piece3168_1_0
(rest.prepend (a:=155) (n:=156) piece3168_1_155
(rest.prepend (a:=311) (n:=156) piece3168_1_311
(rest.prepend (a:=467) (n:=156) piece3168_1_467
(rest.prepend (a:=623) (n:=156) piece3168_1_623
piece3168_1_779))))))) (by decide +kernel))
private theorem piece3169_0_0 : part store 3169 0 0 155 = true := by decide +kernel
private theorem piece3169_0_155 : part store 3169 0 155 156 = true := by decide +kernel
private theorem piece3169_0_311 : part store 3169 0 311 156 = true := by decide +kernel
private theorem piece3169_0_467 : part store 3169 0 467 156 = true := by decide +kernel
private theorem piece3169_0_623 : part store 3169 0 623 156 = true := by decide +kernel
private theorem piece3169_0_779 : rest store 3169 0 779 = true := by decide +kernel
private theorem frame3169 : portion store 3169 1 := (portion.one (i:=3169) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=155) piece3169_0_0
(rest.prepend (a:=155) (n:=156) piece3169_0_155
(rest.prepend (a:=311) (n:=156) piece3169_0_311
(rest.prepend (a:=467) (n:=156) piece3169_0_467
(rest.prepend (a:=623) (n:=156) piece3169_0_623
piece3169_0_779)))))) (by decide +kernel))
private theorem piece3170_0_0 : part store 3170 0 0 144 = true := by decide +kernel
private theorem piece3170_0_144 : part store 3170 0 144 145 = true := by decide +kernel
private theorem piece3170_0_289 : part store 3170 0 289 144 = true := by decide +kernel
private theorem piece3170_0_433 : part store 3170 0 433 145 = true := by decide +kernel
private theorem piece3170_0_578 : part store 3170 0 578 145 = true := by decide +kernel
private theorem piece3170_0_723 : part store 3170 0 723 144 = true := by decide +kernel
private theorem piece3170_0_867 : part store 3170 0 867 145 = true := by decide +kernel
private theorem piece3170_0_1012 : rest store 3170 0 1012 = true := by decide +kernel
private theorem frame3170 : portion store 3170 1 := (portion.one (i:=3170) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece3170_0_0
(rest.prepend (a:=144) (n:=145) piece3170_0_144
(rest.prepend (a:=289) (n:=144) piece3170_0_289
(rest.prepend (a:=433) (n:=145) piece3170_0_433
(rest.prepend (a:=578) (n:=145) piece3170_0_578
(rest.prepend (a:=723) (n:=144) piece3170_0_723
(rest.prepend (a:=867) (n:=145) piece3170_0_867
piece3170_0_1012)))))))) (by decide +kernel))
private theorem piece3171_0_0 : part store 3171 0 0 155 = true := by decide +kernel
private theorem piece3171_0_155 : part store 3171 0 155 156 = true := by decide +kernel
private theorem piece3171_0_311 : part store 3171 0 311 156 = true := by decide +kernel
private theorem piece3171_0_467 : part store 3171 0 467 156 = true := by decide +kernel
private theorem piece3171_0_623 : part store 3171 0 623 156 = true := by decide +kernel
private theorem piece3171_0_779 : rest store 3171 0 779 = true := by decide +kernel
private theorem frame3171 : portion store 3171 1 := (portion.one (i:=3171) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=155) piece3171_0_0
(rest.prepend (a:=155) (n:=156) piece3171_0_155
(rest.prepend (a:=311) (n:=156) piece3171_0_311
(rest.prepend (a:=467) (n:=156) piece3171_0_467
(rest.prepend (a:=623) (n:=156) piece3171_0_623
piece3171_0_779)))))) (by decide +kernel))
private theorem piece3172_0_0 : part store 3172 0 0 143 = true := by decide +kernel
private theorem piece3172_0_143 : part store 3172 0 143 143 = true := by decide +kernel
private theorem piece3172_0_286 : part store 3172 0 286 143 = true := by decide +kernel
private theorem piece3172_0_429 : part store 3172 0 429 143 = true := by decide +kernel
private theorem piece3172_0_572 : rest store 3172 0 572 = true := by decide +kernel
private theorem frame3172 : portion store 3172 1 := (portion.one (i:=3172) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece3172_0_0
(rest.prepend (a:=143) (n:=143) piece3172_0_143
(rest.prepend (a:=286) (n:=143) piece3172_0_286
(rest.prepend (a:=429) (n:=143) piece3172_0_429
piece3172_0_572))))) (by decide +kernel))
private theorem piece3173_0_0 : part store 3173 0 0 84 = true := by decide +kernel
private theorem piece3173_0_84 : rest store 3173 0 84 = true := by decide +kernel
private theorem frame3173 : portion store 3173 1 := (portion.one (i:=3173) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=84) piece3173_0_0
piece3173_0_84)) (by decide +kernel))
private theorem frame3174 : portion store 3174 1 := (portion.one (i:=3174) (n:=1) (tailChecks.one (show rest store 3174 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3175 : portion store 3175 1 := (portion.one (i:=3175) (n:=1) (tailChecks.one (show rest store 3175 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3176 : portion store 3176 1 := (portion.one (i:=3176) (n:=1) (tailChecks.one (show rest store 3176 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3177 : portion store 3177 1 := (portion.one (i:=3177) (n:=1) (tailChecks.one (show rest store 3177 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3178_0_0 : part store 3178 0 0 123 = true := by decide +kernel
private theorem piece3178_0_123 : part store 3178 0 123 124 = true := by decide +kernel
private theorem piece3178_0_247 : part store 3178 0 247 123 = true := by decide +kernel
private theorem piece3178_0_370 : rest store 3178 0 370 = true := by decide +kernel
private theorem frame3178 : portion store 3178 1 := (portion.one (i:=3178) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=123) piece3178_0_0
(rest.prepend (a:=123) (n:=124) piece3178_0_123
(rest.prepend (a:=247) (n:=123) piece3178_0_247
piece3178_0_370)))) (by decide +kernel))
private theorem piece3179_0_0 : part store 3179 0 0 86 = true := by decide +kernel
private theorem piece3179_0_86 : rest store 3179 0 86 = true := by decide +kernel
private theorem frame3179 : portion store 3179 1 := (portion.one (i:=3179) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=86) piece3179_0_0
piece3179_0_86)) (by decide +kernel))
private theorem frame3180 : portion store 3180 1 := (portion.one (i:=3180) (n:=1) (tailChecks.one (show rest store 3180 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3181 : portion store 3181 1 := (portion.one (i:=3181) (n:=1) (tailChecks.one (show rest store 3181 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3182_0_0 : part store 3182 0 0 123 = true := by decide +kernel
private theorem piece3182_0_123 : part store 3182 0 123 124 = true := by decide +kernel
private theorem piece3182_0_247 : part store 3182 0 247 123 = true := by decide +kernel
private theorem piece3182_0_370 : rest store 3182 0 370 = true := by decide +kernel
private theorem frame3182 : portion store 3182 1 := (portion.one (i:=3182) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=123) piece3182_0_0
(rest.prepend (a:=123) (n:=124) piece3182_0_123
(rest.prepend (a:=247) (n:=123) piece3182_0_247
piece3182_0_370)))) (by decide +kernel))
private theorem piece3183_0_0 : part store 3183 0 0 81 = true := by decide +kernel
private theorem piece3183_0_81 : rest store 3183 0 81 = true := by decide +kernel
private theorem frame3183 : portion store 3183 1 := (portion.one (i:=3183) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=81) piece3183_0_0
piece3183_0_81)) (by decide +kernel))
private theorem frame3184 : portion store 3184 1 := (portion.one (i:=3184) (n:=1) (tailChecks.one (show rest store 3184 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3185 : portion store 3185 1 := (portion.one (i:=3185) (n:=1) (tailChecks.one (show rest store 3185 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3186 : portion store 3186 1 := (portion.one (i:=3186) (n:=1) (tailChecks.one (show rest store 3186 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3187_0_0 : part store 3187 0 0 86 = true := by decide +kernel
private theorem piece3187_0_86 : rest store 3187 0 86 = true := by decide +kernel
private theorem frame3187 : portion store 3187 1 := (portion.one (i:=3187) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=86) piece3187_0_0
piece3187_0_86)) (by decide +kernel))
private theorem frame3188 : portion store 3188 1 := (portion.one (i:=3188) (n:=1) (tailChecks.one (show rest store 3188 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3189 : portion store 3189 1 := (portion.one (i:=3189) (n:=1) (tailChecks.one (show rest store 3189 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3190_0_0 : part store 3190 0 0 148 = true := by decide +kernel
private theorem piece3190_0_148 : part store 3190 0 148 148 = true := by decide +kernel
private theorem piece3190_0_296 : part store 3190 0 296 148 = true := by decide +kernel
private theorem piece3190_0_444 : rest store 3190 0 444 = true := by decide +kernel
private theorem frame3190 : portion store 3190 1 := (portion.one (i:=3190) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=148) piece3190_0_0
(rest.prepend (a:=148) (n:=148) piece3190_0_148
(rest.prepend (a:=296) (n:=148) piece3190_0_296
piece3190_0_444)))) (by decide +kernel))
private theorem frame3191 : portion store 3191 1 := (portion.one (i:=3191) (n:=1) (tailChecks.one (show rest store 3191 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3192_0_0 : part store 3192 0 0 154 = true := by decide +kernel
private theorem piece3192_0_154 : part store 3192 0 154 154 = true := by decide +kernel
private theorem piece3192_0_308 : part store 3192 0 308 154 = true := by decide +kernel
private theorem piece3192_0_462 : part store 3192 0 462 154 = true := by decide +kernel
private theorem piece3192_0_616 : part store 3192 0 616 154 = true := by decide +kernel
private theorem piece3192_0_770 : rest store 3192 0 770 = true := by decide +kernel
private theorem frame3192 : portion store 3192 1 := (portion.one (i:=3192) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece3192_0_0
(rest.prepend (a:=154) (n:=154) piece3192_0_154
(rest.prepend (a:=308) (n:=154) piece3192_0_308
(rest.prepend (a:=462) (n:=154) piece3192_0_462
(rest.prepend (a:=616) (n:=154) piece3192_0_616
piece3192_0_770)))))) (by decide +kernel))
private theorem piece3193_0_0 : part store 3193 0 0 140 = true := by decide +kernel
private theorem piece3193_0_140 : part store 3193 0 140 141 = true := by decide +kernel
private theorem piece3193_0_281 : part store 3193 0 281 140 = true := by decide +kernel
private theorem piece3193_0_421 : part store 3193 0 421 141 = true := by decide +kernel
private theorem piece3193_0_562 : rest store 3193 0 562 = true := by decide +kernel
private theorem frame3193 : portion store 3193 1 := (portion.one (i:=3193) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece3193_0_0
(rest.prepend (a:=140) (n:=141) piece3193_0_140
(rest.prepend (a:=281) (n:=140) piece3193_0_281
(rest.prepend (a:=421) (n:=141) piece3193_0_421
piece3193_0_562))))) (by decide +kernel))
private theorem piece3194_0_0 : part store 3194 0 0 154 = true := by decide +kernel
private theorem piece3194_0_154 : part store 3194 0 154 154 = true := by decide +kernel
private theorem piece3194_0_308 : part store 3194 0 308 154 = true := by decide +kernel
private theorem piece3194_0_462 : part store 3194 0 462 154 = true := by decide +kernel
private theorem piece3194_0_616 : part store 3194 0 616 154 = true := by decide +kernel
private theorem piece3194_0_770 : rest store 3194 0 770 = true := by decide +kernel
private theorem frame3194 : portion store 3194 1 := (portion.one (i:=3194) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece3194_0_0
(rest.prepend (a:=154) (n:=154) piece3194_0_154
(rest.prepend (a:=308) (n:=154) piece3194_0_308
(rest.prepend (a:=462) (n:=154) piece3194_0_462
(rest.prepend (a:=616) (n:=154) piece3194_0_616
piece3194_0_770)))))) (by decide +kernel))
private theorem piece3195_0_0 : part store 3195 0 0 140 = true := by decide +kernel
private theorem piece3195_0_140 : part store 3195 0 140 141 = true := by decide +kernel
private theorem piece3195_0_281 : part store 3195 0 281 140 = true := by decide +kernel
private theorem piece3195_0_421 : part store 3195 0 421 141 = true := by decide +kernel
private theorem piece3195_0_562 : rest store 3195 0 562 = true := by decide +kernel
private theorem frame3195 : portion store 3195 1 := (portion.one (i:=3195) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece3195_0_0
(rest.prepend (a:=140) (n:=141) piece3195_0_140
(rest.prepend (a:=281) (n:=140) piece3195_0_281
(rest.prepend (a:=421) (n:=141) piece3195_0_421
piece3195_0_562))))) (by decide +kernel))
private theorem piece3196_0_0 : part store 3196 0 0 131 = true := by decide +kernel
private theorem piece3196_0_131 : part store 3196 0 131 131 = true := by decide +kernel
private theorem piece3196_0_262 : part store 3196 0 262 132 = true := by decide +kernel
private theorem piece3196_0_394 : part store 3196 0 394 131 = true := by decide +kernel
private theorem piece3196_0_525 : rest store 3196 0 525 = true := by decide +kernel
private theorem frame3196 : portion store 3196 1 := (portion.one (i:=3196) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=131) piece3196_0_0
(rest.prepend (a:=131) (n:=131) piece3196_0_131
(rest.prepend (a:=262) (n:=132) piece3196_0_262
(rest.prepend (a:=394) (n:=131) piece3196_0_394
piece3196_0_525))))) (by decide +kernel))
theorem part63 : portion store 3163 34 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame3163
frame3164)
(portion.join
frame3165
frame3166))
(portion.join
(portion.join
frame3167
frame3168)
(portion.join
frame3169
frame3170)))
(portion.join
(portion.join
(portion.join
frame3171
frame3172)
(portion.join
frame3173
frame3174))
(portion.join
(portion.join
frame3175
frame3176)
(portion.join
frame3177
(portion.join
frame3178
frame3179)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame3180
frame3181)
(portion.join
frame3182
frame3183))
(portion.join
(portion.join
frame3184
frame3185)
(portion.join
frame3186
frame3187)))
(portion.join
(portion.join
(portion.join
frame3188
frame3189)
(portion.join
frame3190
frame3191))
(portion.join
(portion.join
frame3192
frame3193)
(portion.join
frame3194
(portion.join
frame3195
frame3196))))))
end SquareFreeLists.QueryBatch
