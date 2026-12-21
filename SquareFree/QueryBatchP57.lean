module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece3072_0_0 : part store 3072 0 0 156 = true := by decide +kernel
private theorem piece3072_0_156 : part store 3072 0 156 156 = true := by decide +kernel
private theorem piece3072_0_312 : part store 3072 0 312 156 = true := by decide +kernel
private theorem piece3072_0_468 : part store 3072 0 468 156 = true := by decide +kernel
private theorem piece3072_0_624 : part store 3072 0 624 156 = true := by decide +kernel
private theorem piece3072_0_780 : rest store 3072 0 780 = true := by decide +kernel
private theorem frame3072 : portion store 3072 1 := (portion.one (i:=3072) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece3072_0_0
(rest.prepend (a:=156) (n:=156) piece3072_0_156
(rest.prepend (a:=312) (n:=156) piece3072_0_312
(rest.prepend (a:=468) (n:=156) piece3072_0_468
(rest.prepend (a:=624) (n:=156) piece3072_0_624
piece3072_0_780)))))) (by decide +kernel))
private theorem piece3073_0_0 : part store 3073 0 0 144 = true := by decide +kernel
private theorem piece3073_0_144 : part store 3073 0 144 145 = true := by decide +kernel
private theorem piece3073_0_289 : part store 3073 0 289 145 = true := by decide +kernel
private theorem piece3073_0_434 : part store 3073 0 434 145 = true := by decide +kernel
private theorem piece3073_0_579 : part store 3073 0 579 145 = true := by decide +kernel
private theorem piece3073_0_724 : part store 3073 0 724 145 = true := by decide +kernel
private theorem piece3073_0_869 : part store 3073 0 869 145 = true := by decide +kernel
private theorem piece3073_0_1014 : rest store 3073 0 1014 = true := by decide +kernel
private theorem frame3073 : portion store 3073 1 := (portion.one (i:=3073) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece3073_0_0
(rest.prepend (a:=144) (n:=145) piece3073_0_144
(rest.prepend (a:=289) (n:=145) piece3073_0_289
(rest.prepend (a:=434) (n:=145) piece3073_0_434
(rest.prepend (a:=579) (n:=145) piece3073_0_579
(rest.prepend (a:=724) (n:=145) piece3073_0_724
(rest.prepend (a:=869) (n:=145) piece3073_0_869
piece3073_0_1014)))))))) (by decide +kernel))
private theorem piece3074_0_0 : part store 3074 0 0 156 = true := by decide +kernel
private theorem piece3074_0_156 : part store 3074 0 156 156 = true := by decide +kernel
private theorem piece3074_0_312 : part store 3074 0 312 156 = true := by decide +kernel
private theorem piece3074_0_468 : part store 3074 0 468 156 = true := by decide +kernel
private theorem piece3074_0_624 : part store 3074 0 624 156 = true := by decide +kernel
private theorem piece3074_0_780 : rest store 3074 0 780 = true := by decide +kernel
private theorem frame3074 : portion store 3074 1 := (portion.one (i:=3074) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece3074_0_0
(rest.prepend (a:=156) (n:=156) piece3074_0_156
(rest.prepend (a:=312) (n:=156) piece3074_0_312
(rest.prepend (a:=468) (n:=156) piece3074_0_468
(rest.prepend (a:=624) (n:=156) piece3074_0_624
piece3074_0_780)))))) (by decide +kernel))
private theorem piece3075_0_0 : part store 3075 0 0 142 = true := by decide +kernel
private theorem piece3075_0_142 : part store 3075 0 142 143 = true := by decide +kernel
private theorem piece3075_0_285 : part store 3075 0 285 142 = true := by decide +kernel
private theorem piece3075_0_427 : part store 3075 0 427 143 = true := by decide +kernel
private theorem piece3075_0_570 : rest store 3075 0 570 = true := by decide +kernel
private theorem frame3075 : portion store 3075 1 := (portion.one (i:=3075) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece3075_0_0
(rest.prepend (a:=142) (n:=143) piece3075_0_142
(rest.prepend (a:=285) (n:=142) piece3075_0_285
(rest.prepend (a:=427) (n:=143) piece3075_0_427
piece3075_0_570))))) (by decide +kernel))
private theorem frame3076 : portion store 3076 1 := (portion.one (i:=3076) (n:=1) (tailChecks.one (show rest store 3076 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3077 : portion store 3077 1 := (portion.one (i:=3077) (n:=1) (tailChecks.one (show rest store 3077 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3078 : portion store 3078 1 := (portion.one (i:=3078) (n:=1) (tailChecks.one (show rest store 3078 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3079 : portion store 3079 1 := (portion.one (i:=3079) (n:=1) (tailChecks.one (show rest store 3079 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3080_0_0 : part store 3080 0 0 154 = true := by decide +kernel
private theorem piece3080_0_154 : part store 3080 0 154 154 = true := by decide +kernel
private theorem piece3080_0_308 : part store 3080 0 308 154 = true := by decide +kernel
private theorem piece3080_0_462 : part store 3080 0 462 154 = true := by decide +kernel
private theorem piece3080_0_616 : part store 3080 0 616 154 = true := by decide +kernel
private theorem piece3080_0_770 : rest store 3080 0 770 = true := by decide +kernel
private theorem frame3080 : portion store 3080 1 := (portion.one (i:=3080) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece3080_0_0
(rest.prepend (a:=154) (n:=154) piece3080_0_154
(rest.prepend (a:=308) (n:=154) piece3080_0_308
(rest.prepend (a:=462) (n:=154) piece3080_0_462
(rest.prepend (a:=616) (n:=154) piece3080_0_616
piece3080_0_770)))))) (by decide +kernel))
private theorem piece3081_0_0 : part store 3081 0 0 154 = true := by decide +kernel
private theorem piece3081_0_154 : part store 3081 0 154 154 = true := by decide +kernel
private theorem piece3081_0_308 : part store 3081 0 308 154 = true := by decide +kernel
private theorem piece3081_0_462 : part store 3081 0 462 154 = true := by decide +kernel
private theorem piece3081_0_616 : part store 3081 0 616 154 = true := by decide +kernel
private theorem piece3081_0_770 : rest store 3081 0 770 = true := by decide +kernel
private theorem frame3081 : portion store 3081 1 := (portion.one (i:=3081) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece3081_0_0
(rest.prepend (a:=154) (n:=154) piece3081_0_154
(rest.prepend (a:=308) (n:=154) piece3081_0_308
(rest.prepend (a:=462) (n:=154) piece3081_0_462
(rest.prepend (a:=616) (n:=154) piece3081_0_616
piece3081_0_770)))))) (by decide +kernel))
private theorem piece3082_0_0 : part store 3082 0 0 142 = true := by decide +kernel
private theorem piece3082_0_142 : part store 3082 0 142 142 = true := by decide +kernel
private theorem piece3082_0_284 : part store 3082 0 284 142 = true := by decide +kernel
private theorem piece3082_0_426 : part store 3082 0 426 142 = true := by decide +kernel
private theorem piece3082_0_568 : part store 3082 0 568 142 = true := by decide +kernel
private theorem piece3082_0_710 : part store 3082 0 710 142 = true := by decide +kernel
private theorem piece3082_0_852 : part store 3082 0 852 142 = true := by decide +kernel
private theorem piece3082_0_994 : rest store 3082 0 994 = true := by decide +kernel
private theorem frame3082 : portion store 3082 1 := (portion.one (i:=3082) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece3082_0_0
(rest.prepend (a:=142) (n:=142) piece3082_0_142
(rest.prepend (a:=284) (n:=142) piece3082_0_284
(rest.prepend (a:=426) (n:=142) piece3082_0_426
(rest.prepend (a:=568) (n:=142) piece3082_0_568
(rest.prepend (a:=710) (n:=142) piece3082_0_710
(rest.prepend (a:=852) (n:=142) piece3082_0_852
piece3082_0_994)))))))) (by decide +kernel))
private theorem piece3083_0_0 : part store 3083 0 0 152 = true := by decide +kernel
private theorem piece3083_0_152 : part store 3083 0 152 152 = true := by decide +kernel
private theorem piece3083_0_304 : part store 3083 0 304 153 = true := by decide +kernel
private theorem piece3083_0_457 : part store 3083 0 457 152 = true := by decide +kernel
private theorem piece3083_0_609 : part store 3083 0 609 152 = true := by decide +kernel
private theorem piece3083_0_761 : rest store 3083 0 761 = true := by decide +kernel
private theorem frame3083 : portion store 3083 1 := (portion.one (i:=3083) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece3083_0_0
(rest.prepend (a:=152) (n:=152) piece3083_0_152
(rest.prepend (a:=304) (n:=153) piece3083_0_304
(rest.prepend (a:=457) (n:=152) piece3083_0_457
(rest.prepend (a:=609) (n:=152) piece3083_0_609
piece3083_0_761)))))) (by decide +kernel))
private theorem piece3084_0_0 : part store 3084 0 0 141 = true := by decide +kernel
private theorem piece3084_0_141 : part store 3084 0 141 141 = true := by decide +kernel
private theorem piece3084_0_282 : part store 3084 0 282 142 = true := by decide +kernel
private theorem piece3084_0_424 : part store 3084 0 424 141 = true := by decide +kernel
private theorem piece3084_0_565 : rest store 3084 0 565 = true := by decide +kernel
private theorem frame3084 : portion store 3084 1 := (portion.one (i:=3084) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece3084_0_0
(rest.prepend (a:=141) (n:=141) piece3084_0_141
(rest.prepend (a:=282) (n:=142) piece3084_0_282
(rest.prepend (a:=424) (n:=141) piece3084_0_424
piece3084_0_565))))) (by decide +kernel))
private theorem piece3085_0_0 : part store 3085 0 0 81 = true := by decide +kernel
private theorem piece3085_0_81 : rest store 3085 0 81 = true := by decide +kernel
private theorem frame3085 : portion store 3085 1 := (portion.one (i:=3085) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=81) piece3085_0_0
piece3085_0_81)) (by decide +kernel))
private theorem frame3086 : portion store 3086 1 := (portion.one (i:=3086) (n:=1) (tailChecks.one (show rest store 3086 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3087 : portion store 3087 1 := (portion.one (i:=3087) (n:=1) (tailChecks.one (show rest store 3087 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3088_0_0 : part store 3088 0 0 81 = true := by decide +kernel
private theorem piece3088_0_81 : rest store 3088 0 81 = true := by decide +kernel
private theorem frame3088 : portion store 3088 1 := (portion.one (i:=3088) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=81) piece3088_0_0
piece3088_0_81)) (by decide +kernel))
private theorem frame3089 : portion store 3089 1 := (portion.one (i:=3089) (n:=1) (tailChecks.one (show rest store 3089 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3090 : portion store 3090 1 := (portion.one (i:=3090) (n:=1) (tailChecks.one (show rest store 3090 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3091_0_0 : part store 3091 0 0 81 = true := by decide +kernel
private theorem piece3091_0_81 : rest store 3091 0 81 = true := by decide +kernel
private theorem frame3091 : portion store 3091 1 := (portion.one (i:=3091) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=81) piece3091_0_0
piece3091_0_81)) (by decide +kernel))
private theorem frame3092 : portion store 3092 1 := (portion.one (i:=3092) (n:=1) (tailChecks.one (show rest store 3092 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3093 : portion store 3093 1 := (portion.one (i:=3093) (n:=1) (tailChecks.one (show rest store 3093 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3094_0_0 : part store 3094 0 0 152 = true := by decide +kernel
private theorem piece3094_0_152 : part store 3094 0 152 152 = true := by decide +kernel
private theorem piece3094_0_304 : part store 3094 0 304 153 = true := by decide +kernel
private theorem piece3094_0_457 : part store 3094 0 457 152 = true := by decide +kernel
private theorem piece3094_0_609 : part store 3094 0 609 152 = true := by decide +kernel
private theorem piece3094_0_761 : rest store 3094 0 761 = true := by decide +kernel
private theorem frame3094 : portion store 3094 1 := (portion.one (i:=3094) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece3094_0_0
(rest.prepend (a:=152) (n:=152) piece3094_0_152
(rest.prepend (a:=304) (n:=153) piece3094_0_304
(rest.prepend (a:=457) (n:=152) piece3094_0_457
(rest.prepend (a:=609) (n:=152) piece3094_0_609
piece3094_0_761)))))) (by decide +kernel))
private theorem piece3095_0_0 : part store 3095 0 0 154 = true := by decide +kernel
private theorem piece3095_0_154 : part store 3095 0 154 154 = true := by decide +kernel
private theorem piece3095_0_308 : part store 3095 0 308 154 = true := by decide +kernel
private theorem piece3095_0_462 : part store 3095 0 462 154 = true := by decide +kernel
private theorem piece3095_0_616 : part store 3095 0 616 154 = true := by decide +kernel
private theorem piece3095_0_770 : rest store 3095 0 770 = true := by decide +kernel
private theorem frame3095 : portion store 3095 1 := (portion.one (i:=3095) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece3095_0_0
(rest.prepend (a:=154) (n:=154) piece3095_0_154
(rest.prepend (a:=308) (n:=154) piece3095_0_308
(rest.prepend (a:=462) (n:=154) piece3095_0_462
(rest.prepend (a:=616) (n:=154) piece3095_0_616
piece3095_0_770)))))) (by decide +kernel))
private theorem frame3096 : portion store 3096 1 := (portion.one (i:=3096) (n:=1) (tailChecks.one (show rest store 3096 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3097 : portion store 3097 1 := (portion.one (i:=3097) (n:=1) (tailChecks.one (show rest store 3097 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3098 : portion store 3098 1 := (portion.one (i:=3098) (n:=1) (tailChecks.one (show rest store 3098 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3099_0_0 : part store 3099 0 0 153 = true := by decide +kernel
private theorem piece3099_0_153 : part store 3099 0 153 154 = true := by decide +kernel
private theorem piece3099_0_307 : part store 3099 0 307 154 = true := by decide +kernel
private theorem piece3099_0_461 : part store 3099 0 461 154 = true := by decide +kernel
private theorem piece3099_0_615 : part store 3099 0 615 154 = true := by decide +kernel
private theorem piece3099_0_769 : rest store 3099 0 769 = true := by decide +kernel
private theorem frame3099 : portion store 3099 1 := (portion.one (i:=3099) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=153) piece3099_0_0
(rest.prepend (a:=153) (n:=154) piece3099_0_153
(rest.prepend (a:=307) (n:=154) piece3099_0_307
(rest.prepend (a:=461) (n:=154) piece3099_0_461
(rest.prepend (a:=615) (n:=154) piece3099_0_615
piece3099_0_769)))))) (by decide +kernel))
private theorem piece3100_0_0 : part store 3100 0 0 153 = true := by decide +kernel
private theorem piece3100_0_153 : part store 3100 0 153 154 = true := by decide +kernel
private theorem piece3100_0_307 : part store 3100 0 307 154 = true := by decide +kernel
private theorem piece3100_0_461 : part store 3100 0 461 154 = true := by decide +kernel
private theorem piece3100_0_615 : part store 3100 0 615 154 = true := by decide +kernel
private theorem piece3100_0_769 : rest store 3100 0 769 = true := by decide +kernel
private theorem frame3100 : portion store 3100 1 := (portion.one (i:=3100) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=153) piece3100_0_0
(rest.prepend (a:=153) (n:=154) piece3100_0_153
(rest.prepend (a:=307) (n:=154) piece3100_0_307
(rest.prepend (a:=461) (n:=154) piece3100_0_461
(rest.prepend (a:=615) (n:=154) piece3100_0_615
piece3100_0_769)))))) (by decide +kernel))
private theorem piece3101_0_0 : part store 3101 0 0 153 = true := by decide +kernel
private theorem piece3101_0_153 : part store 3101 0 153 154 = true := by decide +kernel
private theorem piece3101_0_307 : part store 3101 0 307 154 = true := by decide +kernel
private theorem piece3101_0_461 : part store 3101 0 461 154 = true := by decide +kernel
private theorem piece3101_0_615 : part store 3101 0 615 154 = true := by decide +kernel
private theorem piece3101_0_769 : rest store 3101 0 769 = true := by decide +kernel
private theorem frame3101 : portion store 3101 1 := (portion.one (i:=3101) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=153) piece3101_0_0
(rest.prepend (a:=153) (n:=154) piece3101_0_153
(rest.prepend (a:=307) (n:=154) piece3101_0_307
(rest.prepend (a:=461) (n:=154) piece3101_0_461
(rest.prepend (a:=615) (n:=154) piece3101_0_615
piece3101_0_769)))))) (by decide +kernel))
private theorem piece3102_0_0 : part store 3102 0 0 153 = true := by decide +kernel
private theorem piece3102_0_153 : part store 3102 0 153 154 = true := by decide +kernel
private theorem piece3102_0_307 : part store 3102 0 307 154 = true := by decide +kernel
private theorem piece3102_0_461 : part store 3102 0 461 154 = true := by decide +kernel
private theorem piece3102_0_615 : part store 3102 0 615 154 = true := by decide +kernel
private theorem piece3102_0_769 : rest store 3102 0 769 = true := by decide +kernel
private theorem frame3102 : portion store 3102 1 := (portion.one (i:=3102) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=153) piece3102_0_0
(rest.prepend (a:=153) (n:=154) piece3102_0_153
(rest.prepend (a:=307) (n:=154) piece3102_0_307
(rest.prepend (a:=461) (n:=154) piece3102_0_461
(rest.prepend (a:=615) (n:=154) piece3102_0_615
piece3102_0_769)))))) (by decide +kernel))
private theorem piece3103_0_0 : part store 3103 0 0 142 = true := by decide +kernel
private theorem piece3103_0_142 : part store 3103 0 142 142 = true := by decide +kernel
private theorem piece3103_0_284 : part store 3103 0 284 142 = true := by decide +kernel
private theorem piece3103_0_426 : part store 3103 0 426 142 = true := by decide +kernel
private theorem piece3103_0_568 : part store 3103 0 568 142 = true := by decide +kernel
private theorem piece3103_0_710 : part store 3103 0 710 142 = true := by decide +kernel
private theorem piece3103_0_852 : part store 3103 0 852 142 = true := by decide +kernel
private theorem piece3103_0_994 : rest store 3103 0 994 = true := by decide +kernel
private theorem frame3103 : portion store 3103 1 := (portion.one (i:=3103) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece3103_0_0
(rest.prepend (a:=142) (n:=142) piece3103_0_142
(rest.prepend (a:=284) (n:=142) piece3103_0_284
(rest.prepend (a:=426) (n:=142) piece3103_0_426
(rest.prepend (a:=568) (n:=142) piece3103_0_568
(rest.prepend (a:=710) (n:=142) piece3103_0_710
(rest.prepend (a:=852) (n:=142) piece3103_0_852
piece3103_0_994)))))))) (by decide +kernel))
private theorem piece3104_0_0 : part store 3104 0 0 152 = true := by decide +kernel
private theorem piece3104_0_152 : part store 3104 0 152 152 = true := by decide +kernel
private theorem piece3104_0_304 : part store 3104 0 304 153 = true := by decide +kernel
private theorem piece3104_0_457 : part store 3104 0 457 152 = true := by decide +kernel
private theorem piece3104_0_609 : part store 3104 0 609 152 = true := by decide +kernel
private theorem piece3104_0_761 : rest store 3104 0 761 = true := by decide +kernel
private theorem frame3104 : portion store 3104 1 := (portion.one (i:=3104) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece3104_0_0
(rest.prepend (a:=152) (n:=152) piece3104_0_152
(rest.prepend (a:=304) (n:=153) piece3104_0_304
(rest.prepend (a:=457) (n:=152) piece3104_0_457
(rest.prepend (a:=609) (n:=152) piece3104_0_609
piece3104_0_761)))))) (by decide +kernel))
private theorem frame3105 : portion store 3105 1 := (portion.one (i:=3105) (n:=1) (tailChecks.one (show rest store 3105 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3106 : portion store 3106 1 := (portion.one (i:=3106) (n:=1) (tailChecks.one (show rest store 3106 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3107_0_0 : part store 3107 0 0 147 = true := by decide +kernel
private theorem piece3107_0_147 : part store 3107 0 147 148 = true := by decide +kernel
private theorem piece3107_0_295 : part store 3107 0 295 148 = true := by decide +kernel
private theorem piece3107_0_443 : part store 3107 0 443 147 = true := by decide +kernel
private theorem piece3107_0_590 : part store 3107 0 590 148 = true := by decide +kernel
private theorem piece3107_0_738 : rest store 3107 0 738 = true := by decide +kernel
private theorem frame3107 : portion store 3107 1 := (portion.one (i:=3107) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=147) piece3107_0_0
(rest.prepend (a:=147) (n:=148) piece3107_0_147
(rest.prepend (a:=295) (n:=148) piece3107_0_295
(rest.prepend (a:=443) (n:=147) piece3107_0_443
(rest.prepend (a:=590) (n:=148) piece3107_0_590
piece3107_0_738)))))) (by decide +kernel))
private theorem frame3108 : portion store 3108 1 := (portion.one (i:=3108) (n:=1) (tailChecks.one (show rest store 3108 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3109 : portion store 3109 1 := (portion.one (i:=3109) (n:=1) (tailChecks.one (show rest store 3109 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3110 : portion store 3110 1 := (portion.one (i:=3110) (n:=1) (tailChecks.one (show rest store 3110 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3111_0_0 : part store 3111 0 0 147 = true := by decide +kernel
private theorem piece3111_0_147 : part store 3111 0 147 148 = true := by decide +kernel
private theorem piece3111_0_295 : part store 3111 0 295 148 = true := by decide +kernel
private theorem piece3111_0_443 : part store 3111 0 443 147 = true := by decide +kernel
private theorem piece3111_0_590 : part store 3111 0 590 148 = true := by decide +kernel
private theorem piece3111_0_738 : rest store 3111 0 738 = true := by decide +kernel
private theorem frame3111 : portion store 3111 1 := (portion.one (i:=3111) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=147) piece3111_0_0
(rest.prepend (a:=147) (n:=148) piece3111_0_147
(rest.prepend (a:=295) (n:=148) piece3111_0_295
(rest.prepend (a:=443) (n:=147) piece3111_0_443
(rest.prepend (a:=590) (n:=148) piece3111_0_590
piece3111_0_738)))))) (by decide +kernel))
private theorem frame3112 : portion store 3112 1 := (portion.one (i:=3112) (n:=1) (tailChecks.one (show rest store 3112 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3113 : portion store 3113 1 := (portion.one (i:=3113) (n:=1) (tailChecks.one (show rest store 3113 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3114 : portion store 3114 1 := (portion.one (i:=3114) (n:=1) (tailChecks.one (show rest store 3114 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3115_0_0 : part store 3115 0 0 154 = true := by decide +kernel
private theorem piece3115_0_154 : part store 3115 0 154 154 = true := by decide +kernel
private theorem piece3115_0_308 : part store 3115 0 308 154 = true := by decide +kernel
private theorem piece3115_0_462 : part store 3115 0 462 154 = true := by decide +kernel
private theorem piece3115_0_616 : part store 3115 0 616 154 = true := by decide +kernel
private theorem piece3115_0_770 : rest store 3115 0 770 = true := by decide +kernel
private theorem frame3115 : portion store 3115 1 := (portion.one (i:=3115) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece3115_0_0
(rest.prepend (a:=154) (n:=154) piece3115_0_154
(rest.prepend (a:=308) (n:=154) piece3115_0_308
(rest.prepend (a:=462) (n:=154) piece3115_0_462
(rest.prepend (a:=616) (n:=154) piece3115_0_616
piece3115_0_770)))))) (by decide +kernel))
private theorem piece3116_0_0 : part store 3116 0 0 154 = true := by decide +kernel
private theorem piece3116_0_154 : part store 3116 0 154 154 = true := by decide +kernel
private theorem piece3116_0_308 : part store 3116 0 308 154 = true := by decide +kernel
private theorem piece3116_0_462 : part store 3116 0 462 154 = true := by decide +kernel
private theorem piece3116_0_616 : part store 3116 0 616 154 = true := by decide +kernel
private theorem piece3116_0_770 : rest store 3116 0 770 = true := by decide +kernel
private theorem frame3116 : portion store 3116 1 := (portion.one (i:=3116) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece3116_0_0
(rest.prepend (a:=154) (n:=154) piece3116_0_154
(rest.prepend (a:=308) (n:=154) piece3116_0_308
(rest.prepend (a:=462) (n:=154) piece3116_0_462
(rest.prepend (a:=616) (n:=154) piece3116_0_616
piece3116_0_770)))))) (by decide +kernel))
private theorem piece3117_0_0 : part store 3117 0 0 142 = true := by decide +kernel
private theorem piece3117_0_142 : part store 3117 0 142 142 = true := by decide +kernel
private theorem piece3117_0_284 : part store 3117 0 284 142 = true := by decide +kernel
private theorem piece3117_0_426 : part store 3117 0 426 142 = true := by decide +kernel
private theorem piece3117_0_568 : part store 3117 0 568 142 = true := by decide +kernel
private theorem piece3117_0_710 : part store 3117 0 710 142 = true := by decide +kernel
private theorem piece3117_0_852 : part store 3117 0 852 142 = true := by decide +kernel
private theorem piece3117_0_994 : rest store 3117 0 994 = true := by decide +kernel
private theorem frame3117 : portion store 3117 1 := (portion.one (i:=3117) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece3117_0_0
(rest.prepend (a:=142) (n:=142) piece3117_0_142
(rest.prepend (a:=284) (n:=142) piece3117_0_284
(rest.prepend (a:=426) (n:=142) piece3117_0_426
(rest.prepend (a:=568) (n:=142) piece3117_0_568
(rest.prepend (a:=710) (n:=142) piece3117_0_710
(rest.prepend (a:=852) (n:=142) piece3117_0_852
piece3117_0_994)))))))) (by decide +kernel))
private theorem piece3118_0_0 : part store 3118 0 0 152 = true := by decide +kernel
private theorem piece3118_0_152 : part store 3118 0 152 152 = true := by decide +kernel
private theorem piece3118_0_304 : part store 3118 0 304 153 = true := by decide +kernel
private theorem piece3118_0_457 : part store 3118 0 457 152 = true := by decide +kernel
private theorem piece3118_0_609 : part store 3118 0 609 152 = true := by decide +kernel
private theorem piece3118_0_761 : rest store 3118 0 761 = true := by decide +kernel
private theorem frame3118 : portion store 3118 1 := (portion.one (i:=3118) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece3118_0_0
(rest.prepend (a:=152) (n:=152) piece3118_0_152
(rest.prepend (a:=304) (n:=153) piece3118_0_304
(rest.prepend (a:=457) (n:=152) piece3118_0_457
(rest.prepend (a:=609) (n:=152) piece3118_0_609
piece3118_0_761)))))) (by decide +kernel))
private theorem piece3119_0_0 : part store 3119 0 0 158 = true := by decide +kernel
private theorem piece3119_0_158 : part store 3119 0 158 159 = true := by decide +kernel
private theorem piece3119_0_317 : part store 3119 0 317 159 = true := by decide +kernel
private theorem piece3119_0_476 : rest store 3119 0 476 = true := by decide +kernel
private theorem frame3119 : portion store 3119 1 := (portion.one (i:=3119) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=158) piece3119_0_0
(rest.prepend (a:=158) (n:=159) piece3119_0_158
(rest.prepend (a:=317) (n:=159) piece3119_0_317
piece3119_0_476)))) (by decide +kernel))
private theorem frame3120 : portion store 3120 1 := (portion.one (i:=3120) (n:=1) (tailChecks.one (show rest store 3120 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3121_0_0 : part store 3121 0 0 152 = true := by decide +kernel
private theorem piece3121_0_152 : part store 3121 0 152 152 = true := by decide +kernel
private theorem piece3121_0_304 : part store 3121 0 304 153 = true := by decide +kernel
private theorem piece3121_0_457 : part store 3121 0 457 152 = true := by decide +kernel
private theorem piece3121_0_609 : part store 3121 0 609 152 = true := by decide +kernel
private theorem piece3121_0_761 : rest store 3121 0 761 = true := by decide +kernel
private theorem frame3121 : portion store 3121 1 := (portion.one (i:=3121) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece3121_0_0
(rest.prepend (a:=152) (n:=152) piece3121_0_152
(rest.prepend (a:=304) (n:=153) piece3121_0_304
(rest.prepend (a:=457) (n:=152) piece3121_0_457
(rest.prepend (a:=609) (n:=152) piece3121_0_609
piece3121_0_761)))))) (by decide +kernel))
private theorem piece3122_0_0 : part store 3122 0 0 81 = true := by decide +kernel
private theorem piece3122_0_81 : rest store 3122 0 81 = true := by decide +kernel
private theorem frame3122 : portion store 3122 1 := (portion.one (i:=3122) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=81) piece3122_0_0
piece3122_0_81)) (by decide +kernel))
private theorem frame3123 : portion store 3123 1 := (portion.one (i:=3123) (n:=1) (tailChecks.one (show rest store 3123 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3124 : portion store 3124 1 := (portion.one (i:=3124) (n:=1) (tailChecks.one (show rest store 3124 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3125 : portion store 3125 1 := (portion.one (i:=3125) (n:=1) (tailChecks.one (show rest store 3125 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3126_0_0 : part store 3126 0 0 141 = true := by decide +kernel
private theorem piece3126_0_141 : part store 3126 0 141 141 = true := by decide +kernel
private theorem piece3126_0_282 : part store 3126 0 282 142 = true := by decide +kernel
private theorem piece3126_0_424 : part store 3126 0 424 141 = true := by decide +kernel
private theorem piece3126_0_565 : rest store 3126 0 565 = true := by decide +kernel
private theorem frame3126 : portion store 3126 1 := (portion.one (i:=3126) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece3126_0_0
(rest.prepend (a:=141) (n:=141) piece3126_0_141
(rest.prepend (a:=282) (n:=142) piece3126_0_282
(rest.prepend (a:=424) (n:=141) piece3126_0_424
piece3126_0_565))))) (by decide +kernel))
private theorem piece3127_0_0 : part store 3127 0 0 81 = true := by decide +kernel
private theorem piece3127_0_81 : rest store 3127 0 81 = true := by decide +kernel
private theorem frame3127 : portion store 3127 1 := (portion.one (i:=3127) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=81) piece3127_0_0
piece3127_0_81)) (by decide +kernel))
private theorem frame3128 : portion store 3128 1 := (portion.one (i:=3128) (n:=1) (tailChecks.one (show rest store 3128 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3129 : portion store 3129 1 := (portion.one (i:=3129) (n:=1) (tailChecks.one (show rest store 3129 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3130_0_0 : part store 3130 0 0 141 = true := by decide +kernel
private theorem piece3130_0_141 : part store 3130 0 141 141 = true := by decide +kernel
private theorem piece3130_0_282 : part store 3130 0 282 142 = true := by decide +kernel
private theorem piece3130_0_424 : part store 3130 0 424 141 = true := by decide +kernel
private theorem piece3130_0_565 : rest store 3130 0 565 = true := by decide +kernel
private theorem frame3130 : portion store 3130 1 := (portion.one (i:=3130) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece3130_0_0
(rest.prepend (a:=141) (n:=141) piece3130_0_141
(rest.prepend (a:=282) (n:=142) piece3130_0_282
(rest.prepend (a:=424) (n:=141) piece3130_0_424
piece3130_0_565))))) (by decide +kernel))
private theorem frame3131 : portion store 3131 1 := (portion.one (i:=3131) (n:=1) (tailChecks.one (show rest store 3131 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3132 : portion store 3132 1 := (portion.one (i:=3132) (n:=1) (tailChecks.one (show rest store 3132 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3133_0_0 : part store 3133 0 0 142 = true := by decide +kernel
private theorem piece3133_0_142 : part store 3133 0 142 143 = true := by decide +kernel
private theorem piece3133_0_285 : part store 3133 0 285 142 = true := by decide +kernel
private theorem piece3133_0_427 : part store 3133 0 427 143 = true := by decide +kernel
private theorem piece3133_0_570 : rest store 3133 0 570 = true := by decide +kernel
private theorem frame3133 : portion store 3133 1 := (portion.one (i:=3133) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece3133_0_0
(rest.prepend (a:=142) (n:=143) piece3133_0_142
(rest.prepend (a:=285) (n:=142) piece3133_0_285
(rest.prepend (a:=427) (n:=143) piece3133_0_427
piece3133_0_570))))) (by decide +kernel))
theorem part57 : portion store 3072 62 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame3072
(portion.join
frame3073
frame3074))
(portion.join
(portion.join
frame3075
frame3076)
(portion.join
frame3077
frame3078)))
(portion.join
(portion.join
(portion.join
frame3079
frame3080)
(portion.join
frame3081
frame3082))
(portion.join
(portion.join
frame3083
frame3084)
(portion.join
frame3085
frame3086))))
(portion.join
(portion.join
(portion.join
(portion.join
frame3087
frame3088)
(portion.join
frame3089
frame3090))
(portion.join
(portion.join
frame3091
frame3092)
(portion.join
frame3093
frame3094)))
(portion.join
(portion.join
(portion.join
frame3095
frame3096)
(portion.join
frame3097
frame3098))
(portion.join
(portion.join
frame3099
frame3100)
(portion.join
frame3101
frame3102)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame3103
(portion.join
frame3104
frame3105))
(portion.join
(portion.join
frame3106
frame3107)
(portion.join
frame3108
frame3109)))
(portion.join
(portion.join
(portion.join
frame3110
frame3111)
(portion.join
frame3112
frame3113))
(portion.join
(portion.join
frame3114
frame3115)
(portion.join
frame3116
frame3117))))
(portion.join
(portion.join
(portion.join
(portion.join
frame3118
frame3119)
(portion.join
frame3120
frame3121))
(portion.join
(portion.join
frame3122
frame3123)
(portion.join
frame3124
frame3125)))
(portion.join
(portion.join
(portion.join
frame3126
frame3127)
(portion.join
frame3128
frame3129))
(portion.join
(portion.join
frame3130
frame3131)
(portion.join
frame3132
frame3133))))))
end SquareFreeLists.QueryBatch
