module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece3031_0_0 : part store 3031 0 0 132 = true := by decide +kernel
private theorem piece3031_0_132 : part store 3031 0 132 132 = true := by decide +kernel
private theorem piece3031_0_264 : rest store 3031 0 264 = true := by decide +kernel
private theorem frame3031 : portion store 3031 1 := (portion.one (i:=3031) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece3031_0_0
(rest.prepend (a:=132) (n:=132) piece3031_0_132
piece3031_0_264))) (by decide +kernel))
private theorem piece3032_0_0 : part store 3032 0 0 143 = true := by decide +kernel
private theorem piece3032_0_143 : part store 3032 0 143 144 = true := by decide +kernel
private theorem piece3032_0_287 : part store 3032 0 287 144 = true := by decide +kernel
private theorem piece3032_0_431 : part store 3032 0 431 144 = true := by decide +kernel
private theorem piece3032_0_575 : rest store 3032 0 575 = true := by decide +kernel
private theorem frame3032 : portion store 3032 1 := (portion.one (i:=3032) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece3032_0_0
(rest.prepend (a:=143) (n:=144) piece3032_0_143
(rest.prepend (a:=287) (n:=144) piece3032_0_287
(rest.prepend (a:=431) (n:=144) piece3032_0_431
piece3032_0_575))))) (by decide +kernel))
private theorem frame3033 : portion store 3033 1 := (portion.one (i:=3033) (n:=1) (tailChecks.one (show rest store 3033 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3034 : portion store 3034 1 := (portion.one (i:=3034) (n:=1) (tailChecks.one (show rest store 3034 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3035 : portion store 3035 1 := (portion.one (i:=3035) (n:=1) (tailChecks.one (show rest store 3035 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3036 : portion store 3036 1 := (portion.one (i:=3036) (n:=1) (tailChecks.one (show rest store 3036 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3037_0_0 : part store 3037 0 0 103 = true := by decide +kernel
private theorem piece3037_0_103 : rest store 3037 0 103 = true := by decide +kernel
private theorem frame3037 : portion store 3037 1 := (portion.one (i:=3037) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=103) piece3037_0_0
piece3037_0_103)) (by decide +kernel))
private theorem frame3038 : portion store 3038 1 := (portion.one (i:=3038) (n:=1) (tailChecks.one (show rest store 3038 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3039 : portion store 3039 1 := (portion.one (i:=3039) (n:=1) (tailChecks.one (show rest store 3039 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3040 : portion store 3040 1 := (portion.one (i:=3040) (n:=1) (tailChecks.one (show rest store 3040 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3041 : portion store 3041 1 := (portion.one (i:=3041) (n:=1) (tailChecks.one (show rest store 3041 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3042 : portion store 3042 1 := (portion.one (i:=3042) (n:=1) (tailChecks.one (show rest store 3042 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3043_0_0 : part store 3043 0 0 144 = true := by decide +kernel
private theorem piece3043_0_144 : part store 3043 0 144 145 = true := by decide +kernel
private theorem piece3043_0_289 : rest store 3043 0 289 = true := by decide +kernel
private theorem frame3043 : portion store 3043 1 := (portion.one (i:=3043) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece3043_0_0
(rest.prepend (a:=144) (n:=145) piece3043_0_144
piece3043_0_289))) (by decide +kernel))
private theorem piece3044_0_0 : part store 3044 0 0 142 = true := by decide +kernel
private theorem piece3044_0_142 : part store 3044 0 142 142 = true := by decide +kernel
private theorem piece3044_0_284 : part store 3044 0 284 142 = true := by decide +kernel
private theorem piece3044_0_426 : rest store 3044 0 426 = true := by decide +kernel
private theorem frame3044 : portion store 3044 1 := (portion.one (i:=3044) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece3044_0_0
(rest.prepend (a:=142) (n:=142) piece3044_0_142
(rest.prepend (a:=284) (n:=142) piece3044_0_284
piece3044_0_426)))) (by decide +kernel))
private theorem piece3045_0_0 : part store 3045 0 0 150 = true := by decide +kernel
private theorem piece3045_0_150 : rest store 3045 0 150 = true := by decide +kernel
private theorem frame3045 : portion store 3045 1 := (portion.one (i:=3045) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece3045_0_0
piece3045_0_150)) (by decide +kernel))
private theorem frame3046 : portion store 3046 1 := (portion.one (i:=3046) (n:=1) (tailChecks.one (show rest store 3046 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3047 : portion store 3047 1 := (portion.one (i:=3047) (n:=1) (tailChecks.one (show rest store 3047 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3048_0_0 : part store 3048 0 0 156 = true := by decide +kernel
private theorem piece3048_0_156 : part store 3048 0 156 156 = true := by decide +kernel
private theorem piece3048_0_312 : part store 3048 0 312 156 = true := by decide +kernel
private theorem piece3048_0_468 : part store 3048 0 468 156 = true := by decide +kernel
private theorem piece3048_0_624 : part store 3048 0 624 156 = true := by decide +kernel
private theorem piece3048_0_780 : rest store 3048 0 780 = true := by decide +kernel
private theorem frame3048 : portion store 3048 1 := (portion.one (i:=3048) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece3048_0_0
(rest.prepend (a:=156) (n:=156) piece3048_0_156
(rest.prepend (a:=312) (n:=156) piece3048_0_312
(rest.prepend (a:=468) (n:=156) piece3048_0_468
(rest.prepend (a:=624) (n:=156) piece3048_0_624
piece3048_0_780)))))) (by decide +kernel))
private theorem piece3049_0_0 : part store 3049 0 0 144 = true := by decide +kernel
private theorem piece3049_0_144 : part store 3049 0 144 145 = true := by decide +kernel
private theorem piece3049_0_289 : part store 3049 0 289 145 = true := by decide +kernel
private theorem piece3049_0_434 : part store 3049 0 434 145 = true := by decide +kernel
private theorem piece3049_0_579 : part store 3049 0 579 145 = true := by decide +kernel
private theorem piece3049_0_724 : part store 3049 0 724 145 = true := by decide +kernel
private theorem piece3049_0_869 : part store 3049 0 869 145 = true := by decide +kernel
private theorem piece3049_0_1014 : rest store 3049 0 1014 = true := by decide +kernel
private theorem frame3049 : portion store 3049 1 := (portion.one (i:=3049) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece3049_0_0
(rest.prepend (a:=144) (n:=145) piece3049_0_144
(rest.prepend (a:=289) (n:=145) piece3049_0_289
(rest.prepend (a:=434) (n:=145) piece3049_0_434
(rest.prepend (a:=579) (n:=145) piece3049_0_579
(rest.prepend (a:=724) (n:=145) piece3049_0_724
(rest.prepend (a:=869) (n:=145) piece3049_0_869
piece3049_0_1014)))))))) (by decide +kernel))
private theorem piece3050_0_0 : part store 3050 0 0 156 = true := by decide +kernel
private theorem piece3050_0_156 : part store 3050 0 156 156 = true := by decide +kernel
private theorem piece3050_0_312 : part store 3050 0 312 156 = true := by decide +kernel
private theorem piece3050_0_468 : part store 3050 0 468 156 = true := by decide +kernel
private theorem piece3050_0_624 : part store 3050 0 624 156 = true := by decide +kernel
private theorem piece3050_0_780 : rest store 3050 0 780 = true := by decide +kernel
private theorem frame3050 : portion store 3050 1 := (portion.one (i:=3050) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece3050_0_0
(rest.prepend (a:=156) (n:=156) piece3050_0_156
(rest.prepend (a:=312) (n:=156) piece3050_0_312
(rest.prepend (a:=468) (n:=156) piece3050_0_468
(rest.prepend (a:=624) (n:=156) piece3050_0_624
piece3050_0_780)))))) (by decide +kernel))
private theorem frame3051 : portion store 3051 1 := (portion.one (i:=3051) (n:=1) (tailChecks.one (show rest store 3051 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3052 : portion store 3052 1 := (portion.one (i:=3052) (n:=1) (tailChecks.one (show rest store 3052 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3053_0_0 : part store 3053 0 0 156 = true := by decide +kernel
private theorem piece3053_0_156 : part store 3053 0 156 156 = true := by decide +kernel
private theorem piece3053_0_312 : part store 3053 0 312 156 = true := by decide +kernel
private theorem piece3053_0_468 : part store 3053 0 468 156 = true := by decide +kernel
private theorem piece3053_0_624 : part store 3053 0 624 156 = true := by decide +kernel
private theorem piece3053_0_780 : rest store 3053 0 780 = true := by decide +kernel
private theorem frame3053 : portion store 3053 1 := (portion.one (i:=3053) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece3053_0_0
(rest.prepend (a:=156) (n:=156) piece3053_0_156
(rest.prepend (a:=312) (n:=156) piece3053_0_312
(rest.prepend (a:=468) (n:=156) piece3053_0_468
(rest.prepend (a:=624) (n:=156) piece3053_0_624
piece3053_0_780)))))) (by decide +kernel))
private theorem piece3054_0_0 : part store 3054 0 0 156 = true := by decide +kernel
private theorem piece3054_0_156 : part store 3054 0 156 156 = true := by decide +kernel
private theorem piece3054_0_312 : part store 3054 0 312 156 = true := by decide +kernel
private theorem piece3054_0_468 : part store 3054 0 468 156 = true := by decide +kernel
private theorem piece3054_0_624 : part store 3054 0 624 156 = true := by decide +kernel
private theorem piece3054_0_780 : rest store 3054 0 780 = true := by decide +kernel
private theorem frame3054 : portion store 3054 1 := (portion.one (i:=3054) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece3054_0_0
(rest.prepend (a:=156) (n:=156) piece3054_0_156
(rest.prepend (a:=312) (n:=156) piece3054_0_312
(rest.prepend (a:=468) (n:=156) piece3054_0_468
(rest.prepend (a:=624) (n:=156) piece3054_0_624
piece3054_0_780)))))) (by decide +kernel))
private theorem piece3055_0_0 : part store 3055 0 0 144 = true := by decide +kernel
private theorem piece3055_0_144 : part store 3055 0 144 145 = true := by decide +kernel
private theorem piece3055_0_289 : part store 3055 0 289 145 = true := by decide +kernel
private theorem piece3055_0_434 : part store 3055 0 434 145 = true := by decide +kernel
private theorem piece3055_0_579 : part store 3055 0 579 145 = true := by decide +kernel
private theorem piece3055_0_724 : part store 3055 0 724 145 = true := by decide +kernel
private theorem piece3055_0_869 : part store 3055 0 869 145 = true := by decide +kernel
private theorem piece3055_0_1014 : rest store 3055 0 1014 = true := by decide +kernel
private theorem frame3055 : portion store 3055 1 := (portion.one (i:=3055) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece3055_0_0
(rest.prepend (a:=144) (n:=145) piece3055_0_144
(rest.prepend (a:=289) (n:=145) piece3055_0_289
(rest.prepend (a:=434) (n:=145) piece3055_0_434
(rest.prepend (a:=579) (n:=145) piece3055_0_579
(rest.prepend (a:=724) (n:=145) piece3055_0_724
(rest.prepend (a:=869) (n:=145) piece3055_0_869
piece3055_0_1014)))))))) (by decide +kernel))
private theorem piece3056_0_0 : part store 3056 0 0 156 = true := by decide +kernel
private theorem piece3056_0_156 : part store 3056 0 156 156 = true := by decide +kernel
private theorem piece3056_0_312 : part store 3056 0 312 156 = true := by decide +kernel
private theorem piece3056_0_468 : part store 3056 0 468 156 = true := by decide +kernel
private theorem piece3056_0_624 : part store 3056 0 624 156 = true := by decide +kernel
private theorem piece3056_0_780 : rest store 3056 0 780 = true := by decide +kernel
private theorem frame3056 : portion store 3056 1 := (portion.one (i:=3056) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece3056_0_0
(rest.prepend (a:=156) (n:=156) piece3056_0_156
(rest.prepend (a:=312) (n:=156) piece3056_0_312
(rest.prepend (a:=468) (n:=156) piece3056_0_468
(rest.prepend (a:=624) (n:=156) piece3056_0_624
piece3056_0_780)))))) (by decide +kernel))
private theorem frame3057 : portion store 3057 1 := (portion.one (i:=3057) (n:=1) (tailChecks.one (show rest store 3057 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3058_0_0 : rest store 3058 0 0 = true := by decide +kernel
private theorem piece3058_1_0 : rest store 3058 1 0 = true := by decide +kernel
private theorem piece3058_2_0 : rest store 3058 2 0 = true := by decide +kernel
private theorem frame3058 : portion store 3058 1 := (portion.one (i:=3058) (n:=3) (tailChecks.join
(tailChecks.one piece3058_0_0)
(tailChecks.join
(tailChecks.one piece3058_1_0)
(tailChecks.one piece3058_2_0))) (by decide +kernel))
private theorem piece3059_0_0 : part store 3059 0 0 156 = true := by decide +kernel
private theorem piece3059_0_156 : part store 3059 0 156 156 = true := by decide +kernel
private theorem piece3059_0_312 : part store 3059 0 312 156 = true := by decide +kernel
private theorem piece3059_0_468 : part store 3059 0 468 156 = true := by decide +kernel
private theorem piece3059_0_624 : part store 3059 0 624 156 = true := by decide +kernel
private theorem piece3059_0_780 : rest store 3059 0 780 = true := by decide +kernel
private theorem frame3059 : portion store 3059 1 := (portion.one (i:=3059) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece3059_0_0
(rest.prepend (a:=156) (n:=156) piece3059_0_156
(rest.prepend (a:=312) (n:=156) piece3059_0_312
(rest.prepend (a:=468) (n:=156) piece3059_0_468
(rest.prepend (a:=624) (n:=156) piece3059_0_624
piece3059_0_780)))))) (by decide +kernel))
private theorem piece3060_0_0 : part store 3060 0 0 156 = true := by decide +kernel
private theorem piece3060_0_156 : part store 3060 0 156 156 = true := by decide +kernel
private theorem piece3060_0_312 : part store 3060 0 312 156 = true := by decide +kernel
private theorem piece3060_0_468 : part store 3060 0 468 156 = true := by decide +kernel
private theorem piece3060_0_624 : part store 3060 0 624 156 = true := by decide +kernel
private theorem piece3060_0_780 : rest store 3060 0 780 = true := by decide +kernel
private theorem frame3060 : portion store 3060 1 := (portion.one (i:=3060) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece3060_0_0
(rest.prepend (a:=156) (n:=156) piece3060_0_156
(rest.prepend (a:=312) (n:=156) piece3060_0_312
(rest.prepend (a:=468) (n:=156) piece3060_0_468
(rest.prepend (a:=624) (n:=156) piece3060_0_624
piece3060_0_780)))))) (by decide +kernel))
private theorem piece3061_0_0 : part store 3061 0 0 144 = true := by decide +kernel
private theorem piece3061_0_144 : part store 3061 0 144 145 = true := by decide +kernel
private theorem piece3061_0_289 : part store 3061 0 289 145 = true := by decide +kernel
private theorem piece3061_0_434 : part store 3061 0 434 145 = true := by decide +kernel
private theorem piece3061_0_579 : part store 3061 0 579 145 = true := by decide +kernel
private theorem piece3061_0_724 : part store 3061 0 724 145 = true := by decide +kernel
private theorem piece3061_0_869 : part store 3061 0 869 145 = true := by decide +kernel
private theorem piece3061_0_1014 : rest store 3061 0 1014 = true := by decide +kernel
private theorem frame3061 : portion store 3061 1 := (portion.one (i:=3061) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece3061_0_0
(rest.prepend (a:=144) (n:=145) piece3061_0_144
(rest.prepend (a:=289) (n:=145) piece3061_0_289
(rest.prepend (a:=434) (n:=145) piece3061_0_434
(rest.prepend (a:=579) (n:=145) piece3061_0_579
(rest.prepend (a:=724) (n:=145) piece3061_0_724
(rest.prepend (a:=869) (n:=145) piece3061_0_869
piece3061_0_1014)))))))) (by decide +kernel))
private theorem frame3062 : portion store 3062 1 := (portion.one (i:=3062) (n:=1) (tailChecks.one (show rest store 3062 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3063 : portion store 3063 1 := (portion.one (i:=3063) (n:=1) (tailChecks.one (show rest store 3063 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3064 : portion store 3064 1 := (portion.one (i:=3064) (n:=1) (tailChecks.one (show rest store 3064 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3065_0_0 : part store 3065 0 0 156 = true := by decide +kernel
private theorem piece3065_0_156 : part store 3065 0 156 156 = true := by decide +kernel
private theorem piece3065_0_312 : part store 3065 0 312 156 = true := by decide +kernel
private theorem piece3065_0_468 : part store 3065 0 468 156 = true := by decide +kernel
private theorem piece3065_0_624 : part store 3065 0 624 156 = true := by decide +kernel
private theorem piece3065_0_780 : rest store 3065 0 780 = true := by decide +kernel
private theorem frame3065 : portion store 3065 1 := (portion.one (i:=3065) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece3065_0_0
(rest.prepend (a:=156) (n:=156) piece3065_0_156
(rest.prepend (a:=312) (n:=156) piece3065_0_312
(rest.prepend (a:=468) (n:=156) piece3065_0_468
(rest.prepend (a:=624) (n:=156) piece3065_0_624
piece3065_0_780)))))) (by decide +kernel))
private theorem piece3066_0_0 : part store 3066 0 0 144 = true := by decide +kernel
private theorem piece3066_0_144 : part store 3066 0 144 145 = true := by decide +kernel
private theorem piece3066_0_289 : part store 3066 0 289 145 = true := by decide +kernel
private theorem piece3066_0_434 : part store 3066 0 434 145 = true := by decide +kernel
private theorem piece3066_0_579 : part store 3066 0 579 145 = true := by decide +kernel
private theorem piece3066_0_724 : part store 3066 0 724 145 = true := by decide +kernel
private theorem piece3066_0_869 : part store 3066 0 869 145 = true := by decide +kernel
private theorem piece3066_0_1014 : rest store 3066 0 1014 = true := by decide +kernel
private theorem frame3066 : portion store 3066 1 := (portion.one (i:=3066) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece3066_0_0
(rest.prepend (a:=144) (n:=145) piece3066_0_144
(rest.prepend (a:=289) (n:=145) piece3066_0_289
(rest.prepend (a:=434) (n:=145) piece3066_0_434
(rest.prepend (a:=579) (n:=145) piece3066_0_579
(rest.prepend (a:=724) (n:=145) piece3066_0_724
(rest.prepend (a:=869) (n:=145) piece3066_0_869
piece3066_0_1014)))))))) (by decide +kernel))
private theorem piece3067_0_0 : part store 3067 0 0 156 = true := by decide +kernel
private theorem piece3067_0_156 : part store 3067 0 156 156 = true := by decide +kernel
private theorem piece3067_0_312 : part store 3067 0 312 156 = true := by decide +kernel
private theorem piece3067_0_468 : part store 3067 0 468 156 = true := by decide +kernel
private theorem piece3067_0_624 : part store 3067 0 624 156 = true := by decide +kernel
private theorem piece3067_0_780 : rest store 3067 0 780 = true := by decide +kernel
private theorem frame3067 : portion store 3067 1 := (portion.one (i:=3067) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece3067_0_0
(rest.prepend (a:=156) (n:=156) piece3067_0_156
(rest.prepend (a:=312) (n:=156) piece3067_0_312
(rest.prepend (a:=468) (n:=156) piece3067_0_468
(rest.prepend (a:=624) (n:=156) piece3067_0_624
piece3067_0_780)))))) (by decide +kernel))
private theorem piece3068_0_0 : part store 3068 0 0 142 = true := by decide +kernel
private theorem piece3068_0_142 : part store 3068 0 142 143 = true := by decide +kernel
private theorem piece3068_0_285 : part store 3068 0 285 142 = true := by decide +kernel
private theorem piece3068_0_427 : part store 3068 0 427 143 = true := by decide +kernel
private theorem piece3068_0_570 : rest store 3068 0 570 = true := by decide +kernel
private theorem frame3068 : portion store 3068 1 := (portion.one (i:=3068) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece3068_0_0
(rest.prepend (a:=142) (n:=143) piece3068_0_142
(rest.prepend (a:=285) (n:=142) piece3068_0_285
(rest.prepend (a:=427) (n:=143) piece3068_0_427
piece3068_0_570))))) (by decide +kernel))
private theorem frame3069 : portion store 3069 1 := (portion.one (i:=3069) (n:=1) (tailChecks.one (show rest store 3069 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3070 : portion store 3070 1 := (portion.one (i:=3070) (n:=1) (tailChecks.one (show rest store 3070 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3071 : portion store 3071 1 := (portion.one (i:=3071) (n:=1) (tailChecks.one (show rest store 3071 0 0 = true from by decide +kernel)) (by decide +kernel))
theorem part56 : portion store 3031 41 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame3031
frame3032)
(portion.join
frame3033
(portion.join
frame3034
frame3035)))
(portion.join
(portion.join
frame3036
frame3037)
(portion.join
frame3038
(portion.join
frame3039
frame3040))))
(portion.join
(portion.join
(portion.join
frame3041
frame3042)
(portion.join
frame3043
(portion.join
frame3044
frame3045)))
(portion.join
(portion.join
frame3046
frame3047)
(portion.join
frame3048
(portion.join
frame3049
frame3050)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame3051
frame3052)
(portion.join
frame3053
(portion.join
frame3054
frame3055)))
(portion.join
(portion.join
frame3056
frame3057)
(portion.join
frame3058
(portion.join
frame3059
frame3060))))
(portion.join
(portion.join
(portion.join
frame3061
frame3062)
(portion.join
frame3063
(portion.join
frame3064
frame3065)))
(portion.join
(portion.join
frame3066
(portion.join
frame3067
frame3068))
(portion.join
frame3069
(portion.join
frame3070
frame3071))))))
end SquareFreeLists.QueryBatch
