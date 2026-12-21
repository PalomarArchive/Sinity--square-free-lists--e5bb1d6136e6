module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2959_0_0 : part store 2959 0 0 142 = true := by decide +kernel
private theorem piece2959_0_142 : part store 2959 0 142 143 = true := by decide +kernel
private theorem piece2959_0_285 : part store 2959 0 285 143 = true := by decide +kernel
private theorem piece2959_0_428 : part store 2959 0 428 143 = true := by decide +kernel
private theorem piece2959_0_571 : rest store 2959 0 571 = true := by decide +kernel
private theorem frame2959 : portion store 2959 1 := (portion.one (i:=2959) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2959_0_0
(rest.prepend (a:=142) (n:=143) piece2959_0_142
(rest.prepend (a:=285) (n:=143) piece2959_0_285
(rest.prepend (a:=428) (n:=143) piece2959_0_428
piece2959_0_571))))) (by decide +kernel))
private theorem piece2960_0_0 : part store 2960 0 0 81 = true := by decide +kernel
private theorem piece2960_0_81 : rest store 2960 0 81 = true := by decide +kernel
private theorem frame2960 : portion store 2960 1 := (portion.one (i:=2960) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=81) piece2960_0_0
piece2960_0_81)) (by decide +kernel))
private theorem frame2961 : portion store 2961 1 := (portion.one (i:=2961) (n:=1) (tailChecks.one (show rest store 2961 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2962 : portion store 2962 1 := (portion.one (i:=2962) (n:=1) (tailChecks.one (show rest store 2962 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2963 : portion store 2963 1 := (portion.one (i:=2963) (n:=1) (tailChecks.one (show rest store 2963 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2964 : portion store 2964 1 := (portion.one (i:=2964) (n:=1) (tailChecks.one (show rest store 2964 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2965_0_0 : part store 2965 0 0 154 = true := by decide +kernel
private theorem piece2965_0_154 : part store 2965 0 154 154 = true := by decide +kernel
private theorem piece2965_0_308 : part store 2965 0 308 155 = true := by decide +kernel
private theorem piece2965_0_463 : part store 2965 0 463 154 = true := by decide +kernel
private theorem piece2965_0_617 : part store 2965 0 617 154 = true := by decide +kernel
private theorem piece2965_0_771 : rest store 2965 0 771 = true := by decide +kernel
private theorem frame2965 : portion store 2965 1 := (portion.one (i:=2965) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece2965_0_0
(rest.prepend (a:=154) (n:=154) piece2965_0_154
(rest.prepend (a:=308) (n:=155) piece2965_0_308
(rest.prepend (a:=463) (n:=154) piece2965_0_463
(rest.prepend (a:=617) (n:=154) piece2965_0_617
piece2965_0_771)))))) (by decide +kernel))
private theorem piece2966_0_0 : part store 2966 0 0 154 = true := by decide +kernel
private theorem piece2966_0_154 : part store 2966 0 154 154 = true := by decide +kernel
private theorem piece2966_0_308 : part store 2966 0 308 155 = true := by decide +kernel
private theorem piece2966_0_463 : part store 2966 0 463 154 = true := by decide +kernel
private theorem piece2966_0_617 : part store 2966 0 617 154 = true := by decide +kernel
private theorem piece2966_0_771 : rest store 2966 0 771 = true := by decide +kernel
private theorem frame2966 : portion store 2966 1 := (portion.one (i:=2966) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece2966_0_0
(rest.prepend (a:=154) (n:=154) piece2966_0_154
(rest.prepend (a:=308) (n:=155) piece2966_0_308
(rest.prepend (a:=463) (n:=154) piece2966_0_463
(rest.prepend (a:=617) (n:=154) piece2966_0_617
piece2966_0_771)))))) (by decide +kernel))
private theorem piece2967_0_0 : part store 2967 0 0 142 = true := by decide +kernel
private theorem piece2967_0_142 : part store 2967 0 142 142 = true := by decide +kernel
private theorem piece2967_0_284 : part store 2967 0 284 142 = true := by decide +kernel
private theorem piece2967_0_426 : part store 2967 0 426 143 = true := by decide +kernel
private theorem piece2967_0_569 : part store 2967 0 569 142 = true := by decide +kernel
private theorem piece2967_0_711 : part store 2967 0 711 142 = true := by decide +kernel
private theorem piece2967_0_853 : part store 2967 0 853 142 = true := by decide +kernel
private theorem piece2967_0_995 : rest store 2967 0 995 = true := by decide +kernel
private theorem frame2967 : portion store 2967 1 := (portion.one (i:=2967) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2967_0_0
(rest.prepend (a:=142) (n:=142) piece2967_0_142
(rest.prepend (a:=284) (n:=142) piece2967_0_284
(rest.prepend (a:=426) (n:=143) piece2967_0_426
(rest.prepend (a:=569) (n:=142) piece2967_0_569
(rest.prepend (a:=711) (n:=142) piece2967_0_711
(rest.prepend (a:=853) (n:=142) piece2967_0_853
piece2967_0_995)))))))) (by decide +kernel))
private theorem piece2968_0_0 : part store 2968 0 0 152 = true := by decide +kernel
private theorem piece2968_0_152 : part store 2968 0 152 153 = true := by decide +kernel
private theorem piece2968_0_305 : part store 2968 0 305 152 = true := by decide +kernel
private theorem piece2968_0_457 : part store 2968 0 457 153 = true := by decide +kernel
private theorem piece2968_0_610 : part store 2968 0 610 152 = true := by decide +kernel
private theorem piece2968_0_762 : rest store 2968 0 762 = true := by decide +kernel
private theorem frame2968 : portion store 2968 1 := (portion.one (i:=2968) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece2968_0_0
(rest.prepend (a:=152) (n:=153) piece2968_0_152
(rest.prepend (a:=305) (n:=152) piece2968_0_305
(rest.prepend (a:=457) (n:=153) piece2968_0_457
(rest.prepend (a:=610) (n:=152) piece2968_0_610
piece2968_0_762)))))) (by decide +kernel))
private theorem piece2969_0_0 : part store 2969 0 0 159 = true := by decide +kernel
private theorem piece2969_0_159 : part store 2969 0 159 160 = true := by decide +kernel
private theorem piece2969_0_319 : part store 2969 0 319 160 = true := by decide +kernel
private theorem piece2969_0_479 : rest store 2969 0 479 = true := by decide +kernel
private theorem frame2969 : portion store 2969 1 := (portion.one (i:=2969) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=159) piece2969_0_0
(rest.prepend (a:=159) (n:=160) piece2969_0_159
(rest.prepend (a:=319) (n:=160) piece2969_0_319
piece2969_0_479)))) (by decide +kernel))
private theorem piece2970_0_0 : part store 2970 0 0 158 = true := by decide +kernel
private theorem piece2970_0_158 : part store 2970 0 158 159 = true := by decide +kernel
private theorem piece2970_0_317 : part store 2970 0 317 159 = true := by decide +kernel
private theorem piece2970_0_476 : rest store 2970 0 476 = true := by decide +kernel
private theorem frame2970 : portion store 2970 1 := (portion.one (i:=2970) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=158) piece2970_0_0
(rest.prepend (a:=158) (n:=159) piece2970_0_158
(rest.prepend (a:=317) (n:=159) piece2970_0_317
piece2970_0_476)))) (by decide +kernel))
private theorem piece2971_0_0 : part store 2971 0 0 142 = true := by decide +kernel
private theorem piece2971_0_142 : part store 2971 0 142 143 = true := by decide +kernel
private theorem piece2971_0_285 : part store 2971 0 285 143 = true := by decide +kernel
private theorem piece2971_0_428 : part store 2971 0 428 143 = true := by decide +kernel
private theorem piece2971_0_571 : rest store 2971 0 571 = true := by decide +kernel
private theorem frame2971 : portion store 2971 1 := (portion.one (i:=2971) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2971_0_0
(rest.prepend (a:=142) (n:=143) piece2971_0_142
(rest.prepend (a:=285) (n:=143) piece2971_0_285
(rest.prepend (a:=428) (n:=143) piece2971_0_428
piece2971_0_571))))) (by decide +kernel))
private theorem piece2972_0_0 : part store 2972 0 0 142 = true := by decide +kernel
private theorem piece2972_0_142 : part store 2972 0 142 143 = true := by decide +kernel
private theorem piece2972_0_285 : part store 2972 0 285 143 = true := by decide +kernel
private theorem piece2972_0_428 : part store 2972 0 428 143 = true := by decide +kernel
private theorem piece2972_0_571 : rest store 2972 0 571 = true := by decide +kernel
private theorem frame2972 : portion store 2972 1 := (portion.one (i:=2972) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2972_0_0
(rest.prepend (a:=142) (n:=143) piece2972_0_142
(rest.prepend (a:=285) (n:=143) piece2972_0_285
(rest.prepend (a:=428) (n:=143) piece2972_0_428
piece2972_0_571))))) (by decide +kernel))
private theorem piece2973_0_0 : part store 2973 0 0 156 = true := by decide +kernel
private theorem piece2973_0_156 : part store 2973 0 156 156 = true := by decide +kernel
private theorem piece2973_0_312 : part store 2973 0 312 156 = true := by decide +kernel
private theorem piece2973_0_468 : part store 2973 0 468 156 = true := by decide +kernel
private theorem piece2973_0_624 : part store 2973 0 624 156 = true := by decide +kernel
private theorem piece2973_0_780 : rest store 2973 0 780 = true := by decide +kernel
private theorem frame2973 : portion store 2973 1 := (portion.one (i:=2973) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece2973_0_0
(rest.prepend (a:=156) (n:=156) piece2973_0_156
(rest.prepend (a:=312) (n:=156) piece2973_0_312
(rest.prepend (a:=468) (n:=156) piece2973_0_468
(rest.prepend (a:=624) (n:=156) piece2973_0_624
piece2973_0_780)))))) (by decide +kernel))
private theorem piece2974_0_0 : part store 2974 0 0 143 = true := by decide +kernel
private theorem piece2974_0_143 : part store 2974 0 143 144 = true := by decide +kernel
private theorem piece2974_0_287 : part store 2974 0 287 144 = true := by decide +kernel
private theorem piece2974_0_431 : part store 2974 0 431 144 = true := by decide +kernel
private theorem piece2974_0_575 : rest store 2974 0 575 = true := by decide +kernel
private theorem frame2974 : portion store 2974 1 := (portion.one (i:=2974) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece2974_0_0
(rest.prepend (a:=143) (n:=144) piece2974_0_143
(rest.prepend (a:=287) (n:=144) piece2974_0_287
(rest.prepend (a:=431) (n:=144) piece2974_0_431
piece2974_0_575))))) (by decide +kernel))
private theorem piece2975_0_0 : part store 2975 0 0 84 = true := by decide +kernel
private theorem piece2975_0_84 : rest store 2975 0 84 = true := by decide +kernel
private theorem frame2975 : portion store 2975 1 := (portion.one (i:=2975) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=84) piece2975_0_0
piece2975_0_84)) (by decide +kernel))
private theorem frame2976 : portion store 2976 1 := (portion.one (i:=2976) (n:=1) (tailChecks.one (show rest store 2976 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2977 : portion store 2977 1 := (portion.one (i:=2977) (n:=1) (tailChecks.one (show rest store 2977 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2978_0_0 : part store 2978 0 0 143 = true := by decide +kernel
private theorem piece2978_0_143 : part store 2978 0 143 144 = true := by decide +kernel
private theorem piece2978_0_287 : part store 2978 0 287 144 = true := by decide +kernel
private theorem piece2978_0_431 : part store 2978 0 431 144 = true := by decide +kernel
private theorem piece2978_0_575 : rest store 2978 0 575 = true := by decide +kernel
private theorem frame2978 : portion store 2978 1 := (portion.one (i:=2978) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece2978_0_0
(rest.prepend (a:=143) (n:=144) piece2978_0_143
(rest.prepend (a:=287) (n:=144) piece2978_0_287
(rest.prepend (a:=431) (n:=144) piece2978_0_431
piece2978_0_575))))) (by decide +kernel))
private theorem piece2979_0_0 : part store 2979 0 0 84 = true := by decide +kernel
private theorem piece2979_0_84 : rest store 2979 0 84 = true := by decide +kernel
private theorem frame2979 : portion store 2979 1 := (portion.one (i:=2979) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=84) piece2979_0_0
piece2979_0_84)) (by decide +kernel))
private theorem frame2980 : portion store 2980 1 := (portion.one (i:=2980) (n:=1) (tailChecks.one (show rest store 2980 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2981 : portion store 2981 1 := (portion.one (i:=2981) (n:=1) (tailChecks.one (show rest store 2981 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2982_0_0 : part store 2982 0 0 143 = true := by decide +kernel
private theorem piece2982_0_143 : part store 2982 0 143 144 = true := by decide +kernel
private theorem piece2982_0_287 : part store 2982 0 287 143 = true := by decide +kernel
private theorem piece2982_0_430 : part store 2982 0 430 144 = true := by decide +kernel
private theorem piece2982_0_574 : part store 2982 0 574 143 = true := by decide +kernel
private theorem piece2982_0_717 : part store 2982 0 717 144 = true := by decide +kernel
private theorem piece2982_0_861 : part store 2982 0 861 143 = true := by decide +kernel
private theorem piece2982_0_1004 : rest store 2982 0 1004 = true := by decide +kernel
private theorem frame2982 : portion store 2982 1 := (portion.one (i:=2982) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece2982_0_0
(rest.prepend (a:=143) (n:=144) piece2982_0_143
(rest.prepend (a:=287) (n:=143) piece2982_0_287
(rest.prepend (a:=430) (n:=144) piece2982_0_430
(rest.prepend (a:=574) (n:=143) piece2982_0_574
(rest.prepend (a:=717) (n:=144) piece2982_0_717
(rest.prepend (a:=861) (n:=143) piece2982_0_861
piece2982_0_1004)))))))) (by decide +kernel))
private theorem piece2983_0_0 : part store 2983 0 0 154 = true := by decide +kernel
private theorem piece2983_0_154 : part store 2983 0 154 154 = true := by decide +kernel
private theorem piece2983_0_308 : part store 2983 0 308 154 = true := by decide +kernel
private theorem piece2983_0_462 : part store 2983 0 462 154 = true := by decide +kernel
private theorem piece2983_0_616 : part store 2983 0 616 154 = true := by decide +kernel
private theorem piece2983_0_770 : rest store 2983 0 770 = true := by decide +kernel
private theorem frame2983 : portion store 2983 1 := (portion.one (i:=2983) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece2983_0_0
(rest.prepend (a:=154) (n:=154) piece2983_0_154
(rest.prepend (a:=308) (n:=154) piece2983_0_308
(rest.prepend (a:=462) (n:=154) piece2983_0_462
(rest.prepend (a:=616) (n:=154) piece2983_0_616
piece2983_0_770)))))) (by decide +kernel))
private theorem frame2984 : portion store 2984 1 := (portion.one (i:=2984) (n:=1) (tailChecks.one (show rest store 2984 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2985 : portion store 2985 1 := (portion.one (i:=2985) (n:=1) (tailChecks.one (show rest store 2985 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2986_0_0 : part store 2986 0 0 137 = true := by decide +kernel
private theorem piece2986_0_137 : part store 2986 0 137 137 = true := by decide +kernel
private theorem piece2986_0_274 : part store 2986 0 274 137 = true := by decide +kernel
private theorem piece2986_0_411 : part store 2986 0 411 137 = true := by decide +kernel
private theorem piece2986_0_548 : rest store 2986 0 548 = true := by decide +kernel
private theorem frame2986 : portion store 2986 1 := (portion.one (i:=2986) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=137) piece2986_0_0
(rest.prepend (a:=137) (n:=137) piece2986_0_137
(rest.prepend (a:=274) (n:=137) piece2986_0_274
(rest.prepend (a:=411) (n:=137) piece2986_0_411
piece2986_0_548))))) (by decide +kernel))
private theorem frame2987 : portion store 2987 1 := (portion.one (i:=2987) (n:=1) (tailChecks.one (show rest store 2987 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2988_0_0 : part store 2988 0 0 159 = true := by decide +kernel
private theorem piece2988_0_159 : part store 2988 0 159 159 = true := by decide +kernel
private theorem piece2988_0_318 : part store 2988 0 318 159 = true := by decide +kernel
private theorem piece2988_0_477 : rest store 2988 0 477 = true := by decide +kernel
private theorem frame2988 : portion store 2988 1 := (portion.one (i:=2988) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=159) piece2988_0_0
(rest.prepend (a:=159) (n:=159) piece2988_0_159
(rest.prepend (a:=318) (n:=159) piece2988_0_318
piece2988_0_477)))) (by decide +kernel))
private theorem frame2989 : portion store 2989 1 := (portion.one (i:=2989) (n:=1) (tailChecks.one (show rest store 2989 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2990_0_0 : part store 2990 0 0 159 = true := by decide +kernel
private theorem piece2990_0_159 : part store 2990 0 159 159 = true := by decide +kernel
private theorem piece2990_0_318 : part store 2990 0 318 159 = true := by decide +kernel
private theorem piece2990_0_477 : rest store 2990 0 477 = true := by decide +kernel
private theorem frame2990 : portion store 2990 1 := (portion.one (i:=2990) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=159) piece2990_0_0
(rest.prepend (a:=159) (n:=159) piece2990_0_159
(rest.prepend (a:=318) (n:=159) piece2990_0_318
piece2990_0_477)))) (by decide +kernel))
private theorem frame2991 : portion store 2991 1 := (portion.one (i:=2991) (n:=1) (tailChecks.one (show rest store 2991 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2992_0_0 : part store 2992 0 0 154 = true := by decide +kernel
private theorem piece2992_0_154 : part store 2992 0 154 154 = true := by decide +kernel
private theorem piece2992_0_308 : part store 2992 0 308 155 = true := by decide +kernel
private theorem piece2992_0_463 : part store 2992 0 463 154 = true := by decide +kernel
private theorem piece2992_0_617 : part store 2992 0 617 154 = true := by decide +kernel
private theorem piece2992_0_771 : rest store 2992 0 771 = true := by decide +kernel
private theorem frame2992 : portion store 2992 1 := (portion.one (i:=2992) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece2992_0_0
(rest.prepend (a:=154) (n:=154) piece2992_0_154
(rest.prepend (a:=308) (n:=155) piece2992_0_308
(rest.prepend (a:=463) (n:=154) piece2992_0_463
(rest.prepend (a:=617) (n:=154) piece2992_0_617
piece2992_0_771)))))) (by decide +kernel))
private theorem piece2993_0_0 : part store 2993 0 0 154 = true := by decide +kernel
private theorem piece2993_0_154 : part store 2993 0 154 154 = true := by decide +kernel
private theorem piece2993_0_308 : part store 2993 0 308 155 = true := by decide +kernel
private theorem piece2993_0_463 : part store 2993 0 463 154 = true := by decide +kernel
private theorem piece2993_0_617 : part store 2993 0 617 154 = true := by decide +kernel
private theorem piece2993_0_771 : rest store 2993 0 771 = true := by decide +kernel
private theorem frame2993 : portion store 2993 1 := (portion.one (i:=2993) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece2993_0_0
(rest.prepend (a:=154) (n:=154) piece2993_0_154
(rest.prepend (a:=308) (n:=155) piece2993_0_308
(rest.prepend (a:=463) (n:=154) piece2993_0_463
(rest.prepend (a:=617) (n:=154) piece2993_0_617
piece2993_0_771)))))) (by decide +kernel))
private theorem piece2994_0_0 : part store 2994 0 0 158 = true := by decide +kernel
private theorem piece2994_0_158 : part store 2994 0 158 159 = true := by decide +kernel
private theorem piece2994_0_317 : part store 2994 0 317 159 = true := by decide +kernel
private theorem piece2994_0_476 : rest store 2994 0 476 = true := by decide +kernel
private theorem frame2994 : portion store 2994 1 := (portion.one (i:=2994) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=158) piece2994_0_0
(rest.prepend (a:=158) (n:=159) piece2994_0_158
(rest.prepend (a:=317) (n:=159) piece2994_0_317
piece2994_0_476)))) (by decide +kernel))
private theorem frame2995 : portion store 2995 1 := (portion.one (i:=2995) (n:=1) (tailChecks.one (show rest store 2995 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2996 : portion store 2996 1 := (portion.one (i:=2996) (n:=1) (tailChecks.one (show rest store 2996 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2997 : portion store 2997 1 := (portion.one (i:=2997) (n:=1) (tailChecks.one (show rest store 2997 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2998 : portion store 2998 1 := (portion.one (i:=2998) (n:=1) (tailChecks.one (show rest store 2998 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2999_0_0 : part store 2999 0 0 154 = true := by decide +kernel
private theorem piece2999_0_154 : part store 2999 0 154 154 = true := by decide +kernel
private theorem piece2999_0_308 : part store 2999 0 308 154 = true := by decide +kernel
private theorem piece2999_0_462 : part store 2999 0 462 154 = true := by decide +kernel
private theorem piece2999_0_616 : part store 2999 0 616 154 = true := by decide +kernel
private theorem piece2999_0_770 : rest store 2999 0 770 = true := by decide +kernel
private theorem frame2999 : portion store 2999 1 := (portion.one (i:=2999) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece2999_0_0
(rest.prepend (a:=154) (n:=154) piece2999_0_154
(rest.prepend (a:=308) (n:=154) piece2999_0_308
(rest.prepend (a:=462) (n:=154) piece2999_0_462
(rest.prepend (a:=616) (n:=154) piece2999_0_616
piece2999_0_770)))))) (by decide +kernel))
private theorem piece3000_0_0 : part store 3000 0 0 143 = true := by decide +kernel
private theorem piece3000_0_143 : part store 3000 0 143 144 = true := by decide +kernel
private theorem piece3000_0_287 : part store 3000 0 287 143 = true := by decide +kernel
private theorem piece3000_0_430 : part store 3000 0 430 144 = true := by decide +kernel
private theorem piece3000_0_574 : part store 3000 0 574 143 = true := by decide +kernel
private theorem piece3000_0_717 : part store 3000 0 717 144 = true := by decide +kernel
private theorem piece3000_0_861 : part store 3000 0 861 143 = true := by decide +kernel
private theorem piece3000_0_1004 : rest store 3000 0 1004 = true := by decide +kernel
private theorem frame3000 : portion store 3000 1 := (portion.one (i:=3000) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece3000_0_0
(rest.prepend (a:=143) (n:=144) piece3000_0_143
(rest.prepend (a:=287) (n:=143) piece3000_0_287
(rest.prepend (a:=430) (n:=144) piece3000_0_430
(rest.prepend (a:=574) (n:=143) piece3000_0_574
(rest.prepend (a:=717) (n:=144) piece3000_0_717
(rest.prepend (a:=861) (n:=143) piece3000_0_861
piece3000_0_1004)))))))) (by decide +kernel))
private theorem piece3001_0_0 : part store 3001 0 0 154 = true := by decide +kernel
private theorem piece3001_0_154 : part store 3001 0 154 154 = true := by decide +kernel
private theorem piece3001_0_308 : part store 3001 0 308 154 = true := by decide +kernel
private theorem piece3001_0_462 : part store 3001 0 462 154 = true := by decide +kernel
private theorem piece3001_0_616 : part store 3001 0 616 154 = true := by decide +kernel
private theorem piece3001_0_770 : rest store 3001 0 770 = true := by decide +kernel
private theorem frame3001 : portion store 3001 1 := (portion.one (i:=3001) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece3001_0_0
(rest.prepend (a:=154) (n:=154) piece3001_0_154
(rest.prepend (a:=308) (n:=154) piece3001_0_308
(rest.prepend (a:=462) (n:=154) piece3001_0_462
(rest.prepend (a:=616) (n:=154) piece3001_0_616
piece3001_0_770)))))) (by decide +kernel))
private theorem piece3002_0_0 : part store 3002 0 0 141 = true := by decide +kernel
private theorem piece3002_0_141 : part store 3002 0 141 141 = true := by decide +kernel
private theorem piece3002_0_282 : part store 3002 0 282 141 = true := by decide +kernel
private theorem piece3002_0_423 : part store 3002 0 423 141 = true := by decide +kernel
private theorem piece3002_0_564 : rest store 3002 0 564 = true := by decide +kernel
private theorem frame3002 : portion store 3002 1 := (portion.one (i:=3002) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece3002_0_0
(rest.prepend (a:=141) (n:=141) piece3002_0_141
(rest.prepend (a:=282) (n:=141) piece3002_0_282
(rest.prepend (a:=423) (n:=141) piece3002_0_423
piece3002_0_564))))) (by decide +kernel))
private theorem frame3003 : portion store 3003 1 := (portion.one (i:=3003) (n:=1) (tailChecks.one (show rest store 3003 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3004 : portion store 3004 1 := (portion.one (i:=3004) (n:=1) (tailChecks.one (show rest store 3004 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3005 : portion store 3005 1 := (portion.one (i:=3005) (n:=1) (tailChecks.one (show rest store 3005 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3006_0_0 : part store 3006 0 0 154 = true := by decide +kernel
private theorem piece3006_0_154 : part store 3006 0 154 154 = true := by decide +kernel
private theorem piece3006_0_308 : part store 3006 0 308 155 = true := by decide +kernel
private theorem piece3006_0_463 : part store 3006 0 463 154 = true := by decide +kernel
private theorem piece3006_0_617 : part store 3006 0 617 154 = true := by decide +kernel
private theorem piece3006_0_771 : rest store 3006 0 771 = true := by decide +kernel
private theorem frame3006 : portion store 3006 1 := (portion.one (i:=3006) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece3006_0_0
(rest.prepend (a:=154) (n:=154) piece3006_0_154
(rest.prepend (a:=308) (n:=155) piece3006_0_308
(rest.prepend (a:=463) (n:=154) piece3006_0_463
(rest.prepend (a:=617) (n:=154) piece3006_0_617
piece3006_0_771)))))) (by decide +kernel))
private theorem piece3007_0_0 : part store 3007 0 0 111 = true := by decide +kernel
private theorem piece3007_0_111 : rest store 3007 0 111 = true := by decide +kernel
private theorem frame3007 : portion store 3007 1 := (portion.one (i:=3007) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=111) piece3007_0_0
piece3007_0_111)) (by decide +kernel))
private theorem piece3008_0_0 : part store 3008 0 0 156 = true := by decide +kernel
private theorem piece3008_0_156 : part store 3008 0 156 156 = true := by decide +kernel
private theorem piece3008_0_312 : part store 3008 0 312 156 = true := by decide +kernel
private theorem piece3008_0_468 : part store 3008 0 468 156 = true := by decide +kernel
private theorem piece3008_0_624 : part store 3008 0 624 156 = true := by decide +kernel
private theorem piece3008_0_780 : rest store 3008 0 780 = true := by decide +kernel
private theorem frame3008 : portion store 3008 1 := (portion.one (i:=3008) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece3008_0_0
(rest.prepend (a:=156) (n:=156) piece3008_0_156
(rest.prepend (a:=312) (n:=156) piece3008_0_312
(rest.prepend (a:=468) (n:=156) piece3008_0_468
(rest.prepend (a:=624) (n:=156) piece3008_0_624
piece3008_0_780)))))) (by decide +kernel))
private theorem piece3009_0_0 : part store 3009 0 0 124 = true := by decide +kernel
private theorem piece3009_0_124 : part store 3009 0 124 124 = true := by decide +kernel
private theorem piece3009_0_248 : part store 3009 0 248 124 = true := by decide +kernel
private theorem piece3009_0_372 : rest store 3009 0 372 = true := by decide +kernel
private theorem frame3009 : portion store 3009 1 := (portion.one (i:=3009) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=124) piece3009_0_0
(rest.prepend (a:=124) (n:=124) piece3009_0_124
(rest.prepend (a:=248) (n:=124) piece3009_0_248
piece3009_0_372)))) (by decide +kernel))
private theorem piece3010_0_0 : part store 3010 0 0 86 = true := by decide +kernel
private theorem piece3010_0_86 : rest store 3010 0 86 = true := by decide +kernel
private theorem frame3010 : portion store 3010 1 := (portion.one (i:=3010) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=86) piece3010_0_0
piece3010_0_86)) (by decide +kernel))
private theorem frame3011 : portion store 3011 1 := (portion.one (i:=3011) (n:=1) (tailChecks.one (show rest store 3011 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3012 : portion store 3012 1 := (portion.one (i:=3012) (n:=1) (tailChecks.one (show rest store 3012 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3013 : portion store 3013 1 := (portion.one (i:=3013) (n:=1) (tailChecks.one (show rest store 3013 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3014 : portion store 3014 1 := (portion.one (i:=3014) (n:=1) (tailChecks.one (show rest store 3014 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3015_0_0 : rest store 3015 0 0 = true := by decide +kernel
private theorem piece3015_1_0 : rest store 3015 1 0 = true := by decide +kernel
private theorem frame3015 : portion store 3015 1 := (portion.one (i:=3015) (n:=2) (tailChecks.join
(tailChecks.one piece3015_0_0)
(tailChecks.one piece3015_1_0)) (by decide +kernel))
private theorem frame3016 : portion store 3016 1 := (portion.one (i:=3016) (n:=1) (tailChecks.one (show rest store 3016 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3017 : portion store 3017 1 := (portion.one (i:=3017) (n:=1) (tailChecks.one (show rest store 3017 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3018 : portion store 3018 1 := (portion.one (i:=3018) (n:=1) (tailChecks.one (show rest store 3018 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3019_0_0 : part store 3019 0 0 109 = true := by decide +kernel
private theorem piece3019_0_109 : rest store 3019 0 109 = true := by decide +kernel
private theorem frame3019 : portion store 3019 1 := (portion.one (i:=3019) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=109) piece3019_0_0
piece3019_0_109)) (by decide +kernel))
private theorem frame3020 : portion store 3020 1 := (portion.one (i:=3020) (n:=1) (tailChecks.one (show rest store 3020 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3021 : portion store 3021 1 := (portion.one (i:=3021) (n:=1) (tailChecks.one (show rest store 3021 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3022_0_0 : part store 3022 0 0 109 = true := by decide +kernel
private theorem piece3022_0_109 : rest store 3022 0 109 = true := by decide +kernel
private theorem frame3022 : portion store 3022 1 := (portion.one (i:=3022) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=109) piece3022_0_0
piece3022_0_109)) (by decide +kernel))
private theorem frame3023 : portion store 3023 1 := (portion.one (i:=3023) (n:=1) (tailChecks.one (show rest store 3023 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3024 : portion store 3024 1 := (portion.one (i:=3024) (n:=1) (tailChecks.one (show rest store 3024 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3025 : portion store 3025 1 := (portion.one (i:=3025) (n:=1) (tailChecks.one (show rest store 3025 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3026 : portion store 3026 1 := (portion.one (i:=3026) (n:=1) (tailChecks.one (show rest store 3026 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3027 : portion store 3027 1 := (portion.one (i:=3027) (n:=1) (tailChecks.one (show rest store 3027 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame3028 : portion store 3028 1 := (portion.one (i:=3028) (n:=1) (tailChecks.one (show rest store 3028 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece3029_0_0 : part store 3029 0 0 147 = true := by decide +kernel
private theorem piece3029_0_147 : part store 3029 0 147 148 = true := by decide +kernel
private theorem piece3029_0_295 : part store 3029 0 295 148 = true := by decide +kernel
private theorem piece3029_0_443 : part store 3029 0 443 148 = true := by decide +kernel
private theorem piece3029_0_591 : part store 3029 0 591 148 = true := by decide +kernel
private theorem piece3029_0_739 : rest store 3029 0 739 = true := by decide +kernel
private theorem frame3029 : portion store 3029 1 := (portion.one (i:=3029) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=147) piece3029_0_0
(rest.prepend (a:=147) (n:=148) piece3029_0_147
(rest.prepend (a:=295) (n:=148) piece3029_0_295
(rest.prepend (a:=443) (n:=148) piece3029_0_443
(rest.prepend (a:=591) (n:=148) piece3029_0_591
piece3029_0_739)))))) (by decide +kernel))
private theorem piece3030_0_0 : part store 3030 0 0 147 = true := by decide +kernel
private theorem piece3030_0_147 : part store 3030 0 147 148 = true := by decide +kernel
private theorem piece3030_0_295 : part store 3030 0 295 148 = true := by decide +kernel
private theorem piece3030_0_443 : part store 3030 0 443 148 = true := by decide +kernel
private theorem piece3030_0_591 : part store 3030 0 591 148 = true := by decide +kernel
private theorem piece3030_0_739 : rest store 3030 0 739 = true := by decide +kernel
private theorem frame3030 : portion store 3030 1 := (portion.one (i:=3030) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=147) piece3030_0_0
(rest.prepend (a:=147) (n:=148) piece3030_0_147
(rest.prepend (a:=295) (n:=148) piece3030_0_295
(rest.prepend (a:=443) (n:=148) piece3030_0_443
(rest.prepend (a:=591) (n:=148) piece3030_0_591
piece3030_0_739)))))) (by decide +kernel))
theorem part55 : portion store 2959 72 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2959
frame2960)
(portion.join
frame2961
frame2962))
(portion.join
(portion.join
frame2963
frame2964)
(portion.join
frame2965
(portion.join
frame2966
frame2967))))
(portion.join
(portion.join
(portion.join
frame2968
frame2969)
(portion.join
frame2970
frame2971))
(portion.join
(portion.join
frame2972
frame2973)
(portion.join
frame2974
(portion.join
frame2975
frame2976)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2977
frame2978)
(portion.join
frame2979
frame2980))
(portion.join
(portion.join
frame2981
frame2982)
(portion.join
frame2983
(portion.join
frame2984
frame2985))))
(portion.join
(portion.join
(portion.join
frame2986
frame2987)
(portion.join
frame2988
frame2989))
(portion.join
(portion.join
frame2990
frame2991)
(portion.join
frame2992
(portion.join
frame2993
frame2994))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2995
frame2996)
(portion.join
frame2997
frame2998))
(portion.join
(portion.join
frame2999
frame3000)
(portion.join
frame3001
(portion.join
frame3002
frame3003))))
(portion.join
(portion.join
(portion.join
frame3004
frame3005)
(portion.join
frame3006
frame3007))
(portion.join
(portion.join
frame3008
frame3009)
(portion.join
frame3010
(portion.join
frame3011
frame3012)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame3013
frame3014)
(portion.join
frame3015
frame3016))
(portion.join
(portion.join
frame3017
frame3018)
(portion.join
frame3019
(portion.join
frame3020
frame3021))))
(portion.join
(portion.join
(portion.join
frame3022
frame3023)
(portion.join
frame3024
frame3025))
(portion.join
(portion.join
frame3026
frame3027)
(portion.join
frame3028
(portion.join
frame3029
frame3030)))))))
end SquareFreeLists.QueryBatch
