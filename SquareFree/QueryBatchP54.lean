module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2943_0_0 : part store 2943 0 0 145 = true := by decide +kernel
private theorem piece2943_0_145 : part store 2943 0 145 145 = true := by decide +kernel
private theorem piece2943_0_290 : part store 2943 0 290 145 = true := by decide +kernel
private theorem piece2943_0_435 : part store 2943 0 435 145 = true := by decide +kernel
private theorem piece2943_0_580 : part store 2943 0 580 145 = true := by decide +kernel
private theorem piece2943_0_725 : part store 2943 0 725 145 = true := by decide +kernel
private theorem piece2943_0_870 : part store 2943 0 870 145 = true := by decide +kernel
private theorem piece2943_0_1015 : rest store 2943 0 1015 = true := by decide +kernel
private theorem piece2943_1_0 : part store 2943 1 0 145 = true := by decide +kernel
private theorem piece2943_1_145 : part store 2943 1 145 145 = true := by decide +kernel
private theorem piece2943_1_290 : part store 2943 1 290 145 = true := by decide +kernel
private theorem piece2943_1_435 : part store 2943 1 435 145 = true := by decide +kernel
private theorem piece2943_1_580 : part store 2943 1 580 145 = true := by decide +kernel
private theorem piece2943_1_725 : part store 2943 1 725 145 = true := by decide +kernel
private theorem piece2943_1_870 : part store 2943 1 870 145 = true := by decide +kernel
private theorem piece2943_1_1015 : rest store 2943 1 1015 = true := by decide +kernel
private theorem frame2943 : portion store 2943 1 := (portion.one (i:=2943) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2943_0_0
(rest.prepend (a:=145) (n:=145) piece2943_0_145
(rest.prepend (a:=290) (n:=145) piece2943_0_290
(rest.prepend (a:=435) (n:=145) piece2943_0_435
(rest.prepend (a:=580) (n:=145) piece2943_0_580
(rest.prepend (a:=725) (n:=145) piece2943_0_725
(rest.prepend (a:=870) (n:=145) piece2943_0_870
piece2943_0_1015))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2943_1_0
(rest.prepend (a:=145) (n:=145) piece2943_1_145
(rest.prepend (a:=290) (n:=145) piece2943_1_290
(rest.prepend (a:=435) (n:=145) piece2943_1_435
(rest.prepend (a:=580) (n:=145) piece2943_1_580
(rest.prepend (a:=725) (n:=145) piece2943_1_725
(rest.prepend (a:=870) (n:=145) piece2943_1_870
piece2943_1_1015))))))))) (by decide +kernel))
private theorem piece2944_0_0 : rest store 2944 0 0 = true := by decide +kernel
private theorem piece2944_1_0 : rest store 2944 1 0 = true := by decide +kernel
private theorem frame2944 : portion store 2944 1 := (portion.one (i:=2944) (n:=2) (tailChecks.join
(tailChecks.one piece2944_0_0)
(tailChecks.one piece2944_1_0)) (by decide +kernel))
private theorem piece2945_0_0 : rest store 2945 0 0 = true := by decide +kernel
private theorem piece2945_1_0 : rest store 2945 1 0 = true := by decide +kernel
private theorem frame2945 : portion store 2945 1 := (portion.one (i:=2945) (n:=2) (tailChecks.join
(tailChecks.one piece2945_0_0)
(tailChecks.one piece2945_1_0)) (by decide +kernel))
private theorem piece2946_0_0 : rest store 2946 0 0 = true := by decide +kernel
private theorem piece2946_1_0 : rest store 2946 1 0 = true := by decide +kernel
private theorem piece2946_2_0 : rest store 2946 2 0 = true := by decide +kernel
private theorem piece2946_3_0 : rest store 2946 3 0 = true := by decide +kernel
private theorem piece2946_4_0 : rest store 2946 4 0 = true := by decide +kernel
private theorem frame2946 : portion store 2946 1 := (portion.one (i:=2946) (n:=5) (tailChecks.join
(tailChecks.join
(tailChecks.one piece2946_0_0)
(tailChecks.one piece2946_1_0))
(tailChecks.join
(tailChecks.one piece2946_2_0)
(tailChecks.join
(tailChecks.one piece2946_3_0)
(tailChecks.one piece2946_4_0)))) (by decide +kernel))
private theorem piece2947_0_0 : rest store 2947 0 0 = true := by decide +kernel
private theorem piece2947_1_0 : rest store 2947 1 0 = true := by decide +kernel
private theorem frame2947 : portion store 2947 1 := (portion.one (i:=2947) (n:=2) (tailChecks.join
(tailChecks.one piece2947_0_0)
(tailChecks.one piece2947_1_0)) (by decide +kernel))
private theorem piece2948_0_0 : part store 2948 0 0 156 = true := by decide +kernel
private theorem piece2948_0_156 : part store 2948 0 156 156 = true := by decide +kernel
private theorem piece2948_0_312 : part store 2948 0 312 156 = true := by decide +kernel
private theorem piece2948_0_468 : part store 2948 0 468 156 = true := by decide +kernel
private theorem piece2948_0_624 : part store 2948 0 624 156 = true := by decide +kernel
private theorem piece2948_0_780 : rest store 2948 0 780 = true := by decide +kernel
private theorem frame2948 : portion store 2948 1 := (portion.one (i:=2948) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece2948_0_0
(rest.prepend (a:=156) (n:=156) piece2948_0_156
(rest.prepend (a:=312) (n:=156) piece2948_0_312
(rest.prepend (a:=468) (n:=156) piece2948_0_468
(rest.prepend (a:=624) (n:=156) piece2948_0_624
piece2948_0_780)))))) (by decide +kernel))
private theorem piece2949_0_0 : part store 2949 0 0 145 = true := by decide +kernel
private theorem piece2949_0_145 : part store 2949 0 145 145 = true := by decide +kernel
private theorem piece2949_0_290 : part store 2949 0 290 145 = true := by decide +kernel
private theorem piece2949_0_435 : part store 2949 0 435 145 = true := by decide +kernel
private theorem piece2949_0_580 : part store 2949 0 580 145 = true := by decide +kernel
private theorem piece2949_0_725 : part store 2949 0 725 145 = true := by decide +kernel
private theorem piece2949_0_870 : part store 2949 0 870 145 = true := by decide +kernel
private theorem piece2949_0_1015 : rest store 2949 0 1015 = true := by decide +kernel
private theorem frame2949 : portion store 2949 1 := (portion.one (i:=2949) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece2949_0_0
(rest.prepend (a:=145) (n:=145) piece2949_0_145
(rest.prepend (a:=290) (n:=145) piece2949_0_290
(rest.prepend (a:=435) (n:=145) piece2949_0_435
(rest.prepend (a:=580) (n:=145) piece2949_0_580
(rest.prepend (a:=725) (n:=145) piece2949_0_725
(rest.prepend (a:=870) (n:=145) piece2949_0_870
piece2949_0_1015)))))))) (by decide +kernel))
private theorem piece2950_0_0 : part store 2950 0 0 156 = true := by decide +kernel
private theorem piece2950_0_156 : part store 2950 0 156 156 = true := by decide +kernel
private theorem piece2950_0_312 : part store 2950 0 312 156 = true := by decide +kernel
private theorem piece2950_0_468 : part store 2950 0 468 156 = true := by decide +kernel
private theorem piece2950_0_624 : part store 2950 0 624 156 = true := by decide +kernel
private theorem piece2950_0_780 : rest store 2950 0 780 = true := by decide +kernel
private theorem frame2950 : portion store 2950 1 := (portion.one (i:=2950) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece2950_0_0
(rest.prepend (a:=156) (n:=156) piece2950_0_156
(rest.prepend (a:=312) (n:=156) piece2950_0_312
(rest.prepend (a:=468) (n:=156) piece2950_0_468
(rest.prepend (a:=624) (n:=156) piece2950_0_624
piece2950_0_780)))))) (by decide +kernel))
private theorem piece2951_0_0 : part store 2951 0 0 142 = true := by decide +kernel
private theorem piece2951_0_142 : part store 2951 0 142 143 = true := by decide +kernel
private theorem piece2951_0_285 : part store 2951 0 285 143 = true := by decide +kernel
private theorem piece2951_0_428 : part store 2951 0 428 143 = true := by decide +kernel
private theorem piece2951_0_571 : rest store 2951 0 571 = true := by decide +kernel
private theorem frame2951 : portion store 2951 1 := (portion.one (i:=2951) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2951_0_0
(rest.prepend (a:=142) (n:=143) piece2951_0_142
(rest.prepend (a:=285) (n:=143) piece2951_0_285
(rest.prepend (a:=428) (n:=143) piece2951_0_428
piece2951_0_571))))) (by decide +kernel))
private theorem piece2952_0_0 : part store 2952 0 0 81 = true := by decide +kernel
private theorem piece2952_0_81 : rest store 2952 0 81 = true := by decide +kernel
private theorem piece2952_1_0 : part store 2952 1 0 81 = true := by decide +kernel
private theorem piece2952_1_81 : rest store 2952 1 81 = true := by decide +kernel
private theorem frame2952 : portion store 2952 1 := (portion.one (i:=2952) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=81) piece2952_0_0
piece2952_0_81))
(tailChecks.one (rest.prepend (a:=0) (n:=81) piece2952_1_0
piece2952_1_81))) (by decide +kernel))
private theorem frame2953 : portion store 2953 1 := (portion.one (i:=2953) (n:=1) (tailChecks.one (show rest store 2953 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2954 : portion store 2954 1 := (portion.one (i:=2954) (n:=1) (tailChecks.one (show rest store 2954 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2955 : portion store 2955 1 := (portion.one (i:=2955) (n:=1) (tailChecks.one (show rest store 2955 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2956_0_0 : part store 2956 0 0 156 = true := by decide +kernel
private theorem piece2956_0_156 : part store 2956 0 156 156 = true := by decide +kernel
private theorem piece2956_0_312 : part store 2956 0 312 156 = true := by decide +kernel
private theorem piece2956_0_468 : part store 2956 0 468 156 = true := by decide +kernel
private theorem piece2956_0_624 : part store 2956 0 624 156 = true := by decide +kernel
private theorem piece2956_0_780 : rest store 2956 0 780 = true := by decide +kernel
private theorem frame2956 : portion store 2956 1 := (portion.one (i:=2956) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece2956_0_0
(rest.prepend (a:=156) (n:=156) piece2956_0_156
(rest.prepend (a:=312) (n:=156) piece2956_0_312
(rest.prepend (a:=468) (n:=156) piece2956_0_468
(rest.prepend (a:=624) (n:=156) piece2956_0_624
piece2956_0_780)))))) (by decide +kernel))
private theorem piece2957_0_0 : part store 2957 0 0 145 = true := by decide +kernel
private theorem piece2957_0_145 : part store 2957 0 145 145 = true := by decide +kernel
private theorem piece2957_0_290 : part store 2957 0 290 145 = true := by decide +kernel
private theorem piece2957_0_435 : part store 2957 0 435 145 = true := by decide +kernel
private theorem piece2957_0_580 : part store 2957 0 580 145 = true := by decide +kernel
private theorem piece2957_0_725 : part store 2957 0 725 145 = true := by decide +kernel
private theorem piece2957_0_870 : part store 2957 0 870 145 = true := by decide +kernel
private theorem piece2957_0_1015 : rest store 2957 0 1015 = true := by decide +kernel
private theorem frame2957 : portion store 2957 1 := (portion.one (i:=2957) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece2957_0_0
(rest.prepend (a:=145) (n:=145) piece2957_0_145
(rest.prepend (a:=290) (n:=145) piece2957_0_290
(rest.prepend (a:=435) (n:=145) piece2957_0_435
(rest.prepend (a:=580) (n:=145) piece2957_0_580
(rest.prepend (a:=725) (n:=145) piece2957_0_725
(rest.prepend (a:=870) (n:=145) piece2957_0_870
piece2957_0_1015)))))))) (by decide +kernel))
private theorem piece2958_0_0 : part store 2958 0 0 156 = true := by decide +kernel
private theorem piece2958_0_156 : part store 2958 0 156 156 = true := by decide +kernel
private theorem piece2958_0_312 : part store 2958 0 312 156 = true := by decide +kernel
private theorem piece2958_0_468 : part store 2958 0 468 156 = true := by decide +kernel
private theorem piece2958_0_624 : part store 2958 0 624 156 = true := by decide +kernel
private theorem piece2958_0_780 : rest store 2958 0 780 = true := by decide +kernel
private theorem frame2958 : portion store 2958 1 := (portion.one (i:=2958) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece2958_0_0
(rest.prepend (a:=156) (n:=156) piece2958_0_156
(rest.prepend (a:=312) (n:=156) piece2958_0_312
(rest.prepend (a:=468) (n:=156) piece2958_0_468
(rest.prepend (a:=624) (n:=156) piece2958_0_624
piece2958_0_780)))))) (by decide +kernel))
theorem part54 : portion store 2943 16 := (portion.join
(portion.join
(portion.join
(portion.join
frame2943
frame2944)
(portion.join
frame2945
frame2946))
(portion.join
(portion.join
frame2947
frame2948)
(portion.join
frame2949
frame2950)))
(portion.join
(portion.join
(portion.join
frame2951
frame2952)
(portion.join
frame2953
frame2954))
(portion.join
(portion.join
frame2955
frame2956)
(portion.join
frame2957
frame2958))))
end SquareFreeLists.QueryBatch
