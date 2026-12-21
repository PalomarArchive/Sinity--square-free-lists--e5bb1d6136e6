module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2920_0_0 : part store 2920 0 0 141 = true := by decide +kernel
private theorem piece2920_0_141 : part store 2920 0 141 141 = true := by decide +kernel
private theorem piece2920_0_282 : part store 2920 0 282 141 = true := by decide +kernel
private theorem piece2920_0_423 : rest store 2920 0 423 = true := by decide +kernel
private theorem frame2920 : portion store 2920 1 := (portion.one (i:=2920) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2920_0_0
(rest.prepend (a:=141) (n:=141) piece2920_0_141
(rest.prepend (a:=282) (n:=141) piece2920_0_282
piece2920_0_423)))) (by decide +kernel))
private theorem piece2921_0_0 : part store 2921 0 0 130 = true := by decide +kernel
private theorem piece2921_0_130 : part store 2921 0 130 131 = true := by decide +kernel
private theorem piece2921_0_261 : rest store 2921 0 261 = true := by decide +kernel
private theorem frame2921 : portion store 2921 1 := (portion.one (i:=2921) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=130) piece2921_0_0
(rest.prepend (a:=130) (n:=131) piece2921_0_130
piece2921_0_261))) (by decide +kernel))
private theorem piece2922_0_0 : part store 2922 0 0 150 = true := by decide +kernel
private theorem piece2922_0_150 : rest store 2922 0 150 = true := by decide +kernel
private theorem frame2922 : portion store 2922 1 := (portion.one (i:=2922) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece2922_0_0
piece2922_0_150)) (by decide +kernel))
private theorem piece2923_0_0 : part store 2923 0 0 145 = true := by decide +kernel
private theorem piece2923_0_145 : part store 2923 0 145 145 = true := by decide +kernel
private theorem piece2923_0_290 : rest store 2923 0 290 = true := by decide +kernel
private theorem frame2923 : portion store 2923 1 := (portion.one (i:=2923) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece2923_0_0
(rest.prepend (a:=145) (n:=145) piece2923_0_145
piece2923_0_290))) (by decide +kernel))
private theorem frame2924 : portion store 2924 1 := (portion.one (i:=2924) (n:=1) (tailChecks.one (show rest store 2924 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2925 : portion store 2925 1 := (portion.one (i:=2925) (n:=1) (tailChecks.one (show rest store 2925 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2926 : portion store 2926 1 := (portion.one (i:=2926) (n:=1) (tailChecks.one (show rest store 2926 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2927_0_0 : part store 2927 0 0 147 = true := by decide +kernel
private theorem piece2927_0_147 : part store 2927 0 147 148 = true := by decide +kernel
private theorem piece2927_0_295 : part store 2927 0 295 148 = true := by decide +kernel
private theorem piece2927_0_443 : part store 2927 0 443 148 = true := by decide +kernel
private theorem piece2927_0_591 : part store 2927 0 591 148 = true := by decide +kernel
private theorem piece2927_0_739 : rest store 2927 0 739 = true := by decide +kernel
private theorem frame2927 : portion store 2927 1 := (portion.one (i:=2927) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=147) piece2927_0_0
(rest.prepend (a:=147) (n:=148) piece2927_0_147
(rest.prepend (a:=295) (n:=148) piece2927_0_295
(rest.prepend (a:=443) (n:=148) piece2927_0_443
(rest.prepend (a:=591) (n:=148) piece2927_0_591
piece2927_0_739)))))) (by decide +kernel))
private theorem piece2928_0_0 : part store 2928 0 0 145 = true := by decide +kernel
private theorem piece2928_0_145 : part store 2928 0 145 145 = true := by decide +kernel
private theorem piece2928_0_290 : part store 2928 0 290 145 = true := by decide +kernel
private theorem piece2928_0_435 : part store 2928 0 435 145 = true := by decide +kernel
private theorem piece2928_0_580 : part store 2928 0 580 145 = true := by decide +kernel
private theorem piece2928_0_725 : part store 2928 0 725 145 = true := by decide +kernel
private theorem piece2928_0_870 : part store 2928 0 870 145 = true := by decide +kernel
private theorem piece2928_0_1015 : rest store 2928 0 1015 = true := by decide +kernel
private theorem piece2928_1_0 : part store 2928 1 0 145 = true := by decide +kernel
private theorem piece2928_1_145 : part store 2928 1 145 145 = true := by decide +kernel
private theorem piece2928_1_290 : part store 2928 1 290 145 = true := by decide +kernel
private theorem piece2928_1_435 : part store 2928 1 435 145 = true := by decide +kernel
private theorem piece2928_1_580 : part store 2928 1 580 145 = true := by decide +kernel
private theorem piece2928_1_725 : part store 2928 1 725 145 = true := by decide +kernel
private theorem piece2928_1_870 : part store 2928 1 870 145 = true := by decide +kernel
private theorem piece2928_1_1015 : rest store 2928 1 1015 = true := by decide +kernel
private theorem frame2928 : portion store 2928 1 := (portion.one (i:=2928) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2928_0_0
(rest.prepend (a:=145) (n:=145) piece2928_0_145
(rest.prepend (a:=290) (n:=145) piece2928_0_290
(rest.prepend (a:=435) (n:=145) piece2928_0_435
(rest.prepend (a:=580) (n:=145) piece2928_0_580
(rest.prepend (a:=725) (n:=145) piece2928_0_725
(rest.prepend (a:=870) (n:=145) piece2928_0_870
piece2928_0_1015))))))))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece2928_1_0
(rest.prepend (a:=145) (n:=145) piece2928_1_145
(rest.prepend (a:=290) (n:=145) piece2928_1_290
(rest.prepend (a:=435) (n:=145) piece2928_1_435
(rest.prepend (a:=580) (n:=145) piece2928_1_580
(rest.prepend (a:=725) (n:=145) piece2928_1_725
(rest.prepend (a:=870) (n:=145) piece2928_1_870
piece2928_1_1015))))))))) (by decide +kernel))
private theorem piece2929_0_0 : part store 2929 0 0 156 = true := by decide +kernel
private theorem piece2929_0_156 : part store 2929 0 156 156 = true := by decide +kernel
private theorem piece2929_0_312 : part store 2929 0 312 156 = true := by decide +kernel
private theorem piece2929_0_468 : part store 2929 0 468 156 = true := by decide +kernel
private theorem piece2929_0_624 : part store 2929 0 624 156 = true := by decide +kernel
private theorem piece2929_0_780 : rest store 2929 0 780 = true := by decide +kernel
private theorem piece2929_1_0 : part store 2929 1 0 156 = true := by decide +kernel
private theorem piece2929_1_156 : part store 2929 1 156 156 = true := by decide +kernel
private theorem piece2929_1_312 : part store 2929 1 312 156 = true := by decide +kernel
private theorem piece2929_1_468 : part store 2929 1 468 156 = true := by decide +kernel
private theorem piece2929_1_624 : part store 2929 1 624 156 = true := by decide +kernel
private theorem piece2929_1_780 : rest store 2929 1 780 = true := by decide +kernel
private theorem frame2929 : portion store 2929 1 := (portion.one (i:=2929) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2929_0_0
(rest.prepend (a:=156) (n:=156) piece2929_0_156
(rest.prepend (a:=312) (n:=156) piece2929_0_312
(rest.prepend (a:=468) (n:=156) piece2929_0_468
(rest.prepend (a:=624) (n:=156) piece2929_0_624
piece2929_0_780))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2929_1_0
(rest.prepend (a:=156) (n:=156) piece2929_1_156
(rest.prepend (a:=312) (n:=156) piece2929_1_312
(rest.prepend (a:=468) (n:=156) piece2929_1_468
(rest.prepend (a:=624) (n:=156) piece2929_1_624
piece2929_1_780))))))) (by decide +kernel))
private theorem piece2930_0_0 : rest store 2930 0 0 = true := by decide +kernel
private theorem piece2930_1_0 : rest store 2930 1 0 = true := by decide +kernel
private theorem frame2930 : portion store 2930 1 := (portion.one (i:=2930) (n:=2) (tailChecks.join
(tailChecks.one piece2930_0_0)
(tailChecks.one piece2930_1_0)) (by decide +kernel))
private theorem piece2931_0_0 : rest store 2931 0 0 = true := by decide +kernel
private theorem piece2931_1_0 : rest store 2931 1 0 = true := by decide +kernel
private theorem frame2931 : portion store 2931 1 := (portion.one (i:=2931) (n:=2) (tailChecks.join
(tailChecks.one piece2931_0_0)
(tailChecks.one piece2931_1_0)) (by decide +kernel))
private theorem piece2932_0_0 : rest store 2932 0 0 = true := by decide +kernel
private theorem piece2932_1_0 : rest store 2932 1 0 = true := by decide +kernel
private theorem piece2932_2_0 : rest store 2932 2 0 = true := by decide +kernel
private theorem piece2932_3_0 : rest store 2932 3 0 = true := by decide +kernel
private theorem piece2932_4_0 : rest store 2932 4 0 = true := by decide +kernel
private theorem piece2932_5_0 : rest store 2932 5 0 = true := by decide +kernel
private theorem frame2932 : portion store 2932 1 := (portion.one (i:=2932) (n:=6) (tailChecks.join
(tailChecks.join
(tailChecks.one piece2932_0_0)
(tailChecks.join
(tailChecks.one piece2932_1_0)
(tailChecks.one piece2932_2_0)))
(tailChecks.join
(tailChecks.one piece2932_3_0)
(tailChecks.join
(tailChecks.one piece2932_4_0)
(tailChecks.one piece2932_5_0)))) (by decide +kernel))
private theorem piece2933_0_0 : part store 2933 0 0 147 = true := by decide +kernel
private theorem piece2933_0_147 : part store 2933 0 147 148 = true := by decide +kernel
private theorem piece2933_0_295 : part store 2933 0 295 148 = true := by decide +kernel
private theorem piece2933_0_443 : part store 2933 0 443 148 = true := by decide +kernel
private theorem piece2933_0_591 : part store 2933 0 591 148 = true := by decide +kernel
private theorem piece2933_0_739 : rest store 2933 0 739 = true := by decide +kernel
private theorem frame2933 : portion store 2933 1 := (portion.one (i:=2933) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=147) piece2933_0_0
(rest.prepend (a:=147) (n:=148) piece2933_0_147
(rest.prepend (a:=295) (n:=148) piece2933_0_295
(rest.prepend (a:=443) (n:=148) piece2933_0_443
(rest.prepend (a:=591) (n:=148) piece2933_0_591
piece2933_0_739)))))) (by decide +kernel))
theorem part51 : portion store 2920 14 := (portion.join
(portion.join
(portion.join
frame2920
(portion.join
frame2921
frame2922))
(portion.join
(portion.join
frame2923
frame2924)
(portion.join
frame2925
frame2926)))
(portion.join
(portion.join
frame2927
(portion.join
frame2928
frame2929))
(portion.join
(portion.join
frame2930
frame2931)
(portion.join
frame2932
frame2933))))
end SquareFreeLists.QueryBatch
