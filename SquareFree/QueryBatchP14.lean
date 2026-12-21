module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece1004_0_0 : rest store 1004 0 0 = true := by decide +kernel
private theorem piece1004_1_0 : rest store 1004 1 0 = true := by decide +kernel
private theorem piece1004_2_0 : rest store 1004 2 0 = true := by decide +kernel
private theorem piece1004_3_0 : rest store 1004 3 0 = true := by decide +kernel
private theorem piece1004_4_0 : rest store 1004 4 0 = true := by decide +kernel
private theorem piece1004_5_0 : rest store 1004 5 0 = true := by decide +kernel
private theorem piece1004_6_0 : rest store 1004 6 0 = true := by decide +kernel
private theorem piece1004_7_0 : rest store 1004 7 0 = true := by decide +kernel
private theorem frame1004 : portion store 1004 1 := (portion.one (i:=1004) (n:=8) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1004_0_0)
(tailChecks.one piece1004_1_0))
(tailChecks.join
(tailChecks.one piece1004_2_0)
(tailChecks.one piece1004_3_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1004_4_0)
(tailChecks.one piece1004_5_0))
(tailChecks.join
(tailChecks.one piece1004_6_0)
(tailChecks.one piece1004_7_0)))) (by decide +kernel))
private theorem piece1005_0_0 : rest store 1005 0 0 = true := by decide +kernel
private theorem piece1005_1_0 : rest store 1005 1 0 = true := by decide +kernel
private theorem piece1005_2_0 : rest store 1005 2 0 = true := by decide +kernel
private theorem piece1005_3_0 : rest store 1005 3 0 = true := by decide +kernel
private theorem piece1005_4_0 : rest store 1005 4 0 = true := by decide +kernel
private theorem piece1005_5_0 : rest store 1005 5 0 = true := by decide +kernel
private theorem piece1005_6_0 : rest store 1005 6 0 = true := by decide +kernel
private theorem frame1005 : portion store 1005 1 := (portion.one (i:=1005) (n:=7) (tailChecks.join
(tailChecks.join
(tailChecks.one piece1005_0_0)
(tailChecks.join
(tailChecks.one piece1005_1_0)
(tailChecks.one piece1005_2_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1005_3_0)
(tailChecks.one piece1005_4_0))
(tailChecks.join
(tailChecks.one piece1005_5_0)
(tailChecks.one piece1005_6_0)))) (by decide +kernel))
private theorem piece1006_0_0 : rest store 1006 0 0 = true := by decide +kernel
private theorem piece1006_1_0 : rest store 1006 1 0 = true := by decide +kernel
private theorem piece1006_2_0 : rest store 1006 2 0 = true := by decide +kernel
private theorem piece1006_3_0 : rest store 1006 3 0 = true := by decide +kernel
private theorem piece1006_4_0 : rest store 1006 4 0 = true := by decide +kernel
private theorem piece1006_5_0 : rest store 1006 5 0 = true := by decide +kernel
private theorem piece1006_6_0 : rest store 1006 6 0 = true := by decide +kernel
private theorem frame1006 : portion store 1006 1 := (portion.one (i:=1006) (n:=7) (tailChecks.join
(tailChecks.join
(tailChecks.one piece1006_0_0)
(tailChecks.join
(tailChecks.one piece1006_1_0)
(tailChecks.one piece1006_2_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1006_3_0)
(tailChecks.one piece1006_4_0))
(tailChecks.join
(tailChecks.one piece1006_5_0)
(tailChecks.one piece1006_6_0)))) (by decide +kernel))
private theorem piece1007_0_0 : rest store 1007 0 0 = true := by decide +kernel
private theorem piece1007_1_0 : rest store 1007 1 0 = true := by decide +kernel
private theorem piece1007_2_0 : rest store 1007 2 0 = true := by decide +kernel
private theorem piece1007_3_0 : rest store 1007 3 0 = true := by decide +kernel
private theorem piece1007_4_0 : rest store 1007 4 0 = true := by decide +kernel
private theorem piece1007_5_0 : rest store 1007 5 0 = true := by decide +kernel
private theorem piece1007_6_0 : rest store 1007 6 0 = true := by decide +kernel
private theorem frame1007 : portion store 1007 1 := (portion.one (i:=1007) (n:=7) (tailChecks.join
(tailChecks.join
(tailChecks.one piece1007_0_0)
(tailChecks.join
(tailChecks.one piece1007_1_0)
(tailChecks.one piece1007_2_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1007_3_0)
(tailChecks.one piece1007_4_0))
(tailChecks.join
(tailChecks.one piece1007_5_0)
(tailChecks.one piece1007_6_0)))) (by decide +kernel))
private theorem piece1008_0_0 : rest store 1008 0 0 = true := by decide +kernel
private theorem piece1008_1_0 : rest store 1008 1 0 = true := by decide +kernel
private theorem piece1008_2_0 : rest store 1008 2 0 = true := by decide +kernel
private theorem piece1008_3_0 : rest store 1008 3 0 = true := by decide +kernel
private theorem piece1008_4_0 : rest store 1008 4 0 = true := by decide +kernel
private theorem piece1008_5_0 : rest store 1008 5 0 = true := by decide +kernel
private theorem frame1008 : portion store 1008 1 := (portion.one (i:=1008) (n:=6) (tailChecks.join
(tailChecks.join
(tailChecks.one piece1008_0_0)
(tailChecks.join
(tailChecks.one piece1008_1_0)
(tailChecks.one piece1008_2_0)))
(tailChecks.join
(tailChecks.one piece1008_3_0)
(tailChecks.join
(tailChecks.one piece1008_4_0)
(tailChecks.one piece1008_5_0)))) (by decide +kernel))
private theorem piece1009_0_0 : rest store 1009 0 0 = true := by decide +kernel
private theorem piece1009_1_0 : rest store 1009 1 0 = true := by decide +kernel
private theorem frame1009 : portion store 1009 1 := (portion.one (i:=1009) (n:=2) (tailChecks.join
(tailChecks.one piece1009_0_0)
(tailChecks.one piece1009_1_0)) (by decide +kernel))
private theorem piece1010_0_0 : rest store 1010 0 0 = true := by decide +kernel
private theorem piece1010_1_0 : rest store 1010 1 0 = true := by decide +kernel
private theorem frame1010 : portion store 1010 1 := (portion.one (i:=1010) (n:=2) (tailChecks.join
(tailChecks.one piece1010_0_0)
(tailChecks.one piece1010_1_0)) (by decide +kernel))
private theorem frame1011 : portion store 1011 1 := (portion.one (i:=1011) (n:=1) (tailChecks.one (show rest store 1011 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1012_0_0 : rest store 1012 0 0 = true := by decide +kernel
private theorem piece1012_1_0 : rest store 1012 1 0 = true := by decide +kernel
private theorem piece1012_2_0 : rest store 1012 2 0 = true := by decide +kernel
private theorem piece1012_3_0 : rest store 1012 3 0 = true := by decide +kernel
private theorem piece1012_4_0 : rest store 1012 4 0 = true := by decide +kernel
private theorem piece1012_5_0 : rest store 1012 5 0 = true := by decide +kernel
private theorem piece1012_6_0 : rest store 1012 6 0 = true := by decide +kernel
private theorem piece1012_7_0 : rest store 1012 7 0 = true := by decide +kernel
private theorem piece1012_8_0 : rest store 1012 8 0 = true := by decide +kernel
private theorem frame1012 : portion store 1012 1 := (portion.one (i:=1012) (n:=9) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1012_0_0)
(tailChecks.one piece1012_1_0))
(tailChecks.join
(tailChecks.one piece1012_2_0)
(tailChecks.one piece1012_3_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1012_4_0)
(tailChecks.one piece1012_5_0))
(tailChecks.join
(tailChecks.one piece1012_6_0)
(tailChecks.join
(tailChecks.one piece1012_7_0)
(tailChecks.one piece1012_8_0))))) (by decide +kernel))
private theorem piece1013_0_0 : rest store 1013 0 0 = true := by decide +kernel
private theorem piece1013_1_0 : rest store 1013 1 0 = true := by decide +kernel
private theorem piece1013_2_0 : rest store 1013 2 0 = true := by decide +kernel
private theorem piece1013_3_0 : rest store 1013 3 0 = true := by decide +kernel
private theorem piece1013_4_0 : rest store 1013 4 0 = true := by decide +kernel
private theorem piece1013_5_0 : rest store 1013 5 0 = true := by decide +kernel
private theorem piece1013_6_0 : rest store 1013 6 0 = true := by decide +kernel
private theorem piece1013_7_0 : rest store 1013 7 0 = true := by decide +kernel
private theorem piece1013_8_0 : rest store 1013 8 0 = true := by decide +kernel
private theorem frame1013 : portion store 1013 1 := (portion.one (i:=1013) (n:=9) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1013_0_0)
(tailChecks.one piece1013_1_0))
(tailChecks.join
(tailChecks.one piece1013_2_0)
(tailChecks.one piece1013_3_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1013_4_0)
(tailChecks.one piece1013_5_0))
(tailChecks.join
(tailChecks.one piece1013_6_0)
(tailChecks.join
(tailChecks.one piece1013_7_0)
(tailChecks.one piece1013_8_0))))) (by decide +kernel))
private theorem piece1014_0_0 : rest store 1014 0 0 = true := by decide +kernel
private theorem piece1014_1_0 : rest store 1014 1 0 = true := by decide +kernel
private theorem piece1014_2_0 : rest store 1014 2 0 = true := by decide +kernel
private theorem piece1014_3_0 : rest store 1014 3 0 = true := by decide +kernel
private theorem piece1014_4_0 : rest store 1014 4 0 = true := by decide +kernel
private theorem piece1014_5_0 : rest store 1014 5 0 = true := by decide +kernel
private theorem piece1014_6_0 : rest store 1014 6 0 = true := by decide +kernel
private theorem piece1014_7_0 : rest store 1014 7 0 = true := by decide +kernel
private theorem piece1014_8_0 : rest store 1014 8 0 = true := by decide +kernel
private theorem frame1014 : portion store 1014 1 := (portion.one (i:=1014) (n:=9) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1014_0_0)
(tailChecks.one piece1014_1_0))
(tailChecks.join
(tailChecks.one piece1014_2_0)
(tailChecks.one piece1014_3_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1014_4_0)
(tailChecks.one piece1014_5_0))
(tailChecks.join
(tailChecks.one piece1014_6_0)
(tailChecks.join
(tailChecks.one piece1014_7_0)
(tailChecks.one piece1014_8_0))))) (by decide +kernel))
private theorem piece1015_0_0 : rest store 1015 0 0 = true := by decide +kernel
private theorem piece1015_1_0 : rest store 1015 1 0 = true := by decide +kernel
private theorem piece1015_2_0 : rest store 1015 2 0 = true := by decide +kernel
private theorem piece1015_3_0 : rest store 1015 3 0 = true := by decide +kernel
private theorem piece1015_4_0 : rest store 1015 4 0 = true := by decide +kernel
private theorem piece1015_5_0 : rest store 1015 5 0 = true := by decide +kernel
private theorem piece1015_6_0 : rest store 1015 6 0 = true := by decide +kernel
private theorem piece1015_7_0 : rest store 1015 7 0 = true := by decide +kernel
private theorem frame1015 : portion store 1015 1 := (portion.one (i:=1015) (n:=8) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1015_0_0)
(tailChecks.one piece1015_1_0))
(tailChecks.join
(tailChecks.one piece1015_2_0)
(tailChecks.one piece1015_3_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1015_4_0)
(tailChecks.one piece1015_5_0))
(tailChecks.join
(tailChecks.one piece1015_6_0)
(tailChecks.one piece1015_7_0)))) (by decide +kernel))
private theorem piece1016_0_0 : rest store 1016 0 0 = true := by decide +kernel
private theorem piece1016_1_0 : rest store 1016 1 0 = true := by decide +kernel
private theorem piece1016_2_0 : rest store 1016 2 0 = true := by decide +kernel
private theorem piece1016_3_0 : rest store 1016 3 0 = true := by decide +kernel
private theorem piece1016_4_0 : rest store 1016 4 0 = true := by decide +kernel
private theorem piece1016_5_0 : rest store 1016 5 0 = true := by decide +kernel
private theorem piece1016_6_0 : rest store 1016 6 0 = true := by decide +kernel
private theorem piece1016_7_0 : rest store 1016 7 0 = true := by decide +kernel
private theorem frame1016 : portion store 1016 1 := (portion.one (i:=1016) (n:=8) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1016_0_0)
(tailChecks.one piece1016_1_0))
(tailChecks.join
(tailChecks.one piece1016_2_0)
(tailChecks.one piece1016_3_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1016_4_0)
(tailChecks.one piece1016_5_0))
(tailChecks.join
(tailChecks.one piece1016_6_0)
(tailChecks.one piece1016_7_0)))) (by decide +kernel))
private theorem frame1017 : portion store 1017 1 := (portion.one (i:=1017) (n:=1) (tailChecks.one (show rest store 1017 0 0 = true from by decide +kernel)) (by decide +kernel))
theorem part14 : portion store 1004 14 := (portion.join
(portion.join
(portion.join
frame1004
(portion.join
frame1005
frame1006))
(portion.join
(portion.join
frame1007
frame1008)
(portion.join
frame1009
frame1010)))
(portion.join
(portion.join
frame1011
(portion.join
frame1012
frame1013))
(portion.join
(portion.join
frame1014
frame1015)
(portion.join
frame1016
frame1017))))
end SquareFreeLists.QueryBatch
