module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece270_0_0 : rest store 270 0 0 = true := by decide +kernel
private theorem piece270_1_0 : rest store 270 1 0 = true := by decide +kernel
private theorem piece270_2_0 : rest store 270 2 0 = true := by decide +kernel
private theorem piece270_3_0 : rest store 270 3 0 = true := by decide +kernel
private theorem piece270_4_0 : rest store 270 4 0 = true := by decide +kernel
private theorem piece270_5_0 : rest store 270 5 0 = true := by decide +kernel
private theorem piece270_6_0 : rest store 270 6 0 = true := by decide +kernel
private theorem piece270_7_0 : rest store 270 7 0 = true := by decide +kernel
private theorem piece270_8_0 : rest store 270 8 0 = true := by decide +kernel
private theorem piece270_9_0 : rest store 270 9 0 = true := by decide +kernel
private theorem frame270 : portion store 270 1 := (portion.one (i:=270) (n:=10) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece270_0_0)
(tailChecks.one piece270_1_0))
(tailChecks.join
(tailChecks.one piece270_2_0)
(tailChecks.join
(tailChecks.one piece270_3_0)
(tailChecks.one piece270_4_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece270_5_0)
(tailChecks.one piece270_6_0))
(tailChecks.join
(tailChecks.one piece270_7_0)
(tailChecks.join
(tailChecks.one piece270_8_0)
(tailChecks.one piece270_9_0))))) (by decide +kernel))
private theorem piece271_0_0 : rest store 271 0 0 = true := by decide +kernel
private theorem piece271_1_0 : rest store 271 1 0 = true := by decide +kernel
private theorem piece271_2_0 : rest store 271 2 0 = true := by decide +kernel
private theorem piece271_3_0 : rest store 271 3 0 = true := by decide +kernel
private theorem piece271_4_0 : rest store 271 4 0 = true := by decide +kernel
private theorem piece271_5_0 : rest store 271 5 0 = true := by decide +kernel
private theorem piece271_6_0 : rest store 271 6 0 = true := by decide +kernel
private theorem piece271_7_0 : rest store 271 7 0 = true := by decide +kernel
private theorem piece271_8_0 : rest store 271 8 0 = true := by decide +kernel
private theorem piece271_9_0 : rest store 271 9 0 = true := by decide +kernel
private theorem frame271 : portion store 271 1 := (portion.one (i:=271) (n:=10) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece271_0_0)
(tailChecks.one piece271_1_0))
(tailChecks.join
(tailChecks.one piece271_2_0)
(tailChecks.join
(tailChecks.one piece271_3_0)
(tailChecks.one piece271_4_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece271_5_0)
(tailChecks.one piece271_6_0))
(tailChecks.join
(tailChecks.one piece271_7_0)
(tailChecks.join
(tailChecks.one piece271_8_0)
(tailChecks.one piece271_9_0))))) (by decide +kernel))
private theorem piece272_0_0 : rest store 272 0 0 = true := by decide +kernel
private theorem piece272_1_0 : rest store 272 1 0 = true := by decide +kernel
private theorem piece272_2_0 : rest store 272 2 0 = true := by decide +kernel
private theorem piece272_3_0 : rest store 272 3 0 = true := by decide +kernel
private theorem piece272_4_0 : rest store 272 4 0 = true := by decide +kernel
private theorem piece272_5_0 : rest store 272 5 0 = true := by decide +kernel
private theorem piece272_6_0 : rest store 272 6 0 = true := by decide +kernel
private theorem piece272_7_0 : rest store 272 7 0 = true := by decide +kernel
private theorem piece272_8_0 : rest store 272 8 0 = true := by decide +kernel
private theorem piece272_9_0 : rest store 272 9 0 = true := by decide +kernel
private theorem frame272 : portion store 272 1 := (portion.one (i:=272) (n:=10) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece272_0_0)
(tailChecks.one piece272_1_0))
(tailChecks.join
(tailChecks.one piece272_2_0)
(tailChecks.join
(tailChecks.one piece272_3_0)
(tailChecks.one piece272_4_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece272_5_0)
(tailChecks.one piece272_6_0))
(tailChecks.join
(tailChecks.one piece272_7_0)
(tailChecks.join
(tailChecks.one piece272_8_0)
(tailChecks.one piece272_9_0))))) (by decide +kernel))
private theorem piece273_0_0 : rest store 273 0 0 = true := by decide +kernel
private theorem piece273_1_0 : rest store 273 1 0 = true := by decide +kernel
private theorem piece273_2_0 : rest store 273 2 0 = true := by decide +kernel
private theorem piece273_3_0 : rest store 273 3 0 = true := by decide +kernel
private theorem piece273_4_0 : rest store 273 4 0 = true := by decide +kernel
private theorem piece273_5_0 : rest store 273 5 0 = true := by decide +kernel
private theorem piece273_6_0 : rest store 273 6 0 = true := by decide +kernel
private theorem piece273_7_0 : rest store 273 7 0 = true := by decide +kernel
private theorem piece273_8_0 : rest store 273 8 0 = true := by decide +kernel
private theorem piece273_9_0 : rest store 273 9 0 = true := by decide +kernel
private theorem frame273 : portion store 273 1 := (portion.one (i:=273) (n:=10) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece273_0_0)
(tailChecks.one piece273_1_0))
(tailChecks.join
(tailChecks.one piece273_2_0)
(tailChecks.join
(tailChecks.one piece273_3_0)
(tailChecks.one piece273_4_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece273_5_0)
(tailChecks.one piece273_6_0))
(tailChecks.join
(tailChecks.one piece273_7_0)
(tailChecks.join
(tailChecks.one piece273_8_0)
(tailChecks.one piece273_9_0))))) (by decide +kernel))
private theorem piece274_0_0 : rest store 274 0 0 = true := by decide +kernel
private theorem piece274_1_0 : rest store 274 1 0 = true := by decide +kernel
private theorem piece274_2_0 : rest store 274 2 0 = true := by decide +kernel
private theorem piece274_3_0 : rest store 274 3 0 = true := by decide +kernel
private theorem piece274_4_0 : rest store 274 4 0 = true := by decide +kernel
private theorem piece274_5_0 : rest store 274 5 0 = true := by decide +kernel
private theorem piece274_6_0 : rest store 274 6 0 = true := by decide +kernel
private theorem piece274_7_0 : rest store 274 7 0 = true := by decide +kernel
private theorem piece274_8_0 : rest store 274 8 0 = true := by decide +kernel
private theorem piece274_9_0 : rest store 274 9 0 = true := by decide +kernel
private theorem frame274 : portion store 274 1 := (portion.one (i:=274) (n:=10) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece274_0_0)
(tailChecks.one piece274_1_0))
(tailChecks.join
(tailChecks.one piece274_2_0)
(tailChecks.join
(tailChecks.one piece274_3_0)
(tailChecks.one piece274_4_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece274_5_0)
(tailChecks.one piece274_6_0))
(tailChecks.join
(tailChecks.one piece274_7_0)
(tailChecks.join
(tailChecks.one piece274_8_0)
(tailChecks.one piece274_9_0))))) (by decide +kernel))
private theorem piece275_0_0 : rest store 275 0 0 = true := by decide +kernel
private theorem piece275_1_0 : rest store 275 1 0 = true := by decide +kernel
private theorem piece275_2_0 : rest store 275 2 0 = true := by decide +kernel
private theorem piece275_3_0 : rest store 275 3 0 = true := by decide +kernel
private theorem piece275_4_0 : rest store 275 4 0 = true := by decide +kernel
private theorem piece275_5_0 : rest store 275 5 0 = true := by decide +kernel
private theorem piece275_6_0 : rest store 275 6 0 = true := by decide +kernel
private theorem frame275 : portion store 275 1 := (portion.one (i:=275) (n:=7) (tailChecks.join
(tailChecks.join
(tailChecks.one piece275_0_0)
(tailChecks.join
(tailChecks.one piece275_1_0)
(tailChecks.one piece275_2_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece275_3_0)
(tailChecks.one piece275_4_0))
(tailChecks.join
(tailChecks.one piece275_5_0)
(tailChecks.one piece275_6_0)))) (by decide +kernel))
private theorem piece276_0_0 : rest store 276 0 0 = true := by decide +kernel
private theorem piece276_1_0 : rest store 276 1 0 = true := by decide +kernel
private theorem piece276_2_0 : rest store 276 2 0 = true := by decide +kernel
private theorem piece276_3_0 : rest store 276 3 0 = true := by decide +kernel
private theorem piece276_4_0 : rest store 276 4 0 = true := by decide +kernel
private theorem piece276_5_0 : rest store 276 5 0 = true := by decide +kernel
private theorem piece276_6_0 : rest store 276 6 0 = true := by decide +kernel
private theorem frame276 : portion store 276 1 := (portion.one (i:=276) (n:=7) (tailChecks.join
(tailChecks.join
(tailChecks.one piece276_0_0)
(tailChecks.join
(tailChecks.one piece276_1_0)
(tailChecks.one piece276_2_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece276_3_0)
(tailChecks.one piece276_4_0))
(tailChecks.join
(tailChecks.one piece276_5_0)
(tailChecks.one piece276_6_0)))) (by decide +kernel))
private theorem piece277_0_0 : rest store 277 0 0 = true := by decide +kernel
private theorem piece277_1_0 : rest store 277 1 0 = true := by decide +kernel
private theorem piece277_2_0 : rest store 277 2 0 = true := by decide +kernel
private theorem piece277_3_0 : rest store 277 3 0 = true := by decide +kernel
private theorem piece277_4_0 : rest store 277 4 0 = true := by decide +kernel
private theorem piece277_5_0 : rest store 277 5 0 = true := by decide +kernel
private theorem piece277_6_0 : rest store 277 6 0 = true := by decide +kernel
private theorem frame277 : portion store 277 1 := (portion.one (i:=277) (n:=7) (tailChecks.join
(tailChecks.join
(tailChecks.one piece277_0_0)
(tailChecks.join
(tailChecks.one piece277_1_0)
(tailChecks.one piece277_2_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece277_3_0)
(tailChecks.one piece277_4_0))
(tailChecks.join
(tailChecks.one piece277_5_0)
(tailChecks.one piece277_6_0)))) (by decide +kernel))
private theorem piece278_0_0 : rest store 278 0 0 = true := by decide +kernel
private theorem piece278_1_0 : rest store 278 1 0 = true := by decide +kernel
private theorem piece278_2_0 : rest store 278 2 0 = true := by decide +kernel
private theorem piece278_3_0 : rest store 278 3 0 = true := by decide +kernel
private theorem piece278_4_0 : rest store 278 4 0 = true := by decide +kernel
private theorem piece278_5_0 : rest store 278 5 0 = true := by decide +kernel
private theorem frame278 : portion store 278 1 := (portion.one (i:=278) (n:=6) (tailChecks.join
(tailChecks.join
(tailChecks.one piece278_0_0)
(tailChecks.join
(tailChecks.one piece278_1_0)
(tailChecks.one piece278_2_0)))
(tailChecks.join
(tailChecks.one piece278_3_0)
(tailChecks.join
(tailChecks.one piece278_4_0)
(tailChecks.one piece278_5_0)))) (by decide +kernel))
private theorem piece279_0_0 : rest store 279 0 0 = true := by decide +kernel
private theorem piece279_1_0 : rest store 279 1 0 = true := by decide +kernel
private theorem piece279_2_0 : rest store 279 2 0 = true := by decide +kernel
private theorem piece279_3_0 : rest store 279 3 0 = true := by decide +kernel
private theorem piece279_4_0 : rest store 279 4 0 = true := by decide +kernel
private theorem piece279_5_0 : rest store 279 5 0 = true := by decide +kernel
private theorem frame279 : portion store 279 1 := (portion.one (i:=279) (n:=6) (tailChecks.join
(tailChecks.join
(tailChecks.one piece279_0_0)
(tailChecks.join
(tailChecks.one piece279_1_0)
(tailChecks.one piece279_2_0)))
(tailChecks.join
(tailChecks.one piece279_3_0)
(tailChecks.join
(tailChecks.one piece279_4_0)
(tailChecks.one piece279_5_0)))) (by decide +kernel))
theorem part8 : portion store 270 10 := (portion.join
(portion.join
(portion.join
frame270
frame271)
(portion.join
frame272
(portion.join
frame273
frame274)))
(portion.join
(portion.join
frame275
frame276)
(portion.join
frame277
(portion.join
frame278
frame279))))
end SquareFreeLists.QueryBatch
