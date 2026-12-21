module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2640_0_0 : part store 2640 0 0 143 = true := by decide +kernel
private theorem piece2640_0_143 : part store 2640 0 143 144 = true := by decide +kernel
private theorem piece2640_0_287 : part store 2640 0 287 144 = true := by decide +kernel
private theorem piece2640_0_431 : part store 2640 0 431 144 = true := by decide +kernel
private theorem piece2640_0_575 : rest store 2640 0 575 = true := by decide +kernel
private theorem piece2640_1_0 : part store 2640 1 0 143 = true := by decide +kernel
private theorem piece2640_1_143 : part store 2640 1 143 144 = true := by decide +kernel
private theorem piece2640_1_287 : part store 2640 1 287 144 = true := by decide +kernel
private theorem piece2640_1_431 : part store 2640 1 431 144 = true := by decide +kernel
private theorem piece2640_1_575 : rest store 2640 1 575 = true := by decide +kernel
private theorem piece2640_2_0 : part store 2640 2 0 143 = true := by decide +kernel
private theorem piece2640_2_143 : part store 2640 2 143 144 = true := by decide +kernel
private theorem piece2640_2_287 : part store 2640 2 287 144 = true := by decide +kernel
private theorem piece2640_2_431 : part store 2640 2 431 144 = true := by decide +kernel
private theorem piece2640_2_575 : rest store 2640 2 575 = true := by decide +kernel
private theorem piece2640_3_0 : part store 2640 3 0 143 = true := by decide +kernel
private theorem piece2640_3_143 : part store 2640 3 143 144 = true := by decide +kernel
private theorem piece2640_3_287 : part store 2640 3 287 144 = true := by decide +kernel
private theorem piece2640_3_431 : part store 2640 3 431 144 = true := by decide +kernel
private theorem piece2640_3_575 : rest store 2640 3 575 = true := by decide +kernel
private theorem piece2640_4_0 : part store 2640 4 0 143 = true := by decide +kernel
private theorem piece2640_4_143 : part store 2640 4 143 144 = true := by decide +kernel
private theorem piece2640_4_287 : part store 2640 4 287 144 = true := by decide +kernel
private theorem piece2640_4_431 : part store 2640 4 431 144 = true := by decide +kernel
private theorem piece2640_4_575 : rest store 2640 4 575 = true := by decide +kernel
private theorem piece2640_5_0 : part store 2640 5 0 143 = true := by decide +kernel
private theorem piece2640_5_143 : part store 2640 5 143 144 = true := by decide +kernel
private theorem piece2640_5_287 : part store 2640 5 287 144 = true := by decide +kernel
private theorem piece2640_5_431 : part store 2640 5 431 144 = true := by decide +kernel
private theorem piece2640_5_575 : rest store 2640 5 575 = true := by decide +kernel
private theorem piece2640_6_0 : part store 2640 6 0 143 = true := by decide +kernel
private theorem piece2640_6_143 : part store 2640 6 143 144 = true := by decide +kernel
private theorem piece2640_6_287 : part store 2640 6 287 144 = true := by decide +kernel
private theorem piece2640_6_431 : part store 2640 6 431 144 = true := by decide +kernel
private theorem piece2640_6_575 : rest store 2640 6 575 = true := by decide +kernel
private theorem piece2640_7_0 : part store 2640 7 0 143 = true := by decide +kernel
private theorem piece2640_7_143 : part store 2640 7 143 144 = true := by decide +kernel
private theorem piece2640_7_287 : part store 2640 7 287 144 = true := by decide +kernel
private theorem piece2640_7_431 : part store 2640 7 431 144 = true := by decide +kernel
private theorem piece2640_7_575 : rest store 2640 7 575 = true := by decide +kernel
private theorem piece2640_8_0 : part store 2640 8 0 143 = true := by decide +kernel
private theorem piece2640_8_143 : part store 2640 8 143 144 = true := by decide +kernel
private theorem piece2640_8_287 : part store 2640 8 287 144 = true := by decide +kernel
private theorem piece2640_8_431 : part store 2640 8 431 144 = true := by decide +kernel
private theorem piece2640_8_575 : rest store 2640 8 575 = true := by decide +kernel
private theorem piece2640_9_0 : part store 2640 9 0 143 = true := by decide +kernel
private theorem piece2640_9_143 : part store 2640 9 143 144 = true := by decide +kernel
private theorem piece2640_9_287 : part store 2640 9 287 144 = true := by decide +kernel
private theorem piece2640_9_431 : part store 2640 9 431 144 = true := by decide +kernel
private theorem piece2640_9_575 : rest store 2640 9 575 = true := by decide +kernel
private theorem piece2640_10_0 : part store 2640 10 0 143 = true := by decide +kernel
private theorem piece2640_10_143 : part store 2640 10 143 144 = true := by decide +kernel
private theorem piece2640_10_287 : part store 2640 10 287 144 = true := by decide +kernel
private theorem piece2640_10_431 : part store 2640 10 431 144 = true := by decide +kernel
private theorem piece2640_10_575 : rest store 2640 10 575 = true := by decide +kernel
private theorem piece2640_11_0 : part store 2640 11 0 143 = true := by decide +kernel
private theorem piece2640_11_143 : part store 2640 11 143 144 = true := by decide +kernel
private theorem piece2640_11_287 : part store 2640 11 287 144 = true := by decide +kernel
private theorem piece2640_11_431 : part store 2640 11 431 144 = true := by decide +kernel
private theorem piece2640_11_575 : rest store 2640 11 575 = true := by decide +kernel
private theorem piece2640_12_0 : part store 2640 12 0 143 = true := by decide +kernel
private theorem piece2640_12_143 : part store 2640 12 143 144 = true := by decide +kernel
private theorem piece2640_12_287 : part store 2640 12 287 144 = true := by decide +kernel
private theorem piece2640_12_431 : part store 2640 12 431 144 = true := by decide +kernel
private theorem piece2640_12_575 : rest store 2640 12 575 = true := by decide +kernel
private theorem piece2640_13_0 : part store 2640 13 0 143 = true := by decide +kernel
private theorem piece2640_13_143 : part store 2640 13 143 144 = true := by decide +kernel
private theorem piece2640_13_287 : part store 2640 13 287 144 = true := by decide +kernel
private theorem piece2640_13_431 : part store 2640 13 431 144 = true := by decide +kernel
private theorem piece2640_13_575 : rest store 2640 13 575 = true := by decide +kernel
private theorem piece2640_14_0 : part store 2640 14 0 143 = true := by decide +kernel
private theorem piece2640_14_143 : part store 2640 14 143 144 = true := by decide +kernel
private theorem piece2640_14_287 : part store 2640 14 287 144 = true := by decide +kernel
private theorem piece2640_14_431 : part store 2640 14 431 144 = true := by decide +kernel
private theorem piece2640_14_575 : rest store 2640 14 575 = true := by decide +kernel
private theorem piece2640_15_0 : part store 2640 15 0 143 = true := by decide +kernel
private theorem piece2640_15_143 : part store 2640 15 143 144 = true := by decide +kernel
private theorem piece2640_15_287 : part store 2640 15 287 144 = true := by decide +kernel
private theorem piece2640_15_431 : part store 2640 15 431 144 = true := by decide +kernel
private theorem piece2640_15_575 : rest store 2640 15 575 = true := by decide +kernel
private theorem piece2640_16_0 : part store 2640 16 0 143 = true := by decide +kernel
private theorem piece2640_16_143 : part store 2640 16 143 144 = true := by decide +kernel
private theorem piece2640_16_287 : part store 2640 16 287 144 = true := by decide +kernel
private theorem piece2640_16_431 : part store 2640 16 431 144 = true := by decide +kernel
private theorem piece2640_16_575 : rest store 2640 16 575 = true := by decide +kernel
theorem part31 : portion store 2640 1 := (portion.one (i:=2640) (n:=17) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2640_0_0
(rest.prepend (a:=143) (n:=144) piece2640_0_143
(rest.prepend (a:=287) (n:=144) piece2640_0_287
(rest.prepend (a:=431) (n:=144) piece2640_0_431
piece2640_0_575)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2640_1_0
(rest.prepend (a:=143) (n:=144) piece2640_1_143
(rest.prepend (a:=287) (n:=144) piece2640_1_287
(rest.prepend (a:=431) (n:=144) piece2640_1_431
piece2640_1_575))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2640_2_0
(rest.prepend (a:=143) (n:=144) piece2640_2_143
(rest.prepend (a:=287) (n:=144) piece2640_2_287
(rest.prepend (a:=431) (n:=144) piece2640_2_431
piece2640_2_575)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2640_3_0
(rest.prepend (a:=143) (n:=144) piece2640_3_143
(rest.prepend (a:=287) (n:=144) piece2640_3_287
(rest.prepend (a:=431) (n:=144) piece2640_3_431
piece2640_3_575)))))))
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2640_4_0
(rest.prepend (a:=143) (n:=144) piece2640_4_143
(rest.prepend (a:=287) (n:=144) piece2640_4_287
(rest.prepend (a:=431) (n:=144) piece2640_4_431
piece2640_4_575)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2640_5_0
(rest.prepend (a:=143) (n:=144) piece2640_5_143
(rest.prepend (a:=287) (n:=144) piece2640_5_287
(rest.prepend (a:=431) (n:=144) piece2640_5_431
piece2640_5_575))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2640_6_0
(rest.prepend (a:=143) (n:=144) piece2640_6_143
(rest.prepend (a:=287) (n:=144) piece2640_6_287
(rest.prepend (a:=431) (n:=144) piece2640_6_431
piece2640_6_575)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2640_7_0
(rest.prepend (a:=143) (n:=144) piece2640_7_143
(rest.prepend (a:=287) (n:=144) piece2640_7_287
(rest.prepend (a:=431) (n:=144) piece2640_7_431
piece2640_7_575))))))))
(tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2640_8_0
(rest.prepend (a:=143) (n:=144) piece2640_8_143
(rest.prepend (a:=287) (n:=144) piece2640_8_287
(rest.prepend (a:=431) (n:=144) piece2640_8_431
piece2640_8_575)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2640_9_0
(rest.prepend (a:=143) (n:=144) piece2640_9_143
(rest.prepend (a:=287) (n:=144) piece2640_9_287
(rest.prepend (a:=431) (n:=144) piece2640_9_431
piece2640_9_575))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2640_10_0
(rest.prepend (a:=143) (n:=144) piece2640_10_143
(rest.prepend (a:=287) (n:=144) piece2640_10_287
(rest.prepend (a:=431) (n:=144) piece2640_10_431
piece2640_10_575)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2640_11_0
(rest.prepend (a:=143) (n:=144) piece2640_11_143
(rest.prepend (a:=287) (n:=144) piece2640_11_287
(rest.prepend (a:=431) (n:=144) piece2640_11_431
piece2640_11_575)))))))
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2640_12_0
(rest.prepend (a:=143) (n:=144) piece2640_12_143
(rest.prepend (a:=287) (n:=144) piece2640_12_287
(rest.prepend (a:=431) (n:=144) piece2640_12_431
piece2640_12_575)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2640_13_0
(rest.prepend (a:=143) (n:=144) piece2640_13_143
(rest.prepend (a:=287) (n:=144) piece2640_13_287
(rest.prepend (a:=431) (n:=144) piece2640_13_431
piece2640_13_575))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2640_14_0
(rest.prepend (a:=143) (n:=144) piece2640_14_143
(rest.prepend (a:=287) (n:=144) piece2640_14_287
(rest.prepend (a:=431) (n:=144) piece2640_14_431
piece2640_14_575)))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2640_15_0
(rest.prepend (a:=143) (n:=144) piece2640_15_143
(rest.prepend (a:=287) (n:=144) piece2640_15_287
(rest.prepend (a:=431) (n:=144) piece2640_15_431
piece2640_15_575)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2640_16_0
(rest.prepend (a:=143) (n:=144) piece2640_16_143
(rest.prepend (a:=287) (n:=144) piece2640_16_287
(rest.prepend (a:=431) (n:=144) piece2640_16_431
piece2640_16_575)))))))))) (by decide +kernel))
end SquareFreeLists.QueryBatch
