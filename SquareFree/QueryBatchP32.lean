module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2641_0_0 : part store 2641 0 0 86 = true := by decide +kernel
private theorem piece2641_0_86 : rest store 2641 0 86 = true := by decide +kernel
private theorem piece2641_1_0 : part store 2641 1 0 86 = true := by decide +kernel
private theorem piece2641_1_86 : rest store 2641 1 86 = true := by decide +kernel
private theorem piece2641_2_0 : part store 2641 2 0 86 = true := by decide +kernel
private theorem piece2641_2_86 : rest store 2641 2 86 = true := by decide +kernel
private theorem piece2641_3_0 : part store 2641 3 0 86 = true := by decide +kernel
private theorem piece2641_3_86 : rest store 2641 3 86 = true := by decide +kernel
private theorem piece2641_4_0 : part store 2641 4 0 86 = true := by decide +kernel
private theorem piece2641_4_86 : rest store 2641 4 86 = true := by decide +kernel
private theorem piece2641_5_0 : part store 2641 5 0 86 = true := by decide +kernel
private theorem piece2641_5_86 : rest store 2641 5 86 = true := by decide +kernel
private theorem piece2641_6_0 : part store 2641 6 0 86 = true := by decide +kernel
private theorem piece2641_6_86 : rest store 2641 6 86 = true := by decide +kernel
private theorem piece2641_7_0 : part store 2641 7 0 86 = true := by decide +kernel
private theorem piece2641_7_86 : rest store 2641 7 86 = true := by decide +kernel
private theorem piece2641_8_0 : part store 2641 8 0 86 = true := by decide +kernel
private theorem piece2641_8_86 : rest store 2641 8 86 = true := by decide +kernel
private theorem piece2641_9_0 : part store 2641 9 0 86 = true := by decide +kernel
private theorem piece2641_9_86 : rest store 2641 9 86 = true := by decide +kernel
private theorem piece2641_10_0 : part store 2641 10 0 86 = true := by decide +kernel
private theorem piece2641_10_86 : rest store 2641 10 86 = true := by decide +kernel
private theorem piece2641_11_0 : part store 2641 11 0 86 = true := by decide +kernel
private theorem piece2641_11_86 : rest store 2641 11 86 = true := by decide +kernel
private theorem piece2641_12_0 : part store 2641 12 0 86 = true := by decide +kernel
private theorem piece2641_12_86 : rest store 2641 12 86 = true := by decide +kernel
private theorem piece2641_13_0 : part store 2641 13 0 86 = true := by decide +kernel
private theorem piece2641_13_86 : rest store 2641 13 86 = true := by decide +kernel
private theorem piece2641_14_0 : part store 2641 14 0 86 = true := by decide +kernel
private theorem piece2641_14_86 : rest store 2641 14 86 = true := by decide +kernel
private theorem piece2641_15_0 : part store 2641 15 0 86 = true := by decide +kernel
private theorem piece2641_15_86 : rest store 2641 15 86 = true := by decide +kernel
private theorem piece2641_16_0 : part store 2641 16 0 86 = true := by decide +kernel
private theorem piece2641_16_86 : rest store 2641 16 86 = true := by decide +kernel
private theorem frame2641 : portion store 2641 1 := (portion.one (i:=2641) (n:=17) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2641_0_0
piece2641_0_86))
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2641_1_0
piece2641_1_86)))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2641_2_0
piece2641_2_86))
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2641_3_0
piece2641_3_86))))
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2641_4_0
piece2641_4_86))
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2641_5_0
piece2641_5_86)))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2641_6_0
piece2641_6_86))
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2641_7_0
piece2641_7_86)))))
(tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2641_8_0
piece2641_8_86))
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2641_9_0
piece2641_9_86)))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2641_10_0
piece2641_10_86))
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2641_11_0
piece2641_11_86))))
(tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2641_12_0
piece2641_12_86))
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2641_13_0
piece2641_13_86)))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2641_14_0
piece2641_14_86))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2641_15_0
piece2641_15_86))
(tailChecks.one (rest.prepend (a:=0) (n:=86) piece2641_16_0
piece2641_16_86))))))) (by decide +kernel))
private theorem piece2642_0_0 : rest store 2642 0 0 = true := by decide +kernel
private theorem piece2642_1_0 : rest store 2642 1 0 = true := by decide +kernel
private theorem piece2642_2_0 : rest store 2642 2 0 = true := by decide +kernel
private theorem piece2642_3_0 : rest store 2642 3 0 = true := by decide +kernel
private theorem frame2642 : portion store 2642 1 := (portion.one (i:=2642) (n:=4) (tailChecks.join
(tailChecks.join
(tailChecks.one piece2642_0_0)
(tailChecks.one piece2642_1_0))
(tailChecks.join
(tailChecks.one piece2642_2_0)
(tailChecks.one piece2642_3_0))) (by decide +kernel))
private theorem piece2643_0_0 : rest store 2643 0 0 = true := by decide +kernel
private theorem piece2643_1_0 : rest store 2643 1 0 = true := by decide +kernel
private theorem piece2643_2_0 : rest store 2643 2 0 = true := by decide +kernel
private theorem frame2643 : portion store 2643 1 := (portion.one (i:=2643) (n:=3) (tailChecks.join
(tailChecks.one piece2643_0_0)
(tailChecks.join
(tailChecks.one piece2643_1_0)
(tailChecks.one piece2643_2_0))) (by decide +kernel))
private theorem piece2644_0_0 : rest store 2644 0 0 = true := by decide +kernel
private theorem piece2644_1_0 : rest store 2644 1 0 = true := by decide +kernel
private theorem piece2644_2_0 : rest store 2644 2 0 = true := by decide +kernel
private theorem piece2644_3_0 : rest store 2644 3 0 = true := by decide +kernel
private theorem piece2644_4_0 : rest store 2644 4 0 = true := by decide +kernel
private theorem piece2644_5_0 : rest store 2644 5 0 = true := by decide +kernel
private theorem piece2644_6_0 : rest store 2644 6 0 = true := by decide +kernel
private theorem piece2644_7_0 : rest store 2644 7 0 = true := by decide +kernel
private theorem piece2644_8_0 : rest store 2644 8 0 = true := by decide +kernel
private theorem piece2644_9_0 : rest store 2644 9 0 = true := by decide +kernel
private theorem frame2644 : portion store 2644 1 := (portion.one (i:=2644) (n:=10) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece2644_0_0)
(tailChecks.one piece2644_1_0))
(tailChecks.join
(tailChecks.one piece2644_2_0)
(tailChecks.join
(tailChecks.one piece2644_3_0)
(tailChecks.one piece2644_4_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece2644_5_0)
(tailChecks.one piece2644_6_0))
(tailChecks.join
(tailChecks.one piece2644_7_0)
(tailChecks.join
(tailChecks.one piece2644_8_0)
(tailChecks.one piece2644_9_0))))) (by decide +kernel))
private theorem piece2645_0_0 : part store 2645 0 0 154 = true := by decide +kernel
private theorem piece2645_0_154 : part store 2645 0 154 154 = true := by decide +kernel
private theorem piece2645_0_308 : part store 2645 0 308 154 = true := by decide +kernel
private theorem piece2645_0_462 : part store 2645 0 462 154 = true := by decide +kernel
private theorem piece2645_0_616 : part store 2645 0 616 154 = true := by decide +kernel
private theorem piece2645_0_770 : rest store 2645 0 770 = true := by decide +kernel
private theorem frame2645 : portion store 2645 1 := (portion.one (i:=2645) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece2645_0_0
(rest.prepend (a:=154) (n:=154) piece2645_0_154
(rest.prepend (a:=308) (n:=154) piece2645_0_308
(rest.prepend (a:=462) (n:=154) piece2645_0_462
(rest.prepend (a:=616) (n:=154) piece2645_0_616
piece2645_0_770)))))) (by decide +kernel))
private theorem piece2646_0_0 : part store 2646 0 0 154 = true := by decide +kernel
private theorem piece2646_0_154 : part store 2646 0 154 154 = true := by decide +kernel
private theorem piece2646_0_308 : part store 2646 0 308 154 = true := by decide +kernel
private theorem piece2646_0_462 : part store 2646 0 462 154 = true := by decide +kernel
private theorem piece2646_0_616 : part store 2646 0 616 154 = true := by decide +kernel
private theorem piece2646_0_770 : rest store 2646 0 770 = true := by decide +kernel
private theorem frame2646 : portion store 2646 1 := (portion.one (i:=2646) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece2646_0_0
(rest.prepend (a:=154) (n:=154) piece2646_0_154
(rest.prepend (a:=308) (n:=154) piece2646_0_308
(rest.prepend (a:=462) (n:=154) piece2646_0_462
(rest.prepend (a:=616) (n:=154) piece2646_0_616
piece2646_0_770)))))) (by decide +kernel))
theorem part32 : portion store 2641 6 := (portion.join
(portion.join
frame2641
(portion.join
frame2642
frame2643))
(portion.join
frame2644
(portion.join
frame2645
frame2646)))
end SquareFreeLists.QueryBatch
