module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem frame2700 : portion store 2700 1 := (portion.one (i:=2700) (n:=1) (tailChecks.one (show rest store 2700 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2701 : portion store 2701 1 := (portion.one (i:=2701) (n:=1) (tailChecks.one (show rest store 2701 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2702 : portion store 2702 1 := (portion.one (i:=2702) (n:=1) (tailChecks.one (show rest store 2702 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2703_0_0 : part store 2703 0 0 132 = true := by decide +kernel
private theorem piece2703_0_132 : part store 2703 0 132 132 = true := by decide +kernel
private theorem piece2703_0_264 : rest store 2703 0 264 = true := by decide +kernel
private theorem frame2703 : portion store 2703 1 := (portion.one (i:=2703) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece2703_0_0
(rest.prepend (a:=132) (n:=132) piece2703_0_132
piece2703_0_264))) (by decide +kernel))
private theorem frame2704 : portion store 2704 1 := (portion.one (i:=2704) (n:=1) (tailChecks.one (show rest store 2704 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2705 : portion store 2705 1 := (portion.one (i:=2705) (n:=1) (tailChecks.one (show rest store 2705 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2706 : portion store 2706 1 := (portion.one (i:=2706) (n:=1) (tailChecks.one (show rest store 2706 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2707 : portion store 2707 1 := (portion.one (i:=2707) (n:=1) (tailChecks.one (show rest store 2707 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2708 : portion store 2708 1 := (portion.one (i:=2708) (n:=1) (tailChecks.one (show rest store 2708 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2709 : portion store 2709 1 := (portion.one (i:=2709) (n:=1) (tailChecks.one (show rest store 2709 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2710 : portion store 2710 1 := (portion.one (i:=2710) (n:=1) (tailChecks.one (show rest store 2710 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2711 : portion store 2711 1 := (portion.one (i:=2711) (n:=1) (tailChecks.one (show rest store 2711 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2712 : portion store 2712 1 := (portion.one (i:=2712) (n:=1) (tailChecks.one (show rest store 2712 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2713 : portion store 2713 1 := (portion.one (i:=2713) (n:=1) (tailChecks.one (show rest store 2713 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2714_0_0 : part store 2714 0 0 124 = true := by decide +kernel
private theorem piece2714_0_124 : part store 2714 0 124 124 = true := by decide +kernel
private theorem piece2714_0_248 : part store 2714 0 248 124 = true := by decide +kernel
private theorem piece2714_0_372 : rest store 2714 0 372 = true := by decide +kernel
private theorem frame2714 : portion store 2714 1 := (portion.one (i:=2714) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=124) piece2714_0_0
(rest.prepend (a:=124) (n:=124) piece2714_0_124
(rest.prepend (a:=248) (n:=124) piece2714_0_248
piece2714_0_372)))) (by decide +kernel))
private theorem piece2715_0_0 : part store 2715 0 0 156 = true := by decide +kernel
private theorem piece2715_0_156 : part store 2715 0 156 156 = true := by decide +kernel
private theorem piece2715_0_312 : part store 2715 0 312 157 = true := by decide +kernel
private theorem piece2715_0_469 : part store 2715 0 469 156 = true := by decide +kernel
private theorem piece2715_0_625 : part store 2715 0 625 156 = true := by decide +kernel
private theorem piece2715_0_781 : rest store 2715 0 781 = true := by decide +kernel
private theorem frame2715 : portion store 2715 1 := (portion.one (i:=2715) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece2715_0_0
(rest.prepend (a:=156) (n:=156) piece2715_0_156
(rest.prepend (a:=312) (n:=157) piece2715_0_312
(rest.prepend (a:=469) (n:=156) piece2715_0_469
(rest.prepend (a:=625) (n:=156) piece2715_0_625
piece2715_0_781)))))) (by decide +kernel))
private theorem piece2716_0_0 : part store 2716 0 0 85 = true := by decide +kernel
private theorem piece2716_0_85 : rest store 2716 0 85 = true := by decide +kernel
private theorem frame2716 : portion store 2716 1 := (portion.one (i:=2716) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece2716_0_0
piece2716_0_85)) (by decide +kernel))
private theorem piece2717_0_0 : part store 2717 0 0 145 = true := by decide +kernel
private theorem piece2717_0_145 : part store 2717 0 145 145 = true := by decide +kernel
private theorem piece2717_0_290 : rest store 2717 0 290 = true := by decide +kernel
private theorem frame2717 : portion store 2717 1 := (portion.one (i:=2717) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece2717_0_0
(rest.prepend (a:=145) (n:=145) piece2717_0_145
piece2717_0_290))) (by decide +kernel))
private theorem piece2718_0_0 : part store 2718 0 0 142 = true := by decide +kernel
private theorem piece2718_0_142 : part store 2718 0 142 142 = true := by decide +kernel
private theorem piece2718_0_284 : part store 2718 0 284 142 = true := by decide +kernel
private theorem piece2718_0_426 : rest store 2718 0 426 = true := by decide +kernel
private theorem frame2718 : portion store 2718 1 := (portion.one (i:=2718) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2718_0_0
(rest.prepend (a:=142) (n:=142) piece2718_0_142
(rest.prepend (a:=284) (n:=142) piece2718_0_284
piece2718_0_426)))) (by decide +kernel))
private theorem piece2719_0_0 : part store 2719 0 0 152 = true := by decide +kernel
private theorem piece2719_0_152 : rest store 2719 0 152 = true := by decide +kernel
private theorem frame2719 : portion store 2719 1 := (portion.one (i:=2719) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece2719_0_0
piece2719_0_152)) (by decide +kernel))
private theorem frame2720 : portion store 2720 1 := (portion.one (i:=2720) (n:=1) (tailChecks.one (show rest store 2720 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2721 : portion store 2721 1 := (portion.one (i:=2721) (n:=1) (tailChecks.one (show rest store 2721 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2722 : portion store 2722 1 := (portion.one (i:=2722) (n:=1) (tailChecks.one (show rest store 2722 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2723 : portion store 2723 1 := (portion.one (i:=2723) (n:=1) (tailChecks.one (show rest store 2723 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2724_0_0 : rest store 2724 0 0 = true := by decide +kernel
private theorem piece2724_1_0 : rest store 2724 1 0 = true := by decide +kernel
private theorem piece2724_2_0 : rest store 2724 2 0 = true := by decide +kernel
private theorem frame2724 : portion store 2724 1 := (portion.one (i:=2724) (n:=3) (tailChecks.join
(tailChecks.one piece2724_0_0)
(tailChecks.join
(tailChecks.one piece2724_1_0)
(tailChecks.one piece2724_2_0))) (by decide +kernel))
private theorem frame2725 : portion store 2725 1 := (portion.one (i:=2725) (n:=1) (tailChecks.one (show rest store 2725 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2726 : portion store 2726 1 := (portion.one (i:=2726) (n:=1) (tailChecks.one (show rest store 2726 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2727 : portion store 2727 1 := (portion.one (i:=2727) (n:=1) (tailChecks.one (show rest store 2727 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2728_0_0 : part store 2728 0 0 158 = true := by decide +kernel
private theorem piece2728_0_158 : part store 2728 0 158 159 = true := by decide +kernel
private theorem piece2728_0_317 : part store 2728 0 317 159 = true := by decide +kernel
private theorem piece2728_0_476 : rest store 2728 0 476 = true := by decide +kernel
private theorem frame2728 : portion store 2728 1 := (portion.one (i:=2728) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=158) piece2728_0_0
(rest.prepend (a:=158) (n:=159) piece2728_0_158
(rest.prepend (a:=317) (n:=159) piece2728_0_317
piece2728_0_476)))) (by decide +kernel))
private theorem piece2729_0_0 : part store 2729 0 0 143 = true := by decide +kernel
private theorem piece2729_0_143 : part store 2729 0 143 144 = true := by decide +kernel
private theorem piece2729_0_287 : part store 2729 0 287 143 = true := by decide +kernel
private theorem piece2729_0_430 : part store 2729 0 430 144 = true := by decide +kernel
private theorem piece2729_0_574 : part store 2729 0 574 144 = true := by decide +kernel
private theorem piece2729_0_718 : part store 2729 0 718 143 = true := by decide +kernel
private theorem piece2729_0_861 : part store 2729 0 861 144 = true := by decide +kernel
private theorem piece2729_0_1005 : rest store 2729 0 1005 = true := by decide +kernel
private theorem frame2729 : portion store 2729 1 := (portion.one (i:=2729) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece2729_0_0
(rest.prepend (a:=143) (n:=144) piece2729_0_143
(rest.prepend (a:=287) (n:=143) piece2729_0_287
(rest.prepend (a:=430) (n:=144) piece2729_0_430
(rest.prepend (a:=574) (n:=144) piece2729_0_574
(rest.prepend (a:=718) (n:=143) piece2729_0_718
(rest.prepend (a:=861) (n:=144) piece2729_0_861
piece2729_0_1005)))))))) (by decide +kernel))
private theorem piece2730_0_0 : part store 2730 0 0 154 = true := by decide +kernel
private theorem piece2730_0_154 : part store 2730 0 154 154 = true := by decide +kernel
private theorem piece2730_0_308 : part store 2730 0 308 155 = true := by decide +kernel
private theorem piece2730_0_463 : part store 2730 0 463 154 = true := by decide +kernel
private theorem piece2730_0_617 : part store 2730 0 617 154 = true := by decide +kernel
private theorem piece2730_0_771 : rest store 2730 0 771 = true := by decide +kernel
private theorem frame2730 : portion store 2730 1 := (portion.one (i:=2730) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece2730_0_0
(rest.prepend (a:=154) (n:=154) piece2730_0_154
(rest.prepend (a:=308) (n:=155) piece2730_0_308
(rest.prepend (a:=463) (n:=154) piece2730_0_463
(rest.prepend (a:=617) (n:=154) piece2730_0_617
piece2730_0_771)))))) (by decide +kernel))
private theorem piece2731_0_0 : part store 2731 0 0 153 = true := by decide +kernel
private theorem piece2731_0_153 : part store 2731 0 153 153 = true := by decide +kernel
private theorem piece2731_0_306 : part store 2731 0 306 153 = true := by decide +kernel
private theorem piece2731_0_459 : rest store 2731 0 459 = true := by decide +kernel
private theorem frame2731 : portion store 2731 1 := (portion.one (i:=2731) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=153) piece2731_0_0
(rest.prepend (a:=153) (n:=153) piece2731_0_153
(rest.prepend (a:=306) (n:=153) piece2731_0_306
piece2731_0_459)))) (by decide +kernel))
private theorem piece2732_0_0 : rest store 2732 0 0 = true := by decide +kernel
private theorem piece2732_1_0 : rest store 2732 1 0 = true := by decide +kernel
private theorem frame2732 : portion store 2732 1 := (portion.one (i:=2732) (n:=2) (tailChecks.join
(tailChecks.one piece2732_0_0)
(tailChecks.one piece2732_1_0)) (by decide +kernel))
private theorem frame2733 : portion store 2733 1 := (portion.one (i:=2733) (n:=1) (tailChecks.one (show rest store 2733 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2734_0_0 : rest store 2734 0 0 = true := by decide +kernel
private theorem piece2734_1_0 : rest store 2734 1 0 = true := by decide +kernel
private theorem frame2734 : portion store 2734 1 := (portion.one (i:=2734) (n:=2) (tailChecks.join
(tailChecks.one piece2734_0_0)
(tailChecks.one piece2734_1_0)) (by decide +kernel))
private theorem frame2735 : portion store 2735 1 := (portion.one (i:=2735) (n:=1) (tailChecks.one (show rest store 2735 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2736 : portion store 2736 1 := (portion.one (i:=2736) (n:=1) (tailChecks.one (show rest store 2736 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2737 : portion store 2737 1 := (portion.one (i:=2737) (n:=1) (tailChecks.one (show rest store 2737 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2738 : portion store 2738 1 := (portion.one (i:=2738) (n:=1) (tailChecks.one (show rest store 2738 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2739 : portion store 2739 1 := (portion.one (i:=2739) (n:=1) (tailChecks.one (show rest store 2739 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2740 : portion store 2740 1 := (portion.one (i:=2740) (n:=1) (tailChecks.one (show rest store 2740 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2741 : portion store 2741 1 := (portion.one (i:=2741) (n:=1) (tailChecks.one (show rest store 2741 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2742_0_0 : part store 2742 0 0 143 = true := by decide +kernel
private theorem piece2742_0_143 : part store 2742 0 143 144 = true := by decide +kernel
private theorem piece2742_0_287 : part store 2742 0 287 144 = true := by decide +kernel
private theorem piece2742_0_431 : part store 2742 0 431 144 = true := by decide +kernel
private theorem piece2742_0_575 : rest store 2742 0 575 = true := by decide +kernel
private theorem frame2742 : portion store 2742 1 := (portion.one (i:=2742) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece2742_0_0
(rest.prepend (a:=143) (n:=144) piece2742_0_143
(rest.prepend (a:=287) (n:=144) piece2742_0_287
(rest.prepend (a:=431) (n:=144) piece2742_0_431
piece2742_0_575))))) (by decide +kernel))
private theorem piece2743_0_0 : part store 2743 0 0 80 = true := by decide +kernel
private theorem piece2743_0_80 : rest store 2743 0 80 = true := by decide +kernel
private theorem frame2743 : portion store 2743 1 := (portion.one (i:=2743) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=80) piece2743_0_0
piece2743_0_80)) (by decide +kernel))
private theorem piece2744_0_0 : part store 2744 0 0 154 = true := by decide +kernel
private theorem piece2744_0_154 : part store 2744 0 154 154 = true := by decide +kernel
private theorem piece2744_0_308 : part store 2744 0 308 155 = true := by decide +kernel
private theorem piece2744_0_463 : part store 2744 0 463 154 = true := by decide +kernel
private theorem piece2744_0_617 : part store 2744 0 617 154 = true := by decide +kernel
private theorem piece2744_0_771 : rest store 2744 0 771 = true := by decide +kernel
private theorem frame2744 : portion store 2744 1 := (portion.one (i:=2744) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece2744_0_0
(rest.prepend (a:=154) (n:=154) piece2744_0_154
(rest.prepend (a:=308) (n:=155) piece2744_0_308
(rest.prepend (a:=463) (n:=154) piece2744_0_463
(rest.prepend (a:=617) (n:=154) piece2744_0_617
piece2744_0_771)))))) (by decide +kernel))
private theorem piece2745_0_0 : part store 2745 0 0 143 = true := by decide +kernel
private theorem piece2745_0_143 : part store 2745 0 143 144 = true := by decide +kernel
private theorem piece2745_0_287 : part store 2745 0 287 143 = true := by decide +kernel
private theorem piece2745_0_430 : part store 2745 0 430 144 = true := by decide +kernel
private theorem piece2745_0_574 : part store 2745 0 574 144 = true := by decide +kernel
private theorem piece2745_0_718 : part store 2745 0 718 143 = true := by decide +kernel
private theorem piece2745_0_861 : part store 2745 0 861 144 = true := by decide +kernel
private theorem piece2745_0_1005 : rest store 2745 0 1005 = true := by decide +kernel
private theorem frame2745 : portion store 2745 1 := (portion.one (i:=2745) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece2745_0_0
(rest.prepend (a:=143) (n:=144) piece2745_0_143
(rest.prepend (a:=287) (n:=143) piece2745_0_287
(rest.prepend (a:=430) (n:=144) piece2745_0_430
(rest.prepend (a:=574) (n:=144) piece2745_0_574
(rest.prepend (a:=718) (n:=143) piece2745_0_718
(rest.prepend (a:=861) (n:=144) piece2745_0_861
piece2745_0_1005)))))))) (by decide +kernel))
private theorem piece2746_0_0 : part store 2746 0 0 154 = true := by decide +kernel
private theorem piece2746_0_154 : part store 2746 0 154 154 = true := by decide +kernel
private theorem piece2746_0_308 : part store 2746 0 308 155 = true := by decide +kernel
private theorem piece2746_0_463 : part store 2746 0 463 154 = true := by decide +kernel
private theorem piece2746_0_617 : part store 2746 0 617 154 = true := by decide +kernel
private theorem piece2746_0_771 : rest store 2746 0 771 = true := by decide +kernel
private theorem frame2746 : portion store 2746 1 := (portion.one (i:=2746) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece2746_0_0
(rest.prepend (a:=154) (n:=154) piece2746_0_154
(rest.prepend (a:=308) (n:=155) piece2746_0_308
(rest.prepend (a:=463) (n:=154) piece2746_0_463
(rest.prepend (a:=617) (n:=154) piece2746_0_617
piece2746_0_771)))))) (by decide +kernel))
private theorem piece2747_0_0 : part store 2747 0 0 124 = true := by decide +kernel
private theorem piece2747_0_124 : part store 2747 0 124 124 = true := by decide +kernel
private theorem piece2747_0_248 : part store 2747 0 248 124 = true := by decide +kernel
private theorem piece2747_0_372 : rest store 2747 0 372 = true := by decide +kernel
private theorem frame2747 : portion store 2747 1 := (portion.one (i:=2747) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=124) piece2747_0_0
(rest.prepend (a:=124) (n:=124) piece2747_0_124
(rest.prepend (a:=248) (n:=124) piece2747_0_248
piece2747_0_372)))) (by decide +kernel))
private theorem piece2748_0_0 : part store 2748 0 0 81 = true := by decide +kernel
private theorem piece2748_0_81 : rest store 2748 0 81 = true := by decide +kernel
private theorem frame2748 : portion store 2748 1 := (portion.one (i:=2748) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=81) piece2748_0_0
piece2748_0_81)) (by decide +kernel))
private theorem frame2749 : portion store 2749 1 := (portion.one (i:=2749) (n:=1) (tailChecks.one (show rest store 2749 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2750 : portion store 2750 1 := (portion.one (i:=2750) (n:=1) (tailChecks.one (show rest store 2750 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2751_0_0 : part store 2751 0 0 81 = true := by decide +kernel
private theorem piece2751_0_81 : rest store 2751 0 81 = true := by decide +kernel
private theorem frame2751 : portion store 2751 1 := (portion.one (i:=2751) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=81) piece2751_0_0
piece2751_0_81)) (by decide +kernel))
private theorem frame2752 : portion store 2752 1 := (portion.one (i:=2752) (n:=1) (tailChecks.one (show rest store 2752 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2753 : portion store 2753 1 := (portion.one (i:=2753) (n:=1) (tailChecks.one (show rest store 2753 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2754_0_0 : part store 2754 0 0 131 = true := by decide +kernel
private theorem piece2754_0_131 : part store 2754 0 131 132 = true := by decide +kernel
private theorem piece2754_0_263 : part store 2754 0 263 132 = true := by decide +kernel
private theorem piece2754_0_395 : part store 2754 0 395 132 = true := by decide +kernel
private theorem piece2754_0_527 : rest store 2754 0 527 = true := by decide +kernel
private theorem frame2754 : portion store 2754 1 := (portion.one (i:=2754) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=131) piece2754_0_0
(rest.prepend (a:=131) (n:=132) piece2754_0_131
(rest.prepend (a:=263) (n:=132) piece2754_0_263
(rest.prepend (a:=395) (n:=132) piece2754_0_395
piece2754_0_527))))) (by decide +kernel))
private theorem piece2755_0_0 : part store 2755 0 0 148 = true := by decide +kernel
private theorem piece2755_0_148 : part store 2755 0 148 148 = true := by decide +kernel
private theorem piece2755_0_296 : part store 2755 0 296 148 = true := by decide +kernel
private theorem piece2755_0_444 : part store 2755 0 444 148 = true := by decide +kernel
private theorem piece2755_0_592 : part store 2755 0 592 148 = true := by decide +kernel
private theorem piece2755_0_740 : rest store 2755 0 740 = true := by decide +kernel
private theorem frame2755 : portion store 2755 1 := (portion.one (i:=2755) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=148) piece2755_0_0
(rest.prepend (a:=148) (n:=148) piece2755_0_148
(rest.prepend (a:=296) (n:=148) piece2755_0_296
(rest.prepend (a:=444) (n:=148) piece2755_0_444
(rest.prepend (a:=592) (n:=148) piece2755_0_592
piece2755_0_740)))))) (by decide +kernel))
private theorem piece2756_0_0 : part store 2756 0 0 148 = true := by decide +kernel
private theorem piece2756_0_148 : part store 2756 0 148 148 = true := by decide +kernel
private theorem piece2756_0_296 : part store 2756 0 296 148 = true := by decide +kernel
private theorem piece2756_0_444 : part store 2756 0 444 148 = true := by decide +kernel
private theorem piece2756_0_592 : part store 2756 0 592 148 = true := by decide +kernel
private theorem piece2756_0_740 : rest store 2756 0 740 = true := by decide +kernel
private theorem frame2756 : portion store 2756 1 := (portion.one (i:=2756) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=148) piece2756_0_0
(rest.prepend (a:=148) (n:=148) piece2756_0_148
(rest.prepend (a:=296) (n:=148) piece2756_0_296
(rest.prepend (a:=444) (n:=148) piece2756_0_444
(rest.prepend (a:=592) (n:=148) piece2756_0_592
piece2756_0_740)))))) (by decide +kernel))
private theorem piece2757_0_0 : part store 2757 0 0 154 = true := by decide +kernel
private theorem piece2757_0_154 : part store 2757 0 154 155 = true := by decide +kernel
private theorem piece2757_0_309 : part store 2757 0 309 154 = true := by decide +kernel
private theorem piece2757_0_463 : part store 2757 0 463 155 = true := by decide +kernel
private theorem piece2757_0_618 : part store 2757 0 618 154 = true := by decide +kernel
private theorem piece2757_0_772 : rest store 2757 0 772 = true := by decide +kernel
private theorem frame2757 : portion store 2757 1 := (portion.one (i:=2757) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece2757_0_0
(rest.prepend (a:=154) (n:=155) piece2757_0_154
(rest.prepend (a:=309) (n:=154) piece2757_0_309
(rest.prepend (a:=463) (n:=155) piece2757_0_463
(rest.prepend (a:=618) (n:=154) piece2757_0_618
piece2757_0_772)))))) (by decide +kernel))
private theorem frame2758 : portion store 2758 1 := (portion.one (i:=2758) (n:=1) (tailChecks.one (show rest store 2758 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2759_0_0 : part store 2759 0 0 154 = true := by decide +kernel
private theorem piece2759_0_154 : part store 2759 0 154 155 = true := by decide +kernel
private theorem piece2759_0_309 : part store 2759 0 309 154 = true := by decide +kernel
private theorem piece2759_0_463 : part store 2759 0 463 155 = true := by decide +kernel
private theorem piece2759_0_618 : part store 2759 0 618 154 = true := by decide +kernel
private theorem piece2759_0_772 : rest store 2759 0 772 = true := by decide +kernel
private theorem frame2759 : portion store 2759 1 := (portion.one (i:=2759) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece2759_0_0
(rest.prepend (a:=154) (n:=155) piece2759_0_154
(rest.prepend (a:=309) (n:=154) piece2759_0_309
(rest.prepend (a:=463) (n:=155) piece2759_0_463
(rest.prepend (a:=618) (n:=154) piece2759_0_618
piece2759_0_772)))))) (by decide +kernel))
private theorem frame2760 : portion store 2760 1 := (portion.one (i:=2760) (n:=1) (tailChecks.one (show rest store 2760 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2761_0_0 : part store 2761 0 0 132 = true := by decide +kernel
private theorem piece2761_0_132 : part store 2761 0 132 132 = true := by decide +kernel
private theorem piece2761_0_264 : part store 2761 0 264 132 = true := by decide +kernel
private theorem piece2761_0_396 : part store 2761 0 396 132 = true := by decide +kernel
private theorem piece2761_0_528 : rest store 2761 0 528 = true := by decide +kernel
private theorem frame2761 : portion store 2761 1 := (portion.one (i:=2761) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece2761_0_0
(rest.prepend (a:=132) (n:=132) piece2761_0_132
(rest.prepend (a:=264) (n:=132) piece2761_0_264
(rest.prepend (a:=396) (n:=132) piece2761_0_396
piece2761_0_528))))) (by decide +kernel))
private theorem piece2762_0_0 : part store 2762 0 0 142 = true := by decide +kernel
private theorem piece2762_0_142 : part store 2762 0 142 142 = true := by decide +kernel
private theorem piece2762_0_284 : part store 2762 0 284 143 = true := by decide +kernel
private theorem piece2762_0_427 : part store 2762 0 427 142 = true := by decide +kernel
private theorem piece2762_0_569 : part store 2762 0 569 142 = true := by decide +kernel
private theorem piece2762_0_711 : part store 2762 0 711 143 = true := by decide +kernel
private theorem piece2762_0_854 : part store 2762 0 854 142 = true := by decide +kernel
private theorem piece2762_0_996 : rest store 2762 0 996 = true := by decide +kernel
private theorem frame2762 : portion store 2762 1 := (portion.one (i:=2762) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2762_0_0
(rest.prepend (a:=142) (n:=142) piece2762_0_142
(rest.prepend (a:=284) (n:=143) piece2762_0_284
(rest.prepend (a:=427) (n:=142) piece2762_0_427
(rest.prepend (a:=569) (n:=142) piece2762_0_569
(rest.prepend (a:=711) (n:=143) piece2762_0_711
(rest.prepend (a:=854) (n:=142) piece2762_0_854
piece2762_0_996)))))))) (by decide +kernel))
private theorem piece2763_0_0 : part store 2763 0 0 152 = true := by decide +kernel
private theorem piece2763_0_152 : part store 2763 0 152 153 = true := by decide +kernel
private theorem piece2763_0_305 : part store 2763 0 305 153 = true := by decide +kernel
private theorem piece2763_0_458 : part store 2763 0 458 152 = true := by decide +kernel
private theorem piece2763_0_610 : part store 2763 0 610 153 = true := by decide +kernel
private theorem piece2763_0_763 : rest store 2763 0 763 = true := by decide +kernel
private theorem frame2763 : portion store 2763 1 := (portion.one (i:=2763) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece2763_0_0
(rest.prepend (a:=152) (n:=153) piece2763_0_152
(rest.prepend (a:=305) (n:=153) piece2763_0_305
(rest.prepend (a:=458) (n:=152) piece2763_0_458
(rest.prepend (a:=610) (n:=153) piece2763_0_610
piece2763_0_763)))))) (by decide +kernel))
private theorem piece2764_0_0 : part store 2764 0 0 158 = true := by decide +kernel
private theorem piece2764_0_158 : part store 2764 0 158 159 = true := by decide +kernel
private theorem piece2764_0_317 : part store 2764 0 317 159 = true := by decide +kernel
private theorem piece2764_0_476 : rest store 2764 0 476 = true := by decide +kernel
private theorem frame2764 : portion store 2764 1 := (portion.one (i:=2764) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=158) piece2764_0_0
(rest.prepend (a:=158) (n:=159) piece2764_0_158
(rest.prepend (a:=317) (n:=159) piece2764_0_317
piece2764_0_476)))) (by decide +kernel))
private theorem frame2765 : portion store 2765 1 := (portion.one (i:=2765) (n:=1) (tailChecks.one (show rest store 2765 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2766_0_0 : part store 2766 0 0 141 = true := by decide +kernel
private theorem piece2766_0_141 : part store 2766 0 141 141 = true := by decide +kernel
private theorem piece2766_0_282 : part store 2766 0 282 141 = true := by decide +kernel
private theorem piece2766_0_423 : part store 2766 0 423 141 = true := by decide +kernel
private theorem piece2766_0_564 : rest store 2766 0 564 = true := by decide +kernel
private theorem frame2766 : portion store 2766 1 := (portion.one (i:=2766) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2766_0_0
(rest.prepend (a:=141) (n:=141) piece2766_0_141
(rest.prepend (a:=282) (n:=141) piece2766_0_282
(rest.prepend (a:=423) (n:=141) piece2766_0_423
piece2766_0_564))))) (by decide +kernel))
private theorem piece2767_0_0 : part store 2767 0 0 81 = true := by decide +kernel
private theorem piece2767_0_81 : rest store 2767 0 81 = true := by decide +kernel
private theorem frame2767 : portion store 2767 1 := (portion.one (i:=2767) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=81) piece2767_0_0
piece2767_0_81)) (by decide +kernel))
private theorem frame2768 : portion store 2768 1 := (portion.one (i:=2768) (n:=1) (tailChecks.one (show rest store 2768 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2769 : portion store 2769 1 := (portion.one (i:=2769) (n:=1) (tailChecks.one (show rest store 2769 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2770 : portion store 2770 1 := (portion.one (i:=2770) (n:=1) (tailChecks.one (show rest store 2770 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2771 : portion store 2771 1 := (portion.one (i:=2771) (n:=1) (tailChecks.one (show rest store 2771 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2772 : portion store 2772 1 := (portion.one (i:=2772) (n:=1) (tailChecks.one (show rest store 2772 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2773 : portion store 2773 1 := (portion.one (i:=2773) (n:=1) (tailChecks.one (show rest store 2773 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2774_0_0 : part store 2774 0 0 152 = true := by decide +kernel
private theorem piece2774_0_152 : part store 2774 0 152 153 = true := by decide +kernel
private theorem piece2774_0_305 : part store 2774 0 305 153 = true := by decide +kernel
private theorem piece2774_0_458 : part store 2774 0 458 152 = true := by decide +kernel
private theorem piece2774_0_610 : part store 2774 0 610 153 = true := by decide +kernel
private theorem piece2774_0_763 : rest store 2774 0 763 = true := by decide +kernel
private theorem frame2774 : portion store 2774 1 := (portion.one (i:=2774) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece2774_0_0
(rest.prepend (a:=152) (n:=153) piece2774_0_152
(rest.prepend (a:=305) (n:=153) piece2774_0_305
(rest.prepend (a:=458) (n:=152) piece2774_0_458
(rest.prepend (a:=610) (n:=153) piece2774_0_610
piece2774_0_763)))))) (by decide +kernel))
private theorem piece2775_0_0 : part store 2775 0 0 143 = true := by decide +kernel
private theorem piece2775_0_143 : part store 2775 0 143 144 = true := by decide +kernel
private theorem piece2775_0_287 : part store 2775 0 287 144 = true := by decide +kernel
private theorem piece2775_0_431 : part store 2775 0 431 144 = true := by decide +kernel
private theorem piece2775_0_575 : rest store 2775 0 575 = true := by decide +kernel
private theorem frame2775 : portion store 2775 1 := (portion.one (i:=2775) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece2775_0_0
(rest.prepend (a:=143) (n:=144) piece2775_0_143
(rest.prepend (a:=287) (n:=144) piece2775_0_287
(rest.prepend (a:=431) (n:=144) piece2775_0_431
piece2775_0_575))))) (by decide +kernel))
private theorem piece2776_0_0 : part store 2776 0 0 104 = true := by decide +kernel
private theorem piece2776_0_104 : rest store 2776 0 104 = true := by decide +kernel
private theorem frame2776 : portion store 2776 1 := (portion.one (i:=2776) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=104) piece2776_0_0
piece2776_0_104)) (by decide +kernel))
private theorem frame2777 : portion store 2777 1 := (portion.one (i:=2777) (n:=1) (tailChecks.one (show rest store 2777 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2778_0_0 : part store 2778 0 0 143 = true := by decide +kernel
private theorem piece2778_0_143 : part store 2778 0 143 144 = true := by decide +kernel
private theorem piece2778_0_287 : part store 2778 0 287 144 = true := by decide +kernel
private theorem piece2778_0_431 : part store 2778 0 431 144 = true := by decide +kernel
private theorem piece2778_0_575 : rest store 2778 0 575 = true := by decide +kernel
private theorem frame2778 : portion store 2778 1 := (portion.one (i:=2778) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece2778_0_0
(rest.prepend (a:=143) (n:=144) piece2778_0_143
(rest.prepend (a:=287) (n:=144) piece2778_0_287
(rest.prepend (a:=431) (n:=144) piece2778_0_431
piece2778_0_575))))) (by decide +kernel))
private theorem frame2779 : portion store 2779 1 := (portion.one (i:=2779) (n:=1) (tailChecks.one (show rest store 2779 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2780 : portion store 2780 1 := (portion.one (i:=2780) (n:=1) (tailChecks.one (show rest store 2780 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2781 : portion store 2781 1 := (portion.one (i:=2781) (n:=1) (tailChecks.one (show rest store 2781 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2782 : portion store 2782 1 := (portion.one (i:=2782) (n:=1) (tailChecks.one (show rest store 2782 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2783 : portion store 2783 1 := (portion.one (i:=2783) (n:=1) (tailChecks.one (show rest store 2783 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2784 : portion store 2784 1 := (portion.one (i:=2784) (n:=1) (tailChecks.one (show rest store 2784 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2785_0_0 : part store 2785 0 0 152 = true := by decide +kernel
private theorem piece2785_0_152 : part store 2785 0 152 153 = true := by decide +kernel
private theorem piece2785_0_305 : part store 2785 0 305 153 = true := by decide +kernel
private theorem piece2785_0_458 : part store 2785 0 458 152 = true := by decide +kernel
private theorem piece2785_0_610 : part store 2785 0 610 153 = true := by decide +kernel
private theorem piece2785_0_763 : rest store 2785 0 763 = true := by decide +kernel
private theorem frame2785 : portion store 2785 1 := (portion.one (i:=2785) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece2785_0_0
(rest.prepend (a:=152) (n:=153) piece2785_0_152
(rest.prepend (a:=305) (n:=153) piece2785_0_305
(rest.prepend (a:=458) (n:=152) piece2785_0_458
(rest.prepend (a:=610) (n:=153) piece2785_0_610
piece2785_0_763)))))) (by decide +kernel))
private theorem piece2786_0_0 : part store 2786 0 0 142 = true := by decide +kernel
private theorem piece2786_0_142 : part store 2786 0 142 142 = true := by decide +kernel
private theorem piece2786_0_284 : part store 2786 0 284 143 = true := by decide +kernel
private theorem piece2786_0_427 : part store 2786 0 427 142 = true := by decide +kernel
private theorem piece2786_0_569 : part store 2786 0 569 142 = true := by decide +kernel
private theorem piece2786_0_711 : part store 2786 0 711 143 = true := by decide +kernel
private theorem piece2786_0_854 : part store 2786 0 854 142 = true := by decide +kernel
private theorem piece2786_0_996 : rest store 2786 0 996 = true := by decide +kernel
private theorem frame2786 : portion store 2786 1 := (portion.one (i:=2786) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2786_0_0
(rest.prepend (a:=142) (n:=142) piece2786_0_142
(rest.prepend (a:=284) (n:=143) piece2786_0_284
(rest.prepend (a:=427) (n:=142) piece2786_0_427
(rest.prepend (a:=569) (n:=142) piece2786_0_569
(rest.prepend (a:=711) (n:=143) piece2786_0_711
(rest.prepend (a:=854) (n:=142) piece2786_0_854
piece2786_0_996)))))))) (by decide +kernel))
private theorem piece2787_0_0 : part store 2787 0 0 152 = true := by decide +kernel
private theorem piece2787_0_152 : part store 2787 0 152 153 = true := by decide +kernel
private theorem piece2787_0_305 : part store 2787 0 305 153 = true := by decide +kernel
private theorem piece2787_0_458 : part store 2787 0 458 152 = true := by decide +kernel
private theorem piece2787_0_610 : part store 2787 0 610 153 = true := by decide +kernel
private theorem piece2787_0_763 : rest store 2787 0 763 = true := by decide +kernel
private theorem frame2787 : portion store 2787 1 := (portion.one (i:=2787) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece2787_0_0
(rest.prepend (a:=152) (n:=153) piece2787_0_152
(rest.prepend (a:=305) (n:=153) piece2787_0_305
(rest.prepend (a:=458) (n:=152) piece2787_0_458
(rest.prepend (a:=610) (n:=153) piece2787_0_610
piece2787_0_763)))))) (by decide +kernel))
private theorem piece2788_0_0 : part store 2788 0 0 158 = true := by decide +kernel
private theorem piece2788_0_158 : part store 2788 0 158 158 = true := by decide +kernel
private theorem piece2788_0_316 : rest store 2788 0 316 = true := by decide +kernel
private theorem frame2788 : portion store 2788 1 := (portion.one (i:=2788) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=158) piece2788_0_0
(rest.prepend (a:=158) (n:=158) piece2788_0_158
piece2788_0_316))) (by decide +kernel))
private theorem piece2789_0_0 : part store 2789 0 0 81 = true := by decide +kernel
private theorem piece2789_0_81 : rest store 2789 0 81 = true := by decide +kernel
private theorem frame2789 : portion store 2789 1 := (portion.one (i:=2789) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=81) piece2789_0_0
piece2789_0_81)) (by decide +kernel))
theorem part47 : portion store 2700 90 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2700
frame2701)
(portion.join
frame2702
(portion.join
frame2703
frame2704)))
(portion.join
(portion.join
frame2705
(portion.join
frame2706
frame2707))
(portion.join
frame2708
(portion.join
frame2709
frame2710))))
(portion.join
(portion.join
(portion.join
frame2711
frame2712)
(portion.join
frame2713
(portion.join
frame2714
frame2715)))
(portion.join
(portion.join
frame2716
(portion.join
frame2717
frame2718))
(portion.join
frame2719
(portion.join
frame2720
frame2721)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2722
frame2723)
(portion.join
frame2724
(portion.join
frame2725
frame2726)))
(portion.join
(portion.join
frame2727
(portion.join
frame2728
frame2729))
(portion.join
frame2730
(portion.join
frame2731
frame2732))))
(portion.join
(portion.join
(portion.join
frame2733
(portion.join
frame2734
frame2735))
(portion.join
frame2736
(portion.join
frame2737
frame2738)))
(portion.join
(portion.join
frame2739
(portion.join
frame2740
frame2741))
(portion.join
frame2742
(portion.join
frame2743
frame2744))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2745
frame2746)
(portion.join
frame2747
(portion.join
frame2748
frame2749)))
(portion.join
(portion.join
frame2750
(portion.join
frame2751
frame2752))
(portion.join
frame2753
(portion.join
frame2754
frame2755))))
(portion.join
(portion.join
(portion.join
frame2756
frame2757)
(portion.join
frame2758
(portion.join
frame2759
frame2760)))
(portion.join
(portion.join
frame2761
(portion.join
frame2762
frame2763))
(portion.join
frame2764
(portion.join
frame2765
frame2766)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2767
frame2768)
(portion.join
frame2769
(portion.join
frame2770
frame2771)))
(portion.join
(portion.join
frame2772
(portion.join
frame2773
frame2774))
(portion.join
frame2775
(portion.join
frame2776
frame2777))))
(portion.join
(portion.join
(portion.join
frame2778
(portion.join
frame2779
frame2780))
(portion.join
frame2781
(portion.join
frame2782
frame2783)))
(portion.join
(portion.join
frame2784
(portion.join
frame2785
frame2786))
(portion.join
frame2787
(portion.join
frame2788
frame2789)))))))
end SquareFreeLists.QueryBatch
