module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem frame2790 : portion store 2790 1 := (portion.one (i:=2790) (n:=1) (tailChecks.one (show rest store 2790 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2791 : portion store 2791 1 := (portion.one (i:=2791) (n:=1) (tailChecks.one (show rest store 2791 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2792 : portion store 2792 1 := (portion.one (i:=2792) (n:=1) (tailChecks.one (show rest store 2792 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2793 : portion store 2793 1 := (portion.one (i:=2793) (n:=1) (tailChecks.one (show rest store 2793 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2794 : portion store 2794 1 := (portion.one (i:=2794) (n:=1) (tailChecks.one (show rest store 2794 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2795 : portion store 2795 1 := (portion.one (i:=2795) (n:=1) (tailChecks.one (show rest store 2795 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2796 : portion store 2796 1 := (portion.one (i:=2796) (n:=1) (tailChecks.one (show rest store 2796 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2797 : portion store 2797 1 := (portion.one (i:=2797) (n:=1) (tailChecks.one (show rest store 2797 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2798 : portion store 2798 1 := (portion.one (i:=2798) (n:=1) (tailChecks.one (show rest store 2798 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2799 : portion store 2799 1 := (portion.one (i:=2799) (n:=1) (tailChecks.one (show rest store 2799 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2800_0_0 : part store 2800 0 0 142 = true := by decide +kernel
private theorem piece2800_0_142 : part store 2800 0 142 142 = true := by decide +kernel
private theorem piece2800_0_284 : part store 2800 0 284 143 = true := by decide +kernel
private theorem piece2800_0_427 : part store 2800 0 427 142 = true := by decide +kernel
private theorem piece2800_0_569 : part store 2800 0 569 142 = true := by decide +kernel
private theorem piece2800_0_711 : part store 2800 0 711 143 = true := by decide +kernel
private theorem piece2800_0_854 : part store 2800 0 854 142 = true := by decide +kernel
private theorem piece2800_0_996 : rest store 2800 0 996 = true := by decide +kernel
private theorem frame2800 : portion store 2800 1 := (portion.one (i:=2800) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2800_0_0
(rest.prepend (a:=142) (n:=142) piece2800_0_142
(rest.prepend (a:=284) (n:=143) piece2800_0_284
(rest.prepend (a:=427) (n:=142) piece2800_0_427
(rest.prepend (a:=569) (n:=142) piece2800_0_569
(rest.prepend (a:=711) (n:=143) piece2800_0_711
(rest.prepend (a:=854) (n:=142) piece2800_0_854
piece2800_0_996)))))))) (by decide +kernel))
private theorem piece2801_0_0 : part store 2801 0 0 152 = true := by decide +kernel
private theorem piece2801_0_152 : part store 2801 0 152 153 = true := by decide +kernel
private theorem piece2801_0_305 : part store 2801 0 305 153 = true := by decide +kernel
private theorem piece2801_0_458 : part store 2801 0 458 152 = true := by decide +kernel
private theorem piece2801_0_610 : part store 2801 0 610 153 = true := by decide +kernel
private theorem piece2801_0_763 : rest store 2801 0 763 = true := by decide +kernel
private theorem frame2801 : portion store 2801 1 := (portion.one (i:=2801) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece2801_0_0
(rest.prepend (a:=152) (n:=153) piece2801_0_152
(rest.prepend (a:=305) (n:=153) piece2801_0_305
(rest.prepend (a:=458) (n:=152) piece2801_0_458
(rest.prepend (a:=610) (n:=153) piece2801_0_610
piece2801_0_763)))))) (by decide +kernel))
private theorem piece2802_0_0 : part store 2802 0 0 137 = true := by decide +kernel
private theorem piece2802_0_137 : part store 2802 0 137 137 = true := by decide +kernel
private theorem piece2802_0_274 : part store 2802 0 274 137 = true := by decide +kernel
private theorem piece2802_0_411 : part store 2802 0 411 137 = true := by decide +kernel
private theorem piece2802_0_548 : rest store 2802 0 548 = true := by decide +kernel
private theorem frame2802 : portion store 2802 1 := (portion.one (i:=2802) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=137) piece2802_0_0
(rest.prepend (a:=137) (n:=137) piece2802_0_137
(rest.prepend (a:=274) (n:=137) piece2802_0_274
(rest.prepend (a:=411) (n:=137) piece2802_0_411
piece2802_0_548))))) (by decide +kernel))
private theorem piece2803_0_0 : part store 2803 0 0 141 = true := by decide +kernel
private theorem piece2803_0_141 : part store 2803 0 141 141 = true := by decide +kernel
private theorem piece2803_0_282 : part store 2803 0 282 141 = true := by decide +kernel
private theorem piece2803_0_423 : part store 2803 0 423 141 = true := by decide +kernel
private theorem piece2803_0_564 : rest store 2803 0 564 = true := by decide +kernel
private theorem frame2803 : portion store 2803 1 := (portion.one (i:=2803) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2803_0_0
(rest.prepend (a:=141) (n:=141) piece2803_0_141
(rest.prepend (a:=282) (n:=141) piece2803_0_282
(rest.prepend (a:=423) (n:=141) piece2803_0_423
piece2803_0_564))))) (by decide +kernel))
private theorem piece2804_0_0 : part store 2804 0 0 81 = true := by decide +kernel
private theorem piece2804_0_81 : rest store 2804 0 81 = true := by decide +kernel
private theorem frame2804 : portion store 2804 1 := (portion.one (i:=2804) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=81) piece2804_0_0
piece2804_0_81)) (by decide +kernel))
private theorem frame2805 : portion store 2805 1 := (portion.one (i:=2805) (n:=1) (tailChecks.one (show rest store 2805 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2806 : portion store 2806 1 := (portion.one (i:=2806) (n:=1) (tailChecks.one (show rest store 2806 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2807_0_0 : part store 2807 0 0 141 = true := by decide +kernel
private theorem piece2807_0_141 : part store 2807 0 141 141 = true := by decide +kernel
private theorem piece2807_0_282 : part store 2807 0 282 141 = true := by decide +kernel
private theorem piece2807_0_423 : part store 2807 0 423 141 = true := by decide +kernel
private theorem piece2807_0_564 : rest store 2807 0 564 = true := by decide +kernel
private theorem frame2807 : portion store 2807 1 := (portion.one (i:=2807) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2807_0_0
(rest.prepend (a:=141) (n:=141) piece2807_0_141
(rest.prepend (a:=282) (n:=141) piece2807_0_282
(rest.prepend (a:=423) (n:=141) piece2807_0_423
piece2807_0_564))))) (by decide +kernel))
private theorem frame2808 : portion store 2808 1 := (portion.one (i:=2808) (n:=1) (tailChecks.one (show rest store 2808 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2809 : portion store 2809 1 := (portion.one (i:=2809) (n:=1) (tailChecks.one (show rest store 2809 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2810 : portion store 2810 1 := (portion.one (i:=2810) (n:=1) (tailChecks.one (show rest store 2810 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2811 : portion store 2811 1 := (portion.one (i:=2811) (n:=1) (tailChecks.one (show rest store 2811 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2812 : portion store 2812 1 := (portion.one (i:=2812) (n:=1) (tailChecks.one (show rest store 2812 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2813 : portion store 2813 1 := (portion.one (i:=2813) (n:=1) (tailChecks.one (show rest store 2813 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2814 : portion store 2814 1 := (portion.one (i:=2814) (n:=1) (tailChecks.one (show rest store 2814 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2815 : portion store 2815 1 := (portion.one (i:=2815) (n:=1) (tailChecks.one (show rest store 2815 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2816 : portion store 2816 1 := (portion.one (i:=2816) (n:=1) (tailChecks.one (show rest store 2816 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2817 : portion store 2817 1 := (portion.one (i:=2817) (n:=1) (tailChecks.one (show rest store 2817 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2818 : portion store 2818 1 := (portion.one (i:=2818) (n:=1) (tailChecks.one (show rest store 2818 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2819_0_0 : part store 2819 0 0 160 = true := by decide +kernel
private theorem piece2819_0_160 : part store 2819 0 160 160 = true := by decide +kernel
private theorem piece2819_0_320 : part store 2819 0 320 160 = true := by decide +kernel
private theorem piece2819_0_480 : part store 2819 0 480 160 = true := by decide +kernel
private theorem piece2819_0_640 : rest store 2819 0 640 = true := by decide +kernel
private theorem frame2819 : portion store 2819 1 := (portion.one (i:=2819) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=160) piece2819_0_0
(rest.prepend (a:=160) (n:=160) piece2819_0_160
(rest.prepend (a:=320) (n:=160) piece2819_0_320
(rest.prepend (a:=480) (n:=160) piece2819_0_480
piece2819_0_640))))) (by decide +kernel))
private theorem piece2820_0_0 : part store 2820 0 0 154 = true := by decide +kernel
private theorem piece2820_0_154 : part store 2820 0 154 155 = true := by decide +kernel
private theorem piece2820_0_309 : part store 2820 0 309 154 = true := by decide +kernel
private theorem piece2820_0_463 : part store 2820 0 463 155 = true := by decide +kernel
private theorem piece2820_0_618 : part store 2820 0 618 154 = true := by decide +kernel
private theorem piece2820_0_772 : rest store 2820 0 772 = true := by decide +kernel
private theorem frame2820 : portion store 2820 1 := (portion.one (i:=2820) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece2820_0_0
(rest.prepend (a:=154) (n:=155) piece2820_0_154
(rest.prepend (a:=309) (n:=154) piece2820_0_309
(rest.prepend (a:=463) (n:=155) piece2820_0_463
(rest.prepend (a:=618) (n:=154) piece2820_0_618
piece2820_0_772)))))) (by decide +kernel))
private theorem piece2821_0_0 : part store 2821 0 0 141 = true := by decide +kernel
private theorem piece2821_0_141 : part store 2821 0 141 141 = true := by decide +kernel
private theorem piece2821_0_282 : part store 2821 0 282 141 = true := by decide +kernel
private theorem piece2821_0_423 : part store 2821 0 423 141 = true := by decide +kernel
private theorem piece2821_0_564 : rest store 2821 0 564 = true := by decide +kernel
private theorem frame2821 : portion store 2821 1 := (portion.one (i:=2821) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2821_0_0
(rest.prepend (a:=141) (n:=141) piece2821_0_141
(rest.prepend (a:=282) (n:=141) piece2821_0_282
(rest.prepend (a:=423) (n:=141) piece2821_0_423
piece2821_0_564))))) (by decide +kernel))
private theorem piece2822_0_0 : part store 2822 0 0 154 = true := by decide +kernel
private theorem piece2822_0_154 : part store 2822 0 154 155 = true := by decide +kernel
private theorem piece2822_0_309 : part store 2822 0 309 154 = true := by decide +kernel
private theorem piece2822_0_463 : part store 2822 0 463 155 = true := by decide +kernel
private theorem piece2822_0_618 : part store 2822 0 618 154 = true := by decide +kernel
private theorem piece2822_0_772 : rest store 2822 0 772 = true := by decide +kernel
private theorem frame2822 : portion store 2822 1 := (portion.one (i:=2822) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece2822_0_0
(rest.prepend (a:=154) (n:=155) piece2822_0_154
(rest.prepend (a:=309) (n:=154) piece2822_0_309
(rest.prepend (a:=463) (n:=155) piece2822_0_463
(rest.prepend (a:=618) (n:=154) piece2822_0_618
piece2822_0_772)))))) (by decide +kernel))
private theorem piece2823_0_0 : part store 2823 0 0 141 = true := by decide +kernel
private theorem piece2823_0_141 : part store 2823 0 141 141 = true := by decide +kernel
private theorem piece2823_0_282 : part store 2823 0 282 141 = true := by decide +kernel
private theorem piece2823_0_423 : part store 2823 0 423 141 = true := by decide +kernel
private theorem piece2823_0_564 : rest store 2823 0 564 = true := by decide +kernel
private theorem frame2823 : portion store 2823 1 := (portion.one (i:=2823) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2823_0_0
(rest.prepend (a:=141) (n:=141) piece2823_0_141
(rest.prepend (a:=282) (n:=141) piece2823_0_282
(rest.prepend (a:=423) (n:=141) piece2823_0_423
piece2823_0_564))))) (by decide +kernel))
private theorem piece2824_0_0 : part store 2824 0 0 159 = true := by decide +kernel
private theorem piece2824_0_159 : part store 2824 0 159 160 = true := by decide +kernel
private theorem piece2824_0_319 : part store 2824 0 319 160 = true := by decide +kernel
private theorem piece2824_0_479 : rest store 2824 0 479 = true := by decide +kernel
private theorem frame2824 : portion store 2824 1 := (portion.one (i:=2824) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=159) piece2824_0_0
(rest.prepend (a:=159) (n:=160) piece2824_0_159
(rest.prepend (a:=319) (n:=160) piece2824_0_319
piece2824_0_479)))) (by decide +kernel))
private theorem piece2825_0_0 : rest store 2825 0 0 = true := by decide +kernel
private theorem piece2825_1_0 : rest store 2825 1 0 = true := by decide +kernel
private theorem piece2825_2_0 : rest store 2825 2 0 = true := by decide +kernel
private theorem piece2825_3_0 : rest store 2825 3 0 = true := by decide +kernel
private theorem piece2825_4_0 : rest store 2825 4 0 = true := by decide +kernel
private theorem frame2825 : portion store 2825 1 := (portion.one (i:=2825) (n:=5) (tailChecks.join
(tailChecks.join
(tailChecks.one piece2825_0_0)
(tailChecks.one piece2825_1_0))
(tailChecks.join
(tailChecks.one piece2825_2_0)
(tailChecks.join
(tailChecks.one piece2825_3_0)
(tailChecks.one piece2825_4_0)))) (by decide +kernel))
private theorem piece2826_0_0 : rest store 2826 0 0 = true := by decide +kernel
private theorem piece2826_1_0 : rest store 2826 1 0 = true := by decide +kernel
private theorem piece2826_2_0 : rest store 2826 2 0 = true := by decide +kernel
private theorem piece2826_3_0 : rest store 2826 3 0 = true := by decide +kernel
private theorem piece2826_4_0 : rest store 2826 4 0 = true := by decide +kernel
private theorem piece2826_5_0 : rest store 2826 5 0 = true := by decide +kernel
private theorem piece2826_6_0 : rest store 2826 6 0 = true := by decide +kernel
private theorem piece2826_7_0 : rest store 2826 7 0 = true := by decide +kernel
private theorem piece2826_8_0 : rest store 2826 8 0 = true := by decide +kernel
private theorem piece2826_9_0 : rest store 2826 9 0 = true := by decide +kernel
private theorem piece2826_10_0 : rest store 2826 10 0 = true := by decide +kernel
private theorem piece2826_11_0 : rest store 2826 11 0 = true := by decide +kernel
private theorem piece2826_12_0 : rest store 2826 12 0 = true := by decide +kernel
private theorem frame2826 : portion store 2826 1 := (portion.one (i:=2826) (n:=13) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece2826_0_0)
(tailChecks.join
(tailChecks.one piece2826_1_0)
(tailChecks.one piece2826_2_0)))
(tailChecks.join
(tailChecks.one piece2826_3_0)
(tailChecks.join
(tailChecks.one piece2826_4_0)
(tailChecks.one piece2826_5_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece2826_6_0)
(tailChecks.join
(tailChecks.one piece2826_7_0)
(tailChecks.one piece2826_8_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece2826_9_0)
(tailChecks.one piece2826_10_0))
(tailChecks.join
(tailChecks.one piece2826_11_0)
(tailChecks.one piece2826_12_0))))) (by decide +kernel))
private theorem piece2827_0_0 : rest store 2827 0 0 = true := by decide +kernel
private theorem piece2827_1_0 : rest store 2827 1 0 = true := by decide +kernel
private theorem piece2827_2_0 : rest store 2827 2 0 = true := by decide +kernel
private theorem piece2827_3_0 : rest store 2827 3 0 = true := by decide +kernel
private theorem piece2827_4_0 : rest store 2827 4 0 = true := by decide +kernel
private theorem piece2827_5_0 : rest store 2827 5 0 = true := by decide +kernel
private theorem piece2827_6_0 : rest store 2827 6 0 = true := by decide +kernel
private theorem piece2827_7_0 : rest store 2827 7 0 = true := by decide +kernel
private theorem frame2827 : portion store 2827 1 := (portion.one (i:=2827) (n:=8) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece2827_0_0)
(tailChecks.one piece2827_1_0))
(tailChecks.join
(tailChecks.one piece2827_2_0)
(tailChecks.one piece2827_3_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece2827_4_0)
(tailChecks.one piece2827_5_0))
(tailChecks.join
(tailChecks.one piece2827_6_0)
(tailChecks.one piece2827_7_0)))) (by decide +kernel))
private theorem piece2828_0_0 : rest store 2828 0 0 = true := by decide +kernel
private theorem piece2828_1_0 : rest store 2828 1 0 = true := by decide +kernel
private theorem piece2828_2_0 : rest store 2828 2 0 = true := by decide +kernel
private theorem piece2828_3_0 : rest store 2828 3 0 = true := by decide +kernel
private theorem piece2828_4_0 : rest store 2828 4 0 = true := by decide +kernel
private theorem piece2828_5_0 : rest store 2828 5 0 = true := by decide +kernel
private theorem piece2828_6_0 : rest store 2828 6 0 = true := by decide +kernel
private theorem piece2828_7_0 : rest store 2828 7 0 = true := by decide +kernel
private theorem piece2828_8_0 : rest store 2828 8 0 = true := by decide +kernel
private theorem piece2828_9_0 : rest store 2828 9 0 = true := by decide +kernel
private theorem frame2828 : portion store 2828 1 := (portion.one (i:=2828) (n:=10) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece2828_0_0)
(tailChecks.one piece2828_1_0))
(tailChecks.join
(tailChecks.one piece2828_2_0)
(tailChecks.join
(tailChecks.one piece2828_3_0)
(tailChecks.one piece2828_4_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece2828_5_0)
(tailChecks.one piece2828_6_0))
(tailChecks.join
(tailChecks.one piece2828_7_0)
(tailChecks.join
(tailChecks.one piece2828_8_0)
(tailChecks.one piece2828_9_0))))) (by decide +kernel))
theorem part48 : portion store 2790 39 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2790
frame2791)
(portion.join
frame2792
frame2793))
(portion.join
(portion.join
frame2794
frame2795)
(portion.join
frame2796
(portion.join
frame2797
frame2798))))
(portion.join
(portion.join
(portion.join
frame2799
frame2800)
(portion.join
frame2801
(portion.join
frame2802
frame2803)))
(portion.join
(portion.join
frame2804
frame2805)
(portion.join
frame2806
(portion.join
frame2807
frame2808)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2809
frame2810)
(portion.join
frame2811
(portion.join
frame2812
frame2813)))
(portion.join
(portion.join
frame2814
frame2815)
(portion.join
frame2816
(portion.join
frame2817
frame2818))))
(portion.join
(portion.join
(portion.join
frame2819
frame2820)
(portion.join
frame2821
(portion.join
frame2822
frame2823)))
(portion.join
(portion.join
frame2824
frame2825)
(portion.join
frame2826
(portion.join
frame2827
frame2828))))))
end SquareFreeLists.QueryBatch
