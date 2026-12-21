module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2836_0_0 : rest store 2836 0 0 = true := by decide +kernel
private theorem piece2836_1_0 : rest store 2836 1 0 = true := by decide +kernel
private theorem frame2836 : portion store 2836 1 := (portion.one (i:=2836) (n:=2) (tailChecks.join
(tailChecks.one piece2836_0_0)
(tailChecks.one piece2836_1_0)) (by decide +kernel))
private theorem frame2837 : portion store 2837 1 := (portion.one (i:=2837) (n:=1) (tailChecks.one (show rest store 2837 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2838_0_0 : part store 2838 0 0 111 = true := by decide +kernel
private theorem piece2838_0_111 : rest store 2838 0 111 = true := by decide +kernel
private theorem piece2838_1_0 : part store 2838 1 0 111 = true := by decide +kernel
private theorem piece2838_1_111 : rest store 2838 1 111 = true := by decide +kernel
private theorem frame2838 : portion store 2838 1 := (portion.one (i:=2838) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=111) piece2838_0_0
piece2838_0_111))
(tailChecks.one (rest.prepend (a:=0) (n:=111) piece2838_1_0
piece2838_1_111))) (by decide +kernel))
private theorem frame2839 : portion store 2839 1 := (portion.one (i:=2839) (n:=1) (tailChecks.one (show rest store 2839 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2840 : portion store 2840 1 := (portion.one (i:=2840) (n:=1) (tailChecks.one (show rest store 2840 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2841 : portion store 2841 1 := (portion.one (i:=2841) (n:=1) (tailChecks.one (show rest store 2841 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2842 : portion store 2842 1 := (portion.one (i:=2842) (n:=1) (tailChecks.one (show rest store 2842 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2843_0_0 : part store 2843 0 0 132 = true := by decide +kernel
private theorem piece2843_0_132 : part store 2843 0 132 132 = true := by decide +kernel
private theorem piece2843_0_264 : rest store 2843 0 264 = true := by decide +kernel
private theorem frame2843 : portion store 2843 1 := (portion.one (i:=2843) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece2843_0_0
(rest.prepend (a:=132) (n:=132) piece2843_0_132
piece2843_0_264))) (by decide +kernel))
private theorem frame2844 : portion store 2844 1 := (portion.one (i:=2844) (n:=1) (tailChecks.one (show rest store 2844 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2845 : portion store 2845 1 := (portion.one (i:=2845) (n:=1) (tailChecks.one (show rest store 2845 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2846_0_0 : part store 2846 0 0 143 = true := by decide +kernel
private theorem piece2846_0_143 : part store 2846 0 143 143 = true := by decide +kernel
private theorem piece2846_0_286 : part store 2846 0 286 143 = true := by decide +kernel
private theorem piece2846_0_429 : part store 2846 0 429 143 = true := by decide +kernel
private theorem piece2846_0_572 : rest store 2846 0 572 = true := by decide +kernel
private theorem frame2846 : portion store 2846 1 := (portion.one (i:=2846) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece2846_0_0
(rest.prepend (a:=143) (n:=143) piece2846_0_143
(rest.prepend (a:=286) (n:=143) piece2846_0_286
(rest.prepend (a:=429) (n:=143) piece2846_0_429
piece2846_0_572))))) (by decide +kernel))
private theorem piece2847_0_0 : part store 2847 0 0 156 = true := by decide +kernel
private theorem piece2847_0_156 : part store 2847 0 156 156 = true := by decide +kernel
private theorem piece2847_0_312 : part store 2847 0 312 157 = true := by decide +kernel
private theorem piece2847_0_469 : part store 2847 0 469 156 = true := by decide +kernel
private theorem piece2847_0_625 : part store 2847 0 625 156 = true := by decide +kernel
private theorem piece2847_0_781 : rest store 2847 0 781 = true := by decide +kernel
private theorem frame2847 : portion store 2847 1 := (portion.one (i:=2847) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece2847_0_0
(rest.prepend (a:=156) (n:=156) piece2847_0_156
(rest.prepend (a:=312) (n:=157) piece2847_0_312
(rest.prepend (a:=469) (n:=156) piece2847_0_469
(rest.prepend (a:=625) (n:=156) piece2847_0_625
piece2847_0_781)))))) (by decide +kernel))
private theorem piece2848_0_0 : part store 2848 0 0 132 = true := by decide +kernel
private theorem piece2848_0_132 : part store 2848 0 132 132 = true := by decide +kernel
private theorem piece2848_0_264 : rest store 2848 0 264 = true := by decide +kernel
private theorem frame2848 : portion store 2848 1 := (portion.one (i:=2848) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece2848_0_0
(rest.prepend (a:=132) (n:=132) piece2848_0_132
piece2848_0_264))) (by decide +kernel))
private theorem frame2849 : portion store 2849 1 := (portion.one (i:=2849) (n:=1) (tailChecks.one (show rest store 2849 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2850 : portion store 2850 1 := (portion.one (i:=2850) (n:=1) (tailChecks.one (show rest store 2850 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2851_0_0 : part store 2851 0 0 156 = true := by decide +kernel
private theorem piece2851_0_156 : part store 2851 0 156 156 = true := by decide +kernel
private theorem piece2851_0_312 : part store 2851 0 312 157 = true := by decide +kernel
private theorem piece2851_0_469 : part store 2851 0 469 156 = true := by decide +kernel
private theorem piece2851_0_625 : part store 2851 0 625 156 = true := by decide +kernel
private theorem piece2851_0_781 : rest store 2851 0 781 = true := by decide +kernel
private theorem frame2851 : portion store 2851 1 := (portion.one (i:=2851) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece2851_0_0
(rest.prepend (a:=156) (n:=156) piece2851_0_156
(rest.prepend (a:=312) (n:=157) piece2851_0_312
(rest.prepend (a:=469) (n:=156) piece2851_0_469
(rest.prepend (a:=625) (n:=156) piece2851_0_625
piece2851_0_781)))))) (by decide +kernel))
private theorem piece2852_0_0 : part store 2852 0 0 143 = true := by decide +kernel
private theorem piece2852_0_143 : part store 2852 0 143 143 = true := by decide +kernel
private theorem piece2852_0_286 : part store 2852 0 286 143 = true := by decide +kernel
private theorem piece2852_0_429 : part store 2852 0 429 143 = true := by decide +kernel
private theorem piece2852_0_572 : rest store 2852 0 572 = true := by decide +kernel
private theorem frame2852 : portion store 2852 1 := (portion.one (i:=2852) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece2852_0_0
(rest.prepend (a:=143) (n:=143) piece2852_0_143
(rest.prepend (a:=286) (n:=143) piece2852_0_286
(rest.prepend (a:=429) (n:=143) piece2852_0_429
piece2852_0_572))))) (by decide +kernel))
private theorem piece2853_0_0 : part store 2853 0 0 86 = true := by decide +kernel
private theorem piece2853_0_86 : rest store 2853 0 86 = true := by decide +kernel
private theorem frame2853 : portion store 2853 1 := (portion.one (i:=2853) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=86) piece2853_0_0
piece2853_0_86)) (by decide +kernel))
private theorem piece2854_0_0 : part store 2854 0 0 86 = true := by decide +kernel
private theorem piece2854_0_86 : rest store 2854 0 86 = true := by decide +kernel
private theorem frame2854 : portion store 2854 1 := (portion.one (i:=2854) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=86) piece2854_0_0
piece2854_0_86)) (by decide +kernel))
private theorem frame2855 : portion store 2855 1 := (portion.one (i:=2855) (n:=1) (tailChecks.one (show rest store 2855 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2856 : portion store 2856 1 := (portion.one (i:=2856) (n:=1) (tailChecks.one (show rest store 2856 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2857 : portion store 2857 1 := (portion.one (i:=2857) (n:=1) (tailChecks.one (show rest store 2857 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2858 : portion store 2858 1 := (portion.one (i:=2858) (n:=1) (tailChecks.one (show rest store 2858 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2859 : portion store 2859 1 := (portion.one (i:=2859) (n:=1) (tailChecks.one (show rest store 2859 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2860 : portion store 2860 1 := (portion.one (i:=2860) (n:=1) (tailChecks.one (show rest store 2860 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2861 : portion store 2861 1 := (portion.one (i:=2861) (n:=1) (tailChecks.one (show rest store 2861 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2862 : portion store 2862 1 := (portion.one (i:=2862) (n:=1) (tailChecks.one (show rest store 2862 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2863 : portion store 2863 1 := (portion.one (i:=2863) (n:=1) (tailChecks.one (show rest store 2863 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2864_0_0 : part store 2864 0 0 111 = true := by decide +kernel
private theorem piece2864_0_111 : rest store 2864 0 111 = true := by decide +kernel
private theorem frame2864 : portion store 2864 1 := (portion.one (i:=2864) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=111) piece2864_0_0
piece2864_0_111)) (by decide +kernel))
private theorem piece2865_0_0 : part store 2865 0 0 111 = true := by decide +kernel
private theorem piece2865_0_111 : rest store 2865 0 111 = true := by decide +kernel
private theorem frame2865 : portion store 2865 1 := (portion.one (i:=2865) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=111) piece2865_0_0
piece2865_0_111)) (by decide +kernel))
private theorem piece2866_0_0 : part store 2866 0 0 156 = true := by decide +kernel
private theorem piece2866_0_156 : part store 2866 0 156 156 = true := by decide +kernel
private theorem piece2866_0_312 : part store 2866 0 312 157 = true := by decide +kernel
private theorem piece2866_0_469 : part store 2866 0 469 156 = true := by decide +kernel
private theorem piece2866_0_625 : part store 2866 0 625 156 = true := by decide +kernel
private theorem piece2866_0_781 : rest store 2866 0 781 = true := by decide +kernel
private theorem frame2866 : portion store 2866 1 := (portion.one (i:=2866) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=156) piece2866_0_0
(rest.prepend (a:=156) (n:=156) piece2866_0_156
(rest.prepend (a:=312) (n:=157) piece2866_0_312
(rest.prepend (a:=469) (n:=156) piece2866_0_469
(rest.prepend (a:=625) (n:=156) piece2866_0_625
piece2866_0_781)))))) (by decide +kernel))
private theorem piece2867_0_0 : part store 2867 0 0 143 = true := by decide +kernel
private theorem piece2867_0_143 : part store 2867 0 143 143 = true := by decide +kernel
private theorem piece2867_0_286 : part store 2867 0 286 143 = true := by decide +kernel
private theorem piece2867_0_429 : part store 2867 0 429 143 = true := by decide +kernel
private theorem piece2867_0_572 : rest store 2867 0 572 = true := by decide +kernel
private theorem frame2867 : portion store 2867 1 := (portion.one (i:=2867) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece2867_0_0
(rest.prepend (a:=143) (n:=143) piece2867_0_143
(rest.prepend (a:=286) (n:=143) piece2867_0_286
(rest.prepend (a:=429) (n:=143) piece2867_0_429
piece2867_0_572))))) (by decide +kernel))
private theorem frame2868 : portion store 2868 1 := (portion.one (i:=2868) (n:=1) (tailChecks.one (show rest store 2868 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2869_0_0 : rest store 2869 0 0 = true := by decide +kernel
private theorem piece2869_1_0 : rest store 2869 1 0 = true := by decide +kernel
private theorem piece2869_2_0 : rest store 2869 2 0 = true := by decide +kernel
private theorem frame2869 : portion store 2869 1 := (portion.one (i:=2869) (n:=3) (tailChecks.join
(tailChecks.one piece2869_0_0)
(tailChecks.join
(tailChecks.one piece2869_1_0)
(tailChecks.one piece2869_2_0))) (by decide +kernel))
private theorem frame2870 : portion store 2870 1 := (portion.one (i:=2870) (n:=1) (tailChecks.one (show rest store 2870 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2871_0_0 : rest store 2871 0 0 = true := by decide +kernel
private theorem piece2871_1_0 : rest store 2871 1 0 = true := by decide +kernel
private theorem frame2871 : portion store 2871 1 := (portion.one (i:=2871) (n:=2) (tailChecks.join
(tailChecks.one piece2871_0_0)
(tailChecks.one piece2871_1_0)) (by decide +kernel))
private theorem frame2872 : portion store 2872 1 := (portion.one (i:=2872) (n:=1) (tailChecks.one (show rest store 2872 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2873 : portion store 2873 1 := (portion.one (i:=2873) (n:=1) (tailChecks.one (show rest store 2873 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2874 : portion store 2874 1 := (portion.one (i:=2874) (n:=1) (tailChecks.one (show rest store 2874 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2875 : portion store 2875 1 := (portion.one (i:=2875) (n:=1) (tailChecks.one (show rest store 2875 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2876 : portion store 2876 1 := (portion.one (i:=2876) (n:=1) (tailChecks.one (show rest store 2876 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2877_0_0 : part store 2877 0 0 132 = true := by decide +kernel
private theorem piece2877_0_132 : part store 2877 0 132 132 = true := by decide +kernel
private theorem piece2877_0_264 : rest store 2877 0 264 = true := by decide +kernel
private theorem frame2877 : portion store 2877 1 := (portion.one (i:=2877) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece2877_0_0
(rest.prepend (a:=132) (n:=132) piece2877_0_132
piece2877_0_264))) (by decide +kernel))
private theorem frame2878 : portion store 2878 1 := (portion.one (i:=2878) (n:=1) (tailChecks.one (show rest store 2878 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2879 : portion store 2879 1 := (portion.one (i:=2879) (n:=1) (tailChecks.one (show rest store 2879 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2880_0_0 : part store 2880 0 0 132 = true := by decide +kernel
private theorem piece2880_0_132 : part store 2880 0 132 132 = true := by decide +kernel
private theorem piece2880_0_264 : rest store 2880 0 264 = true := by decide +kernel
private theorem frame2880 : portion store 2880 1 := (portion.one (i:=2880) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece2880_0_0
(rest.prepend (a:=132) (n:=132) piece2880_0_132
piece2880_0_264))) (by decide +kernel))
private theorem frame2881 : portion store 2881 1 := (portion.one (i:=2881) (n:=1) (tailChecks.one (show rest store 2881 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2882 : portion store 2882 1 := (portion.one (i:=2882) (n:=1) (tailChecks.one (show rest store 2882 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2883_0_0 : part store 2883 0 0 143 = true := by decide +kernel
private theorem piece2883_0_143 : part store 2883 0 143 143 = true := by decide +kernel
private theorem piece2883_0_286 : part store 2883 0 286 143 = true := by decide +kernel
private theorem piece2883_0_429 : part store 2883 0 429 143 = true := by decide +kernel
private theorem piece2883_0_572 : rest store 2883 0 572 = true := by decide +kernel
private theorem frame2883 : portion store 2883 1 := (portion.one (i:=2883) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece2883_0_0
(rest.prepend (a:=143) (n:=143) piece2883_0_143
(rest.prepend (a:=286) (n:=143) piece2883_0_286
(rest.prepend (a:=429) (n:=143) piece2883_0_429
piece2883_0_572))))) (by decide +kernel))
private theorem piece2884_0_0 : part store 2884 0 0 86 = true := by decide +kernel
private theorem piece2884_0_86 : rest store 2884 0 86 = true := by decide +kernel
private theorem frame2884 : portion store 2884 1 := (portion.one (i:=2884) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=86) piece2884_0_0
piece2884_0_86)) (by decide +kernel))
private theorem piece2885_0_0 : part store 2885 0 0 86 = true := by decide +kernel
private theorem piece2885_0_86 : rest store 2885 0 86 = true := by decide +kernel
private theorem frame2885 : portion store 2885 1 := (portion.one (i:=2885) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=86) piece2885_0_0
piece2885_0_86)) (by decide +kernel))
private theorem frame2886 : portion store 2886 1 := (portion.one (i:=2886) (n:=1) (tailChecks.one (show rest store 2886 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2887 : portion store 2887 1 := (portion.one (i:=2887) (n:=1) (tailChecks.one (show rest store 2887 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2888 : portion store 2888 1 := (portion.one (i:=2888) (n:=1) (tailChecks.one (show rest store 2888 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2889 : portion store 2889 1 := (portion.one (i:=2889) (n:=1) (tailChecks.one (show rest store 2889 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2890 : portion store 2890 1 := (portion.one (i:=2890) (n:=1) (tailChecks.one (show rest store 2890 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2891 : portion store 2891 1 := (portion.one (i:=2891) (n:=1) (tailChecks.one (show rest store 2891 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2892 : portion store 2892 1 := (portion.one (i:=2892) (n:=1) (tailChecks.one (show rest store 2892 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2893_0_0 : part store 2893 0 0 111 = true := by decide +kernel
private theorem piece2893_0_111 : rest store 2893 0 111 = true := by decide +kernel
private theorem frame2893 : portion store 2893 1 := (portion.one (i:=2893) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=111) piece2893_0_0
piece2893_0_111)) (by decide +kernel))
private theorem piece2894_0_0 : part store 2894 0 0 111 = true := by decide +kernel
private theorem piece2894_0_111 : rest store 2894 0 111 = true := by decide +kernel
private theorem frame2894 : portion store 2894 1 := (portion.one (i:=2894) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=111) piece2894_0_0
piece2894_0_111)) (by decide +kernel))
private theorem piece2895_0_0 : part store 2895 0 0 143 = true := by decide +kernel
private theorem piece2895_0_143 : part store 2895 0 143 143 = true := by decide +kernel
private theorem piece2895_0_286 : part store 2895 0 286 143 = true := by decide +kernel
private theorem piece2895_0_429 : part store 2895 0 429 143 = true := by decide +kernel
private theorem piece2895_0_572 : rest store 2895 0 572 = true := by decide +kernel
private theorem frame2895 : portion store 2895 1 := (portion.one (i:=2895) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece2895_0_0
(rest.prepend (a:=143) (n:=143) piece2895_0_143
(rest.prepend (a:=286) (n:=143) piece2895_0_286
(rest.prepend (a:=429) (n:=143) piece2895_0_429
piece2895_0_572))))) (by decide +kernel))
private theorem frame2896 : portion store 2896 1 := (portion.one (i:=2896) (n:=1) (tailChecks.one (show rest store 2896 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2897_0_0 : rest store 2897 0 0 = true := by decide +kernel
private theorem piece2897_1_0 : rest store 2897 1 0 = true := by decide +kernel
private theorem piece2897_2_0 : rest store 2897 2 0 = true := by decide +kernel
private theorem frame2897 : portion store 2897 1 := (portion.one (i:=2897) (n:=3) (tailChecks.join
(tailChecks.one piece2897_0_0)
(tailChecks.join
(tailChecks.one piece2897_1_0)
(tailChecks.one piece2897_2_0))) (by decide +kernel))
private theorem piece2898_0_0 : rest store 2898 0 0 = true := by decide +kernel
private theorem piece2898_1_0 : rest store 2898 1 0 = true := by decide +kernel
private theorem piece2898_2_0 : rest store 2898 2 0 = true := by decide +kernel
private theorem piece2898_3_0 : rest store 2898 3 0 = true := by decide +kernel
private theorem piece2898_4_0 : rest store 2898 4 0 = true := by decide +kernel
private theorem frame2898 : portion store 2898 1 := (portion.one (i:=2898) (n:=5) (tailChecks.join
(tailChecks.join
(tailChecks.one piece2898_0_0)
(tailChecks.one piece2898_1_0))
(tailChecks.join
(tailChecks.one piece2898_2_0)
(tailChecks.join
(tailChecks.one piece2898_3_0)
(tailChecks.one piece2898_4_0)))) (by decide +kernel))
private theorem frame2899 : portion store 2899 1 := (portion.one (i:=2899) (n:=1) (tailChecks.one (show rest store 2899 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2900_0_0 : rest store 2900 0 0 = true := by decide +kernel
private theorem piece2900_1_0 : rest store 2900 1 0 = true := by decide +kernel
private theorem frame2900 : portion store 2900 1 := (portion.one (i:=2900) (n:=2) (tailChecks.join
(tailChecks.one piece2900_0_0)
(tailChecks.one piece2900_1_0)) (by decide +kernel))
private theorem frame2901 : portion store 2901 1 := (portion.one (i:=2901) (n:=1) (tailChecks.one (show rest store 2901 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2902_0_0 : part store 2902 0 0 124 = true := by decide +kernel
private theorem piece2902_0_124 : part store 2902 0 124 124 = true := by decide +kernel
private theorem piece2902_0_248 : part store 2902 0 248 124 = true := by decide +kernel
private theorem piece2902_0_372 : rest store 2902 0 372 = true := by decide +kernel
private theorem frame2902 : portion store 2902 1 := (portion.one (i:=2902) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=124) piece2902_0_0
(rest.prepend (a:=124) (n:=124) piece2902_0_124
(rest.prepend (a:=248) (n:=124) piece2902_0_248
piece2902_0_372)))) (by decide +kernel))
private theorem piece2903_0_0 : part store 2903 0 0 148 = true := by decide +kernel
private theorem piece2903_0_148 : rest store 2903 0 148 = true := by decide +kernel
private theorem frame2903 : portion store 2903 1 := (portion.one (i:=2903) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=148) piece2903_0_0
piece2903_0_148)) (by decide +kernel))
private theorem piece2904_0_0 : part store 2904 0 0 115 = true := by decide +kernel
private theorem piece2904_0_115 : rest store 2904 0 115 = true := by decide +kernel
private theorem frame2904 : portion store 2904 1 := (portion.one (i:=2904) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=115) piece2904_0_0
piece2904_0_115)) (by decide +kernel))
private theorem piece2905_0_0 : part store 2905 0 0 124 = true := by decide +kernel
private theorem piece2905_0_124 : part store 2905 0 124 124 = true := by decide +kernel
private theorem piece2905_0_248 : part store 2905 0 248 124 = true := by decide +kernel
private theorem piece2905_0_372 : rest store 2905 0 372 = true := by decide +kernel
private theorem frame2905 : portion store 2905 1 := (portion.one (i:=2905) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=124) piece2905_0_0
(rest.prepend (a:=124) (n:=124) piece2905_0_124
(rest.prepend (a:=248) (n:=124) piece2905_0_248
piece2905_0_372)))) (by decide +kernel))
private theorem piece2906_0_0 : part store 2906 0 0 148 = true := by decide +kernel
private theorem piece2906_0_148 : rest store 2906 0 148 = true := by decide +kernel
private theorem frame2906 : portion store 2906 1 := (portion.one (i:=2906) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=148) piece2906_0_0
piece2906_0_148)) (by decide +kernel))
private theorem frame2907 : portion store 2907 1 := (portion.one (i:=2907) (n:=1) (tailChecks.one (show rest store 2907 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2908_0_0 : part store 2908 0 0 143 = true := by decide +kernel
private theorem piece2908_0_143 : part store 2908 0 143 143 = true := by decide +kernel
private theorem piece2908_0_286 : part store 2908 0 286 143 = true := by decide +kernel
private theorem piece2908_0_429 : part store 2908 0 429 143 = true := by decide +kernel
private theorem piece2908_0_572 : rest store 2908 0 572 = true := by decide +kernel
private theorem frame2908 : portion store 2908 1 := (portion.one (i:=2908) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece2908_0_0
(rest.prepend (a:=143) (n:=143) piece2908_0_143
(rest.prepend (a:=286) (n:=143) piece2908_0_286
(rest.prepend (a:=429) (n:=143) piece2908_0_429
piece2908_0_572))))) (by decide +kernel))
private theorem piece2909_0_0 : part store 2909 0 0 123 = true := by decide +kernel
private theorem piece2909_0_123 : part store 2909 0 123 123 = true := by decide +kernel
private theorem piece2909_0_246 : part store 2909 0 246 123 = true := by decide +kernel
private theorem piece2909_0_369 : rest store 2909 0 369 = true := by decide +kernel
private theorem frame2909 : portion store 2909 1 := (portion.one (i:=2909) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=123) piece2909_0_0
(rest.prepend (a:=123) (n:=123) piece2909_0_123
(rest.prepend (a:=246) (n:=123) piece2909_0_246
piece2909_0_369)))) (by decide +kernel))
private theorem piece2910_0_0 : rest store 2910 0 0 = true := by decide +kernel
private theorem piece2910_1_0 : rest store 2910 1 0 = true := by decide +kernel
private theorem frame2910 : portion store 2910 1 := (portion.one (i:=2910) (n:=2) (tailChecks.join
(tailChecks.one piece2910_0_0)
(tailChecks.one piece2910_1_0)) (by decide +kernel))
private theorem piece2911_0_0 : rest store 2911 0 0 = true := by decide +kernel
private theorem piece2911_1_0 : rest store 2911 1 0 = true := by decide +kernel
private theorem piece2911_2_0 : rest store 2911 2 0 = true := by decide +kernel
private theorem piece2911_3_0 : rest store 2911 3 0 = true := by decide +kernel
private theorem frame2911 : portion store 2911 1 := (portion.one (i:=2911) (n:=4) (tailChecks.join
(tailChecks.join
(tailChecks.one piece2911_0_0)
(tailChecks.one piece2911_1_0))
(tailChecks.join
(tailChecks.one piece2911_2_0)
(tailChecks.one piece2911_3_0))) (by decide +kernel))
private theorem piece2912_0_0 : rest store 2912 0 0 = true := by decide +kernel
private theorem piece2912_1_0 : rest store 2912 1 0 = true := by decide +kernel
private theorem frame2912 : portion store 2912 1 := (portion.one (i:=2912) (n:=2) (tailChecks.join
(tailChecks.one piece2912_0_0)
(tailChecks.one piece2912_1_0)) (by decide +kernel))
private theorem frame2913 : portion store 2913 1 := (portion.one (i:=2913) (n:=1) (tailChecks.one (show rest store 2913 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2914 : portion store 2914 1 := (portion.one (i:=2914) (n:=1) (tailChecks.one (show rest store 2914 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2915 : portion store 2915 1 := (portion.one (i:=2915) (n:=1) (tailChecks.one (show rest store 2915 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2916 : portion store 2916 1 := (portion.one (i:=2916) (n:=1) (tailChecks.one (show rest store 2916 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2917 : portion store 2917 1 := (portion.one (i:=2917) (n:=1) (tailChecks.one (show rest store 2917 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2918_0_0 : part store 2918 0 0 115 = true := by decide +kernel
private theorem piece2918_0_115 : rest store 2918 0 115 = true := by decide +kernel
private theorem frame2918 : portion store 2918 1 := (portion.one (i:=2918) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=115) piece2918_0_0
piece2918_0_115)) (by decide +kernel))
private theorem frame2919 : portion store 2919 1 := (portion.one (i:=2919) (n:=1) (tailChecks.one (show rest store 2919 0 0 = true from by decide +kernel)) (by decide +kernel))
theorem part50 : portion store 2836 84 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2836
frame2837)
(portion.join
frame2838
(portion.join
frame2839
frame2840)))
(portion.join
(portion.join
frame2841
frame2842)
(portion.join
frame2843
(portion.join
frame2844
frame2845))))
(portion.join
(portion.join
(portion.join
frame2846
frame2847)
(portion.join
frame2848
(portion.join
frame2849
frame2850)))
(portion.join
(portion.join
frame2851
(portion.join
frame2852
frame2853))
(portion.join
frame2854
(portion.join
frame2855
frame2856)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2857
frame2858)
(portion.join
frame2859
(portion.join
frame2860
frame2861)))
(portion.join
(portion.join
frame2862
frame2863)
(portion.join
frame2864
(portion.join
frame2865
frame2866))))
(portion.join
(portion.join
(portion.join
frame2867
frame2868)
(portion.join
frame2869
(portion.join
frame2870
frame2871)))
(portion.join
(portion.join
frame2872
(portion.join
frame2873
frame2874))
(portion.join
frame2875
(portion.join
frame2876
frame2877))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2878
frame2879)
(portion.join
frame2880
(portion.join
frame2881
frame2882)))
(portion.join
(portion.join
frame2883
frame2884)
(portion.join
frame2885
(portion.join
frame2886
frame2887))))
(portion.join
(portion.join
(portion.join
frame2888
frame2889)
(portion.join
frame2890
(portion.join
frame2891
frame2892)))
(portion.join
(portion.join
frame2893
(portion.join
frame2894
frame2895))
(portion.join
frame2896
(portion.join
frame2897
frame2898)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2899
frame2900)
(portion.join
frame2901
(portion.join
frame2902
frame2903)))
(portion.join
(portion.join
frame2904
frame2905)
(portion.join
frame2906
(portion.join
frame2907
frame2908))))
(portion.join
(portion.join
(portion.join
frame2909
frame2910)
(portion.join
frame2911
(portion.join
frame2912
frame2913)))
(portion.join
(portion.join
frame2914
(portion.join
frame2915
frame2916))
(portion.join
frame2917
(portion.join
frame2918
frame2919)))))))
end SquareFreeLists.QueryBatch
