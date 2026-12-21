module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2679_0_0 : part store 2679 0 0 156 = true := by decide +kernel
private theorem piece2679_0_156 : part store 2679 0 156 156 = true := by decide +kernel
private theorem piece2679_0_312 : part store 2679 0 312 157 = true := by decide +kernel
private theorem piece2679_0_469 : part store 2679 0 469 156 = true := by decide +kernel
private theorem piece2679_0_625 : part store 2679 0 625 156 = true := by decide +kernel
private theorem piece2679_0_781 : rest store 2679 0 781 = true := by decide +kernel
private theorem piece2679_1_0 : part store 2679 1 0 156 = true := by decide +kernel
private theorem piece2679_1_156 : part store 2679 1 156 156 = true := by decide +kernel
private theorem piece2679_1_312 : part store 2679 1 312 157 = true := by decide +kernel
private theorem piece2679_1_469 : part store 2679 1 469 156 = true := by decide +kernel
private theorem piece2679_1_625 : part store 2679 1 625 156 = true := by decide +kernel
private theorem piece2679_1_781 : rest store 2679 1 781 = true := by decide +kernel
private theorem frame2679 : portion store 2679 1 := (portion.one (i:=2679) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2679_0_0
(rest.prepend (a:=156) (n:=156) piece2679_0_156
(rest.prepend (a:=312) (n:=157) piece2679_0_312
(rest.prepend (a:=469) (n:=156) piece2679_0_469
(rest.prepend (a:=625) (n:=156) piece2679_0_625
piece2679_0_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2679_1_0
(rest.prepend (a:=156) (n:=156) piece2679_1_156
(rest.prepend (a:=312) (n:=157) piece2679_1_312
(rest.prepend (a:=469) (n:=156) piece2679_1_469
(rest.prepend (a:=625) (n:=156) piece2679_1_625
piece2679_1_781))))))) (by decide +kernel))
private theorem piece2680_0_0 : part store 2680 0 0 143 = true := by decide +kernel
private theorem piece2680_0_143 : part store 2680 0 143 143 = true := by decide +kernel
private theorem piece2680_0_286 : part store 2680 0 286 143 = true := by decide +kernel
private theorem piece2680_0_429 : part store 2680 0 429 143 = true := by decide +kernel
private theorem piece2680_0_572 : rest store 2680 0 572 = true := by decide +kernel
private theorem piece2680_1_0 : part store 2680 1 0 143 = true := by decide +kernel
private theorem piece2680_1_143 : part store 2680 1 143 143 = true := by decide +kernel
private theorem piece2680_1_286 : part store 2680 1 286 143 = true := by decide +kernel
private theorem piece2680_1_429 : part store 2680 1 429 143 = true := by decide +kernel
private theorem piece2680_1_572 : rest store 2680 1 572 = true := by decide +kernel
private theorem frame2680 : portion store 2680 1 := (portion.one (i:=2680) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2680_0_0
(rest.prepend (a:=143) (n:=143) piece2680_0_143
(rest.prepend (a:=286) (n:=143) piece2680_0_286
(rest.prepend (a:=429) (n:=143) piece2680_0_429
piece2680_0_572)))))
(tailChecks.one (rest.prepend (a:=0) (n:=143) piece2680_1_0
(rest.prepend (a:=143) (n:=143) piece2680_1_143
(rest.prepend (a:=286) (n:=143) piece2680_1_286
(rest.prepend (a:=429) (n:=143) piece2680_1_429
piece2680_1_572)))))) (by decide +kernel))
private theorem piece2681_0_0 : part store 2681 0 0 86 = true := by decide +kernel
private theorem piece2681_0_86 : rest store 2681 0 86 = true := by decide +kernel
private theorem frame2681 : portion store 2681 1 := (portion.one (i:=2681) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=86) piece2681_0_0
piece2681_0_86)) (by decide +kernel))
private theorem frame2682 : portion store 2682 1 := (portion.one (i:=2682) (n:=1) (tailChecks.one (show rest store 2682 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2683 : portion store 2683 1 := (portion.one (i:=2683) (n:=1) (tailChecks.one (show rest store 2683 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2684 : portion store 2684 1 := (portion.one (i:=2684) (n:=1) (tailChecks.one (show rest store 2684 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2685 : portion store 2685 1 := (portion.one (i:=2685) (n:=1) (tailChecks.one (show rest store 2685 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2686_0_0 : part store 2686 0 0 143 = true := by decide +kernel
private theorem piece2686_0_143 : part store 2686 0 143 143 = true := by decide +kernel
private theorem piece2686_0_286 : part store 2686 0 286 143 = true := by decide +kernel
private theorem piece2686_0_429 : part store 2686 0 429 143 = true := by decide +kernel
private theorem piece2686_0_572 : rest store 2686 0 572 = true := by decide +kernel
private theorem frame2686 : portion store 2686 1 := (portion.one (i:=2686) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece2686_0_0
(rest.prepend (a:=143) (n:=143) piece2686_0_143
(rest.prepend (a:=286) (n:=143) piece2686_0_286
(rest.prepend (a:=429) (n:=143) piece2686_0_429
piece2686_0_572))))) (by decide +kernel))
private theorem piece2687_0_0 : part store 2687 0 0 86 = true := by decide +kernel
private theorem piece2687_0_86 : rest store 2687 0 86 = true := by decide +kernel
private theorem frame2687 : portion store 2687 1 := (portion.one (i:=2687) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=86) piece2687_0_0
piece2687_0_86)) (by decide +kernel))
private theorem frame2688 : portion store 2688 1 := (portion.one (i:=2688) (n:=1) (tailChecks.one (show rest store 2688 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2689 : portion store 2689 1 := (portion.one (i:=2689) (n:=1) (tailChecks.one (show rest store 2689 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2690_0_0 : part store 2690 0 0 156 = true := by decide +kernel
private theorem piece2690_0_156 : part store 2690 0 156 156 = true := by decide +kernel
private theorem piece2690_0_312 : part store 2690 0 312 157 = true := by decide +kernel
private theorem piece2690_0_469 : part store 2690 0 469 156 = true := by decide +kernel
private theorem piece2690_0_625 : part store 2690 0 625 156 = true := by decide +kernel
private theorem piece2690_0_781 : rest store 2690 0 781 = true := by decide +kernel
private theorem piece2690_1_0 : part store 2690 1 0 156 = true := by decide +kernel
private theorem piece2690_1_156 : part store 2690 1 156 156 = true := by decide +kernel
private theorem piece2690_1_312 : part store 2690 1 312 157 = true := by decide +kernel
private theorem piece2690_1_469 : part store 2690 1 469 156 = true := by decide +kernel
private theorem piece2690_1_625 : part store 2690 1 625 156 = true := by decide +kernel
private theorem piece2690_1_781 : rest store 2690 1 781 = true := by decide +kernel
private theorem piece2690_2_0 : part store 2690 2 0 156 = true := by decide +kernel
private theorem piece2690_2_156 : part store 2690 2 156 156 = true := by decide +kernel
private theorem piece2690_2_312 : part store 2690 2 312 157 = true := by decide +kernel
private theorem piece2690_2_469 : part store 2690 2 469 156 = true := by decide +kernel
private theorem piece2690_2_625 : part store 2690 2 625 156 = true := by decide +kernel
private theorem piece2690_2_781 : rest store 2690 2 781 = true := by decide +kernel
private theorem piece2690_3_0 : part store 2690 3 0 156 = true := by decide +kernel
private theorem piece2690_3_156 : part store 2690 3 156 156 = true := by decide +kernel
private theorem piece2690_3_312 : part store 2690 3 312 157 = true := by decide +kernel
private theorem piece2690_3_469 : part store 2690 3 469 156 = true := by decide +kernel
private theorem piece2690_3_625 : part store 2690 3 625 156 = true := by decide +kernel
private theorem piece2690_3_781 : rest store 2690 3 781 = true := by decide +kernel
private theorem piece2690_4_0 : part store 2690 4 0 156 = true := by decide +kernel
private theorem piece2690_4_156 : part store 2690 4 156 156 = true := by decide +kernel
private theorem piece2690_4_312 : part store 2690 4 312 157 = true := by decide +kernel
private theorem piece2690_4_469 : part store 2690 4 469 156 = true := by decide +kernel
private theorem piece2690_4_625 : part store 2690 4 625 156 = true := by decide +kernel
private theorem piece2690_4_781 : rest store 2690 4 781 = true := by decide +kernel
private theorem frame2690 : portion store 2690 1 := (portion.one (i:=2690) (n:=5) (tailChecks.join
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2690_0_0
(rest.prepend (a:=156) (n:=156) piece2690_0_156
(rest.prepend (a:=312) (n:=157) piece2690_0_312
(rest.prepend (a:=469) (n:=156) piece2690_0_469
(rest.prepend (a:=625) (n:=156) piece2690_0_625
piece2690_0_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2690_1_0
(rest.prepend (a:=156) (n:=156) piece2690_1_156
(rest.prepend (a:=312) (n:=157) piece2690_1_312
(rest.prepend (a:=469) (n:=156) piece2690_1_469
(rest.prepend (a:=625) (n:=156) piece2690_1_625
piece2690_1_781)))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2690_2_0
(rest.prepend (a:=156) (n:=156) piece2690_2_156
(rest.prepend (a:=312) (n:=157) piece2690_2_312
(rest.prepend (a:=469) (n:=156) piece2690_2_469
(rest.prepend (a:=625) (n:=156) piece2690_2_625
piece2690_2_781))))))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2690_3_0
(rest.prepend (a:=156) (n:=156) piece2690_3_156
(rest.prepend (a:=312) (n:=157) piece2690_3_312
(rest.prepend (a:=469) (n:=156) piece2690_3_469
(rest.prepend (a:=625) (n:=156) piece2690_3_625
piece2690_3_781))))))
(tailChecks.one (rest.prepend (a:=0) (n:=156) piece2690_4_0
(rest.prepend (a:=156) (n:=156) piece2690_4_156
(rest.prepend (a:=312) (n:=157) piece2690_4_312
(rest.prepend (a:=469) (n:=156) piece2690_4_469
(rest.prepend (a:=625) (n:=156) piece2690_4_625
piece2690_4_781))))))))) (by decide +kernel))
private theorem piece2691_0_0 : part store 2691 0 0 111 = true := by decide +kernel
private theorem piece2691_0_111 : rest store 2691 0 111 = true := by decide +kernel
private theorem frame2691 : portion store 2691 1 := (portion.one (i:=2691) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=111) piece2691_0_0
piece2691_0_111)) (by decide +kernel))
private theorem piece2692_0_0 : part store 2692 0 0 143 = true := by decide +kernel
private theorem piece2692_0_143 : part store 2692 0 143 143 = true := by decide +kernel
private theorem piece2692_0_286 : part store 2692 0 286 143 = true := by decide +kernel
private theorem piece2692_0_429 : part store 2692 0 429 143 = true := by decide +kernel
private theorem piece2692_0_572 : rest store 2692 0 572 = true := by decide +kernel
private theorem frame2692 : portion store 2692 1 := (portion.one (i:=2692) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=143) piece2692_0_0
(rest.prepend (a:=143) (n:=143) piece2692_0_143
(rest.prepend (a:=286) (n:=143) piece2692_0_286
(rest.prepend (a:=429) (n:=143) piece2692_0_429
piece2692_0_572))))) (by decide +kernel))
private theorem piece2693_0_0 : part store 2693 0 0 111 = true := by decide +kernel
private theorem piece2693_0_111 : rest store 2693 0 111 = true := by decide +kernel
private theorem frame2693 : portion store 2693 1 := (portion.one (i:=2693) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=111) piece2693_0_0
piece2693_0_111)) (by decide +kernel))
private theorem frame2694 : portion store 2694 1 := (portion.one (i:=2694) (n:=1) (tailChecks.one (show rest store 2694 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2695 : portion store 2695 1 := (portion.one (i:=2695) (n:=1) (tailChecks.one (show rest store 2695 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2696_0_0 : part store 2696 0 0 132 = true := by decide +kernel
private theorem piece2696_0_132 : part store 2696 0 132 132 = true := by decide +kernel
private theorem piece2696_0_264 : rest store 2696 0 264 = true := by decide +kernel
private theorem frame2696 : portion store 2696 1 := (portion.one (i:=2696) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece2696_0_0
(rest.prepend (a:=132) (n:=132) piece2696_0_132
piece2696_0_264))) (by decide +kernel))
private theorem frame2697 : portion store 2697 1 := (portion.one (i:=2697) (n:=1) (tailChecks.one (show rest store 2697 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2698 : portion store 2698 1 := (portion.one (i:=2698) (n:=1) (tailChecks.one (show rest store 2698 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2699 : portion store 2699 1 := (portion.one (i:=2699) (n:=1) (tailChecks.one (show rest store 2699 0 0 = true from by decide +kernel)) (by decide +kernel))
theorem part46 : portion store 2679 21 := (portion.join
(portion.join
(portion.join
(portion.join
frame2679
frame2680)
(portion.join
frame2681
(portion.join
frame2682
frame2683)))
(portion.join
(portion.join
frame2684
frame2685)
(portion.join
frame2686
(portion.join
frame2687
frame2688))))
(portion.join
(portion.join
(portion.join
frame2689
frame2690)
(portion.join
frame2691
(portion.join
frame2692
frame2693)))
(portion.join
(portion.join
frame2694
(portion.join
frame2695
frame2696))
(portion.join
frame2697
(portion.join
frame2698
frame2699)))))
end SquareFreeLists.QueryBatch
