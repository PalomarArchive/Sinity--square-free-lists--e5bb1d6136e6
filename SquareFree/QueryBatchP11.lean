module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece658_0_0 : rest store 658 0 0 = true := by decide +kernel
private theorem piece658_1_0 : rest store 658 1 0 = true := by decide +kernel
private theorem frame658 : portion store 658 1 := (portion.one (i:=658) (n:=2) (tailChecks.join
(tailChecks.one piece658_0_0)
(tailChecks.one piece658_1_0)) (by decide +kernel))
private theorem piece659_0_0 : rest store 659 0 0 = true := by decide +kernel
private theorem piece659_1_0 : rest store 659 1 0 = true := by decide +kernel
private theorem frame659 : portion store 659 1 := (portion.one (i:=659) (n:=2) (tailChecks.join
(tailChecks.one piece659_0_0)
(tailChecks.one piece659_1_0)) (by decide +kernel))
private theorem frame660 : portion store 660 1 := (portion.one (i:=660) (n:=1) (tailChecks.one (show rest store 660 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece661_0_0 : rest store 661 0 0 = true := by decide +kernel
private theorem piece661_1_0 : rest store 661 1 0 = true := by decide +kernel
private theorem frame661 : portion store 661 1 := (portion.one (i:=661) (n:=2) (tailChecks.join
(tailChecks.one piece661_0_0)
(tailChecks.one piece661_1_0)) (by decide +kernel))
private theorem piece662_0_0 : rest store 662 0 0 = true := by decide +kernel
private theorem piece662_1_0 : rest store 662 1 0 = true := by decide +kernel
private theorem frame662 : portion store 662 1 := (portion.one (i:=662) (n:=2) (tailChecks.join
(tailChecks.one piece662_0_0)
(tailChecks.one piece662_1_0)) (by decide +kernel))
private theorem piece663_0_0 : rest store 663 0 0 = true := by decide +kernel
private theorem piece663_1_0 : rest store 663 1 0 = true := by decide +kernel
private theorem frame663 : portion store 663 1 := (portion.one (i:=663) (n:=2) (tailChecks.join
(tailChecks.one piece663_0_0)
(tailChecks.one piece663_1_0)) (by decide +kernel))
private theorem piece664_0_0 : rest store 664 0 0 = true := by decide +kernel
private theorem piece664_1_0 : rest store 664 1 0 = true := by decide +kernel
private theorem frame664 : portion store 664 1 := (portion.one (i:=664) (n:=2) (tailChecks.join
(tailChecks.one piece664_0_0)
(tailChecks.one piece664_1_0)) (by decide +kernel))
private theorem frame665 : portion store 665 1 := (portion.one (i:=665) (n:=1) (tailChecks.one (show rest store 665 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame666 : portion store 666 1 := (portion.one (i:=666) (n:=1) (tailChecks.one (show rest store 666 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame667 : portion store 667 1 := (portion.one (i:=667) (n:=1) (tailChecks.one (show rest store 667 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame668 : portion store 668 1 := (portion.one (i:=668) (n:=1) (tailChecks.one (show rest store 668 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame669 : portion store 669 1 := (portion.one (i:=669) (n:=1) (tailChecks.one (show rest store 669 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame670 : portion store 670 1 := (portion.one (i:=670) (n:=1) (tailChecks.one (show rest store 670 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame671 : portion store 671 1 := (portion.one (i:=671) (n:=1) (tailChecks.one (show rest store 671 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame672 : portion store 672 1 := (portion.one (i:=672) (n:=1) (tailChecks.one (show rest store 672 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame673 : portion store 673 1 := (portion.one (i:=673) (n:=1) (tailChecks.one (show rest store 673 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame674 : portion store 674 1 := (portion.one (i:=674) (n:=1) (tailChecks.one (show rest store 674 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame675 : portion store 675 1 := (portion.one (i:=675) (n:=1) (tailChecks.one (show rest store 675 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame676 : portion store 676 1 := (portion.one (i:=676) (n:=1) (tailChecks.one (show rest store 676 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame677 : portion store 677 1 := (portion.one (i:=677) (n:=1) (tailChecks.one (show rest store 677 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame678 : portion store 678 1 := (portion.one (i:=678) (n:=1) (tailChecks.one (show rest store 678 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame679 : portion store 679 1 := (portion.one (i:=679) (n:=1) (tailChecks.one (show rest store 679 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame680 : portion store 680 1 := (portion.one (i:=680) (n:=1) (tailChecks.one (show rest store 680 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame681 : portion store 681 1 := (portion.one (i:=681) (n:=1) (tailChecks.one (show rest store 681 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame682 : portion store 682 1 := (portion.one (i:=682) (n:=1) (tailChecks.one (show rest store 682 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame683 : portion store 683 1 := (portion.one (i:=683) (n:=1) (tailChecks.one (show rest store 683 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame684 : portion store 684 1 := (portion.one (i:=684) (n:=1) (tailChecks.one (show rest store 684 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame685 : portion store 685 1 := (portion.one (i:=685) (n:=1) (tailChecks.one (show rest store 685 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame686 : portion store 686 1 := (portion.one (i:=686) (n:=1) (tailChecks.one (show rest store 686 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame687 : portion store 687 1 := (portion.one (i:=687) (n:=1) (tailChecks.one (show rest store 687 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame688 : portion store 688 1 := (portion.one (i:=688) (n:=1) (tailChecks.one (show rest store 688 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame689 : portion store 689 1 := (portion.one (i:=689) (n:=1) (tailChecks.one (show rest store 689 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame690 : portion store 690 1 := (portion.one (i:=690) (n:=1) (tailChecks.one (show rest store 690 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame691 : portion store 691 1 := (portion.one (i:=691) (n:=1) (tailChecks.one (show rest store 691 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame692 : portion store 692 1 := (portion.one (i:=692) (n:=1) (tailChecks.one (show rest store 692 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame693 : portion store 693 1 := (portion.one (i:=693) (n:=1) (tailChecks.one (show rest store 693 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame694 : portion store 694 1 := (portion.one (i:=694) (n:=1) (tailChecks.one (show rest store 694 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame695 : portion store 695 1 := (portion.one (i:=695) (n:=1) (tailChecks.one (show rest store 695 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame696 : portion store 696 1 := (portion.one (i:=696) (n:=1) (tailChecks.one (show rest store 696 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame697 : portion store 697 1 := (portion.one (i:=697) (n:=1) (tailChecks.one (show rest store 697 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame698 : portion store 698 1 := (portion.one (i:=698) (n:=1) (tailChecks.one (show rest store 698 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame699 : portion store 699 1 := (portion.one (i:=699) (n:=1) (tailChecks.one (show rest store 699 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame700 : portion store 700 1 := (portion.one (i:=700) (n:=1) (tailChecks.one (show rest store 700 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame701 : portion store 701 1 := (portion.one (i:=701) (n:=1) (tailChecks.one (show rest store 701 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame702 : portion store 702 1 := (portion.one (i:=702) (n:=1) (tailChecks.one (show rest store 702 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame703 : portion store 703 1 := (portion.one (i:=703) (n:=1) (tailChecks.one (show rest store 703 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame704 : portion store 704 1 := (portion.one (i:=704) (n:=1) (tailChecks.one (show rest store 704 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame705 : portion store 705 1 := (portion.one (i:=705) (n:=1) (tailChecks.one (show rest store 705 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame706 : portion store 706 1 := (portion.one (i:=706) (n:=1) (tailChecks.one (show rest store 706 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame707 : portion store 707 1 := (portion.one (i:=707) (n:=1) (tailChecks.one (show rest store 707 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame708 : portion store 708 1 := (portion.one (i:=708) (n:=1) (tailChecks.one (show rest store 708 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame709 : portion store 709 1 := (portion.one (i:=709) (n:=1) (tailChecks.one (show rest store 709 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame710 : portion store 710 1 := (portion.one (i:=710) (n:=1) (tailChecks.one (show rest store 710 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame711 : portion store 711 1 := (portion.one (i:=711) (n:=1) (tailChecks.one (show rest store 711 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame712 : portion store 712 1 := (portion.one (i:=712) (n:=1) (tailChecks.one (show rest store 712 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame713 : portion store 713 1 := (portion.one (i:=713) (n:=1) (tailChecks.one (show rest store 713 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame714 : portion store 714 1 := (portion.one (i:=714) (n:=1) (tailChecks.one (show rest store 714 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame715 : portion store 715 1 := (portion.one (i:=715) (n:=1) (tailChecks.one (show rest store 715 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame716 : portion store 716 1 := (portion.one (i:=716) (n:=1) (tailChecks.one (show rest store 716 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame717 : portion store 717 1 := (portion.one (i:=717) (n:=1) (tailChecks.one (show rest store 717 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame718 : portion store 718 1 := (portion.one (i:=718) (n:=1) (tailChecks.one (show rest store 718 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame719 : portion store 719 1 := (portion.one (i:=719) (n:=1) (tailChecks.one (show rest store 719 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame720 : portion store 720 1 := (portion.one (i:=720) (n:=1) (tailChecks.one (show rest store 720 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame721 : portion store 721 1 := (portion.one (i:=721) (n:=1) (tailChecks.one (show rest store 721 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame722 : portion store 722 1 := (portion.one (i:=722) (n:=1) (tailChecks.one (show rest store 722 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame723 : portion store 723 1 := (portion.one (i:=723) (n:=1) (tailChecks.one (show rest store 723 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame724 : portion store 724 1 := (portion.one (i:=724) (n:=1) (tailChecks.one (show rest store 724 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame725 : portion store 725 1 := (portion.one (i:=725) (n:=1) (tailChecks.one (show rest store 725 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame726 : portion store 726 1 := (portion.one (i:=726) (n:=1) (tailChecks.one (show rest store 726 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame727 : portion store 727 1 := (portion.one (i:=727) (n:=1) (tailChecks.one (show rest store 727 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame728 : portion store 728 1 := (portion.one (i:=728) (n:=1) (tailChecks.one (show rest store 728 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame729 : portion store 729 1 := (portion.one (i:=729) (n:=1) (tailChecks.one (show rest store 729 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame730 : portion store 730 1 := (portion.one (i:=730) (n:=1) (tailChecks.one (show rest store 730 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame731 : portion store 731 1 := (portion.one (i:=731) (n:=1) (tailChecks.one (show rest store 731 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame732 : portion store 732 1 := (portion.one (i:=732) (n:=1) (tailChecks.one (show rest store 732 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame733 : portion store 733 1 := (portion.one (i:=733) (n:=1) (tailChecks.one (show rest store 733 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame734 : portion store 734 1 := (portion.one (i:=734) (n:=1) (tailChecks.one (show rest store 734 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame735 : portion store 735 1 := (portion.one (i:=735) (n:=1) (tailChecks.one (show rest store 735 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame736 : portion store 736 1 := (portion.one (i:=736) (n:=1) (tailChecks.one (show rest store 736 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame737 : portion store 737 1 := (portion.one (i:=737) (n:=1) (tailChecks.one (show rest store 737 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame738 : portion store 738 1 := (portion.one (i:=738) (n:=1) (tailChecks.one (show rest store 738 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame739 : portion store 739 1 := (portion.one (i:=739) (n:=1) (tailChecks.one (show rest store 739 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame740 : portion store 740 1 := (portion.one (i:=740) (n:=1) (tailChecks.one (show rest store 740 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame741 : portion store 741 1 := (portion.one (i:=741) (n:=1) (tailChecks.one (show rest store 741 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame742 : portion store 742 1 := (portion.one (i:=742) (n:=1) (tailChecks.one (show rest store 742 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame743 : portion store 743 1 := (portion.one (i:=743) (n:=1) (tailChecks.one (show rest store 743 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame744 : portion store 744 1 := (portion.one (i:=744) (n:=1) (tailChecks.one (show rest store 744 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame745 : portion store 745 1 := (portion.one (i:=745) (n:=1) (tailChecks.one (show rest store 745 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame746 : portion store 746 1 := (portion.one (i:=746) (n:=1) (tailChecks.one (show rest store 746 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame747 : portion store 747 1 := (portion.one (i:=747) (n:=1) (tailChecks.one (show rest store 747 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame748 : portion store 748 1 := (portion.one (i:=748) (n:=1) (tailChecks.one (show rest store 748 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame749 : portion store 749 1 := (portion.one (i:=749) (n:=1) (tailChecks.one (show rest store 749 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame750 : portion store 750 1 := (portion.one (i:=750) (n:=1) (tailChecks.one (show rest store 750 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame751 : portion store 751 1 := (portion.one (i:=751) (n:=1) (tailChecks.one (show rest store 751 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame752 : portion store 752 1 := (portion.one (i:=752) (n:=1) (tailChecks.one (show rest store 752 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame753 : portion store 753 1 := (portion.one (i:=753) (n:=1) (tailChecks.one (show rest store 753 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame754 : portion store 754 1 := (portion.one (i:=754) (n:=1) (tailChecks.one (show rest store 754 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame755 : portion store 755 1 := (portion.one (i:=755) (n:=1) (tailChecks.one (show rest store 755 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame756 : portion store 756 1 := (portion.one (i:=756) (n:=1) (tailChecks.one (show rest store 756 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame757 : portion store 757 1 := (portion.one (i:=757) (n:=1) (tailChecks.one (show rest store 757 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame758 : portion store 758 1 := (portion.one (i:=758) (n:=1) (tailChecks.one (show rest store 758 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame759 : portion store 759 1 := (portion.one (i:=759) (n:=1) (tailChecks.one (show rest store 759 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame760 : portion store 760 1 := (portion.one (i:=760) (n:=1) (tailChecks.one (show rest store 760 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame761 : portion store 761 1 := (portion.one (i:=761) (n:=1) (tailChecks.one (show rest store 761 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame762 : portion store 762 1 := (portion.one (i:=762) (n:=1) (tailChecks.one (show rest store 762 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame763 : portion store 763 1 := (portion.one (i:=763) (n:=1) (tailChecks.one (show rest store 763 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame764 : portion store 764 1 := (portion.one (i:=764) (n:=1) (tailChecks.one (show rest store 764 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame765 : portion store 765 1 := (portion.one (i:=765) (n:=1) (tailChecks.one (show rest store 765 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame766 : portion store 766 1 := (portion.one (i:=766) (n:=1) (tailChecks.one (show rest store 766 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame767 : portion store 767 1 := (portion.one (i:=767) (n:=1) (tailChecks.one (show rest store 767 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame768 : portion store 768 1 := (portion.one (i:=768) (n:=1) (tailChecks.one (show rest store 768 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame769 : portion store 769 1 := (portion.one (i:=769) (n:=1) (tailChecks.one (show rest store 769 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame770 : portion store 770 1 := (portion.one (i:=770) (n:=1) (tailChecks.one (show rest store 770 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame771 : portion store 771 1 := (portion.one (i:=771) (n:=1) (tailChecks.one (show rest store 771 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame772 : portion store 772 1 := (portion.one (i:=772) (n:=1) (tailChecks.one (show rest store 772 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame773 : portion store 773 1 := (portion.one (i:=773) (n:=1) (tailChecks.one (show rest store 773 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame774 : portion store 774 1 := (portion.one (i:=774) (n:=1) (tailChecks.one (show rest store 774 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame775 : portion store 775 1 := (portion.one (i:=775) (n:=1) (tailChecks.one (show rest store 775 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame776 : portion store 776 1 := (portion.one (i:=776) (n:=1) (tailChecks.one (show rest store 776 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame777 : portion store 777 1 := (portion.one (i:=777) (n:=1) (tailChecks.one (show rest store 777 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame778 : portion store 778 1 := (portion.one (i:=778) (n:=1) (tailChecks.one (show rest store 778 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame779 : portion store 779 1 := (portion.one (i:=779) (n:=1) (tailChecks.one (show rest store 779 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame780 : portion store 780 1 := (portion.one (i:=780) (n:=1) (tailChecks.one (show rest store 780 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame781 : portion store 781 1 := (portion.one (i:=781) (n:=1) (tailChecks.one (show rest store 781 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame782 : portion store 782 1 := (portion.one (i:=782) (n:=1) (tailChecks.one (show rest store 782 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame783 : portion store 783 1 := (portion.one (i:=783) (n:=1) (tailChecks.one (show rest store 783 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame784 : portion store 784 1 := (portion.one (i:=784) (n:=1) (tailChecks.one (show rest store 784 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame785 : portion store 785 1 := (portion.one (i:=785) (n:=1) (tailChecks.one (show rest store 785 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame786 : portion store 786 1 := (portion.one (i:=786) (n:=1) (tailChecks.one (show rest store 786 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame787 : portion store 787 1 := (portion.one (i:=787) (n:=1) (tailChecks.one (show rest store 787 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame788 : portion store 788 1 := (portion.one (i:=788) (n:=1) (tailChecks.one (show rest store 788 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame789 : portion store 789 1 := (portion.one (i:=789) (n:=1) (tailChecks.one (show rest store 789 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame790 : portion store 790 1 := (portion.one (i:=790) (n:=1) (tailChecks.one (show rest store 790 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame791 : portion store 791 1 := (portion.one (i:=791) (n:=1) (tailChecks.one (show rest store 791 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame792 : portion store 792 1 := (portion.one (i:=792) (n:=1) (tailChecks.one (show rest store 792 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame793 : portion store 793 1 := (portion.one (i:=793) (n:=1) (tailChecks.one (show rest store 793 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame794 : portion store 794 1 := (portion.one (i:=794) (n:=1) (tailChecks.one (show rest store 794 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame795 : portion store 795 1 := (portion.one (i:=795) (n:=1) (tailChecks.one (show rest store 795 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame796 : portion store 796 1 := (portion.one (i:=796) (n:=1) (tailChecks.one (show rest store 796 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame797 : portion store 797 1 := (portion.one (i:=797) (n:=1) (tailChecks.one (show rest store 797 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame798 : portion store 798 1 := (portion.one (i:=798) (n:=1) (tailChecks.one (show rest store 798 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame799 : portion store 799 1 := (portion.one (i:=799) (n:=1) (tailChecks.one (show rest store 799 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame800 : portion store 800 1 := (portion.one (i:=800) (n:=1) (tailChecks.one (show rest store 800 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame801 : portion store 801 1 := (portion.one (i:=801) (n:=1) (tailChecks.one (show rest store 801 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame802 : portion store 802 1 := (portion.one (i:=802) (n:=1) (tailChecks.one (show rest store 802 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame803 : portion store 803 1 := (portion.one (i:=803) (n:=1) (tailChecks.one (show rest store 803 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame804 : portion store 804 1 := (portion.one (i:=804) (n:=1) (tailChecks.one (show rest store 804 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame805 : portion store 805 1 := (portion.one (i:=805) (n:=1) (tailChecks.one (show rest store 805 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame806 : portion store 806 1 := (portion.one (i:=806) (n:=1) (tailChecks.one (show rest store 806 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame807 : portion store 807 1 := (portion.one (i:=807) (n:=1) (tailChecks.one (show rest store 807 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame808 : portion store 808 1 := (portion.one (i:=808) (n:=1) (tailChecks.one (show rest store 808 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame809 : portion store 809 1 := (portion.one (i:=809) (n:=1) (tailChecks.one (show rest store 809 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame810 : portion store 810 1 := (portion.one (i:=810) (n:=1) (tailChecks.one (show rest store 810 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame811 : portion store 811 1 := (portion.one (i:=811) (n:=1) (tailChecks.one (show rest store 811 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame812 : portion store 812 1 := (portion.one (i:=812) (n:=1) (tailChecks.one (show rest store 812 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame813 : portion store 813 1 := (portion.one (i:=813) (n:=1) (tailChecks.one (show rest store 813 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame814 : portion store 814 1 := (portion.one (i:=814) (n:=1) (tailChecks.one (show rest store 814 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame815 : portion store 815 1 := (portion.one (i:=815) (n:=1) (tailChecks.one (show rest store 815 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame816 : portion store 816 1 := (portion.one (i:=816) (n:=1) (tailChecks.one (show rest store 816 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame817 : portion store 817 1 := (portion.one (i:=817) (n:=1) (tailChecks.one (show rest store 817 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame818 : portion store 818 1 := (portion.one (i:=818) (n:=1) (tailChecks.one (show rest store 818 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame819 : portion store 819 1 := (portion.one (i:=819) (n:=1) (tailChecks.one (show rest store 819 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame820 : portion store 820 1 := (portion.one (i:=820) (n:=1) (tailChecks.one (show rest store 820 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame821 : portion store 821 1 := (portion.one (i:=821) (n:=1) (tailChecks.one (show rest store 821 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame822 : portion store 822 1 := (portion.one (i:=822) (n:=1) (tailChecks.one (show rest store 822 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame823 : portion store 823 1 := (portion.one (i:=823) (n:=1) (tailChecks.one (show rest store 823 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame824 : portion store 824 1 := (portion.one (i:=824) (n:=1) (tailChecks.one (show rest store 824 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame825 : portion store 825 1 := (portion.one (i:=825) (n:=1) (tailChecks.one (show rest store 825 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame826 : portion store 826 1 := (portion.one (i:=826) (n:=1) (tailChecks.one (show rest store 826 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame827 : portion store 827 1 := (portion.one (i:=827) (n:=1) (tailChecks.one (show rest store 827 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame828 : portion store 828 1 := (portion.one (i:=828) (n:=1) (tailChecks.one (show rest store 828 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame829 : portion store 829 1 := (portion.one (i:=829) (n:=1) (tailChecks.one (show rest store 829 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame830 : portion store 830 1 := (portion.one (i:=830) (n:=1) (tailChecks.one (show rest store 830 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame831 : portion store 831 1 := (portion.one (i:=831) (n:=1) (tailChecks.one (show rest store 831 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame832 : portion store 832 1 := (portion.one (i:=832) (n:=1) (tailChecks.one (show rest store 832 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame833 : portion store 833 1 := (portion.one (i:=833) (n:=1) (tailChecks.one (show rest store 833 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame834 : portion store 834 1 := (portion.one (i:=834) (n:=1) (tailChecks.one (show rest store 834 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame835 : portion store 835 1 := (portion.one (i:=835) (n:=1) (tailChecks.one (show rest store 835 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame836 : portion store 836 1 := (portion.one (i:=836) (n:=1) (tailChecks.one (show rest store 836 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame837 : portion store 837 1 := (portion.one (i:=837) (n:=1) (tailChecks.one (show rest store 837 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame838 : portion store 838 1 := (portion.one (i:=838) (n:=1) (tailChecks.one (show rest store 838 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame839 : portion store 839 1 := (portion.one (i:=839) (n:=1) (tailChecks.one (show rest store 839 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame840 : portion store 840 1 := (portion.one (i:=840) (n:=1) (tailChecks.one (show rest store 840 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame841 : portion store 841 1 := (portion.one (i:=841) (n:=1) (tailChecks.one (show rest store 841 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame842 : portion store 842 1 := (portion.one (i:=842) (n:=1) (tailChecks.one (show rest store 842 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame843 : portion store 843 1 := (portion.one (i:=843) (n:=1) (tailChecks.one (show rest store 843 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame844 : portion store 844 1 := (portion.one (i:=844) (n:=1) (tailChecks.one (show rest store 844 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame845 : portion store 845 1 := (portion.one (i:=845) (n:=1) (tailChecks.one (show rest store 845 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame846 : portion store 846 1 := (portion.one (i:=846) (n:=1) (tailChecks.one (show rest store 846 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame847 : portion store 847 1 := (portion.one (i:=847) (n:=1) (tailChecks.one (show rest store 847 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame848 : portion store 848 1 := (portion.one (i:=848) (n:=1) (tailChecks.one (show rest store 848 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame849 : portion store 849 1 := (portion.one (i:=849) (n:=1) (tailChecks.one (show rest store 849 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame850 : portion store 850 1 := (portion.one (i:=850) (n:=1) (tailChecks.one (show rest store 850 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame851 : portion store 851 1 := (portion.one (i:=851) (n:=1) (tailChecks.one (show rest store 851 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame852 : portion store 852 1 := (portion.one (i:=852) (n:=1) (tailChecks.one (show rest store 852 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame853 : portion store 853 1 := (portion.one (i:=853) (n:=1) (tailChecks.one (show rest store 853 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame854 : portion store 854 1 := (portion.one (i:=854) (n:=1) (tailChecks.one (show rest store 854 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame855 : portion store 855 1 := (portion.one (i:=855) (n:=1) (tailChecks.one (show rest store 855 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame856 : portion store 856 1 := (portion.one (i:=856) (n:=1) (tailChecks.one (show rest store 856 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame857 : portion store 857 1 := (portion.one (i:=857) (n:=1) (tailChecks.one (show rest store 857 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame858 : portion store 858 1 := (portion.one (i:=858) (n:=1) (tailChecks.one (show rest store 858 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame859 : portion store 859 1 := (portion.one (i:=859) (n:=1) (tailChecks.one (show rest store 859 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame860 : portion store 860 1 := (portion.one (i:=860) (n:=1) (tailChecks.one (show rest store 860 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame861 : portion store 861 1 := (portion.one (i:=861) (n:=1) (tailChecks.one (show rest store 861 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame862 : portion store 862 1 := (portion.one (i:=862) (n:=1) (tailChecks.one (show rest store 862 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame863 : portion store 863 1 := (portion.one (i:=863) (n:=1) (tailChecks.one (show rest store 863 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame864 : portion store 864 1 := (portion.one (i:=864) (n:=1) (tailChecks.one (show rest store 864 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame865 : portion store 865 1 := (portion.one (i:=865) (n:=1) (tailChecks.one (show rest store 865 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame866 : portion store 866 1 := (portion.one (i:=866) (n:=1) (tailChecks.one (show rest store 866 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame867 : portion store 867 1 := (portion.one (i:=867) (n:=1) (tailChecks.one (show rest store 867 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame868 : portion store 868 1 := (portion.one (i:=868) (n:=1) (tailChecks.one (show rest store 868 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame869 : portion store 869 1 := (portion.one (i:=869) (n:=1) (tailChecks.one (show rest store 869 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame870 : portion store 870 1 := (portion.one (i:=870) (n:=1) (tailChecks.one (show rest store 870 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame871 : portion store 871 1 := (portion.one (i:=871) (n:=1) (tailChecks.one (show rest store 871 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame872 : portion store 872 1 := (portion.one (i:=872) (n:=1) (tailChecks.one (show rest store 872 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame873 : portion store 873 1 := (portion.one (i:=873) (n:=1) (tailChecks.one (show rest store 873 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame874 : portion store 874 1 := (portion.one (i:=874) (n:=1) (tailChecks.one (show rest store 874 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame875 : portion store 875 1 := (portion.one (i:=875) (n:=1) (tailChecks.one (show rest store 875 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame876 : portion store 876 1 := (portion.one (i:=876) (n:=1) (tailChecks.one (show rest store 876 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame877 : portion store 877 1 := (portion.one (i:=877) (n:=1) (tailChecks.one (show rest store 877 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame878 : portion store 878 1 := (portion.one (i:=878) (n:=1) (tailChecks.one (show rest store 878 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame879 : portion store 879 1 := (portion.one (i:=879) (n:=1) (tailChecks.one (show rest store 879 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame880 : portion store 880 1 := (portion.one (i:=880) (n:=1) (tailChecks.one (show rest store 880 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame881 : portion store 881 1 := (portion.one (i:=881) (n:=1) (tailChecks.one (show rest store 881 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame882 : portion store 882 1 := (portion.one (i:=882) (n:=1) (tailChecks.one (show rest store 882 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame883 : portion store 883 1 := (portion.one (i:=883) (n:=1) (tailChecks.one (show rest store 883 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame884 : portion store 884 1 := (portion.one (i:=884) (n:=1) (tailChecks.one (show rest store 884 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame885 : portion store 885 1 := (portion.one (i:=885) (n:=1) (tailChecks.one (show rest store 885 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame886 : portion store 886 1 := (portion.one (i:=886) (n:=1) (tailChecks.one (show rest store 886 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame887 : portion store 887 1 := (portion.one (i:=887) (n:=1) (tailChecks.one (show rest store 887 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame888 : portion store 888 1 := (portion.one (i:=888) (n:=1) (tailChecks.one (show rest store 888 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame889 : portion store 889 1 := (portion.one (i:=889) (n:=1) (tailChecks.one (show rest store 889 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame890 : portion store 890 1 := (portion.one (i:=890) (n:=1) (tailChecks.one (show rest store 890 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame891 : portion store 891 1 := (portion.one (i:=891) (n:=1) (tailChecks.one (show rest store 891 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame892 : portion store 892 1 := (portion.one (i:=892) (n:=1) (tailChecks.one (show rest store 892 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame893 : portion store 893 1 := (portion.one (i:=893) (n:=1) (tailChecks.one (show rest store 893 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame894 : portion store 894 1 := (portion.one (i:=894) (n:=1) (tailChecks.one (show rest store 894 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame895 : portion store 895 1 := (portion.one (i:=895) (n:=1) (tailChecks.one (show rest store 895 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame896 : portion store 896 1 := (portion.one (i:=896) (n:=1) (tailChecks.one (show rest store 896 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame897 : portion store 897 1 := (portion.one (i:=897) (n:=1) (tailChecks.one (show rest store 897 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame898 : portion store 898 1 := (portion.one (i:=898) (n:=1) (tailChecks.one (show rest store 898 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame899 : portion store 899 1 := (portion.one (i:=899) (n:=1) (tailChecks.one (show rest store 899 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame900 : portion store 900 1 := (portion.one (i:=900) (n:=1) (tailChecks.one (show rest store 900 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame901 : portion store 901 1 := (portion.one (i:=901) (n:=1) (tailChecks.one (show rest store 901 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame902 : portion store 902 1 := (portion.one (i:=902) (n:=1) (tailChecks.one (show rest store 902 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame903 : portion store 903 1 := (portion.one (i:=903) (n:=1) (tailChecks.one (show rest store 903 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame904 : portion store 904 1 := (portion.one (i:=904) (n:=1) (tailChecks.one (show rest store 904 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame905 : portion store 905 1 := (portion.one (i:=905) (n:=1) (tailChecks.one (show rest store 905 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame906 : portion store 906 1 := (portion.one (i:=906) (n:=1) (tailChecks.one (show rest store 906 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame907 : portion store 907 1 := (portion.one (i:=907) (n:=1) (tailChecks.one (show rest store 907 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame908 : portion store 908 1 := (portion.one (i:=908) (n:=1) (tailChecks.one (show rest store 908 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame909 : portion store 909 1 := (portion.one (i:=909) (n:=1) (tailChecks.one (show rest store 909 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame910 : portion store 910 1 := (portion.one (i:=910) (n:=1) (tailChecks.one (show rest store 910 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame911 : portion store 911 1 := (portion.one (i:=911) (n:=1) (tailChecks.one (show rest store 911 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame912 : portion store 912 1 := (portion.one (i:=912) (n:=1) (tailChecks.one (show rest store 912 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame913 : portion store 913 1 := (portion.one (i:=913) (n:=1) (tailChecks.one (show rest store 913 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame914 : portion store 914 1 := (portion.one (i:=914) (n:=1) (tailChecks.one (show rest store 914 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame915 : portion store 915 1 := (portion.one (i:=915) (n:=1) (tailChecks.one (show rest store 915 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame916 : portion store 916 1 := (portion.one (i:=916) (n:=1) (tailChecks.one (show rest store 916 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame917 : portion store 917 1 := (portion.one (i:=917) (n:=1) (tailChecks.one (show rest store 917 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame918 : portion store 918 1 := (portion.one (i:=918) (n:=1) (tailChecks.one (show rest store 918 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame919 : portion store 919 1 := (portion.one (i:=919) (n:=1) (tailChecks.one (show rest store 919 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame920 : portion store 920 1 := (portion.one (i:=920) (n:=1) (tailChecks.one (show rest store 920 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame921 : portion store 921 1 := (portion.one (i:=921) (n:=1) (tailChecks.one (show rest store 921 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame922 : portion store 922 1 := (portion.one (i:=922) (n:=1) (tailChecks.one (show rest store 922 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame923 : portion store 923 1 := (portion.one (i:=923) (n:=1) (tailChecks.one (show rest store 923 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame924 : portion store 924 1 := (portion.one (i:=924) (n:=1) (tailChecks.one (show rest store 924 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame925 : portion store 925 1 := (portion.one (i:=925) (n:=1) (tailChecks.one (show rest store 925 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame926 : portion store 926 1 := (portion.one (i:=926) (n:=1) (tailChecks.one (show rest store 926 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame927 : portion store 927 1 := (portion.one (i:=927) (n:=1) (tailChecks.one (show rest store 927 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame928 : portion store 928 1 := (portion.one (i:=928) (n:=1) (tailChecks.one (show rest store 928 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame929 : portion store 929 1 := (portion.one (i:=929) (n:=1) (tailChecks.one (show rest store 929 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame930 : portion store 930 1 := (portion.one (i:=930) (n:=1) (tailChecks.one (show rest store 930 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame931 : portion store 931 1 := (portion.one (i:=931) (n:=1) (tailChecks.one (show rest store 931 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame932 : portion store 932 1 := (portion.one (i:=932) (n:=1) (tailChecks.one (show rest store 932 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame933 : portion store 933 1 := (portion.one (i:=933) (n:=1) (tailChecks.one (show rest store 933 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame934 : portion store 934 1 := (portion.one (i:=934) (n:=1) (tailChecks.one (show rest store 934 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame935 : portion store 935 1 := (portion.one (i:=935) (n:=1) (tailChecks.one (show rest store 935 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame936 : portion store 936 1 := (portion.one (i:=936) (n:=1) (tailChecks.one (show rest store 936 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame937 : portion store 937 1 := (portion.one (i:=937) (n:=1) (tailChecks.one (show rest store 937 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame938 : portion store 938 1 := (portion.one (i:=938) (n:=1) (tailChecks.one (show rest store 938 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame939 : portion store 939 1 := (portion.one (i:=939) (n:=1) (tailChecks.one (show rest store 939 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame940 : portion store 940 1 := (portion.one (i:=940) (n:=1) (tailChecks.one (show rest store 940 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame941 : portion store 941 1 := (portion.one (i:=941) (n:=1) (tailChecks.one (show rest store 941 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame942 : portion store 942 1 := (portion.one (i:=942) (n:=1) (tailChecks.one (show rest store 942 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame943 : portion store 943 1 := (portion.one (i:=943) (n:=1) (tailChecks.one (show rest store 943 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame944 : portion store 944 1 := (portion.one (i:=944) (n:=1) (tailChecks.one (show rest store 944 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame945 : portion store 945 1 := (portion.one (i:=945) (n:=1) (tailChecks.one (show rest store 945 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame946 : portion store 946 1 := (portion.one (i:=946) (n:=1) (tailChecks.one (show rest store 946 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame947 : portion store 947 1 := (portion.one (i:=947) (n:=1) (tailChecks.one (show rest store 947 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame948 : portion store 948 1 := (portion.one (i:=948) (n:=1) (tailChecks.one (show rest store 948 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame949 : portion store 949 1 := (portion.one (i:=949) (n:=1) (tailChecks.one (show rest store 949 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame950 : portion store 950 1 := (portion.one (i:=950) (n:=1) (tailChecks.one (show rest store 950 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame951 : portion store 951 1 := (portion.one (i:=951) (n:=1) (tailChecks.one (show rest store 951 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame952 : portion store 952 1 := (portion.one (i:=952) (n:=1) (tailChecks.one (show rest store 952 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame953 : portion store 953 1 := (portion.one (i:=953) (n:=1) (tailChecks.one (show rest store 953 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame954 : portion store 954 1 := (portion.one (i:=954) (n:=1) (tailChecks.one (show rest store 954 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame955 : portion store 955 1 := (portion.one (i:=955) (n:=1) (tailChecks.one (show rest store 955 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame956 : portion store 956 1 := (portion.one (i:=956) (n:=1) (tailChecks.one (show rest store 956 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame957 : portion store 957 1 := (portion.one (i:=957) (n:=1) (tailChecks.one (show rest store 957 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame958 : portion store 958 1 := (portion.one (i:=958) (n:=1) (tailChecks.one (show rest store 958 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame959 : portion store 959 1 := (portion.one (i:=959) (n:=1) (tailChecks.one (show rest store 959 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame960 : portion store 960 1 := (portion.one (i:=960) (n:=1) (tailChecks.one (show rest store 960 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame961 : portion store 961 1 := (portion.one (i:=961) (n:=1) (tailChecks.one (show rest store 961 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame962 : portion store 962 1 := (portion.one (i:=962) (n:=1) (tailChecks.one (show rest store 962 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame963 : portion store 963 1 := (portion.one (i:=963) (n:=1) (tailChecks.one (show rest store 963 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame964 : portion store 964 1 := (portion.one (i:=964) (n:=1) (tailChecks.one (show rest store 964 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame965 : portion store 965 1 := (portion.one (i:=965) (n:=1) (tailChecks.one (show rest store 965 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame966 : portion store 966 1 := (portion.one (i:=966) (n:=1) (tailChecks.one (show rest store 966 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame967 : portion store 967 1 := (portion.one (i:=967) (n:=1) (tailChecks.one (show rest store 967 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame968 : portion store 968 1 := (portion.one (i:=968) (n:=1) (tailChecks.one (show rest store 968 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame969 : portion store 969 1 := (portion.one (i:=969) (n:=1) (tailChecks.one (show rest store 969 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame970 : portion store 970 1 := (portion.one (i:=970) (n:=1) (tailChecks.one (show rest store 970 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame971 : portion store 971 1 := (portion.one (i:=971) (n:=1) (tailChecks.one (show rest store 971 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame972 : portion store 972 1 := (portion.one (i:=972) (n:=1) (tailChecks.one (show rest store 972 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame973 : portion store 973 1 := (portion.one (i:=973) (n:=1) (tailChecks.one (show rest store 973 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame974 : portion store 974 1 := (portion.one (i:=974) (n:=1) (tailChecks.one (show rest store 974 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame975 : portion store 975 1 := (portion.one (i:=975) (n:=1) (tailChecks.one (show rest store 975 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame976 : portion store 976 1 := (portion.one (i:=976) (n:=1) (tailChecks.one (show rest store 976 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame977 : portion store 977 1 := (portion.one (i:=977) (n:=1) (tailChecks.one (show rest store 977 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame978 : portion store 978 1 := (portion.one (i:=978) (n:=1) (tailChecks.one (show rest store 978 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame979 : portion store 979 1 := (portion.one (i:=979) (n:=1) (tailChecks.one (show rest store 979 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame980 : portion store 980 1 := (portion.one (i:=980) (n:=1) (tailChecks.one (show rest store 980 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame981 : portion store 981 1 := (portion.one (i:=981) (n:=1) (tailChecks.one (show rest store 981 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame982 : portion store 982 1 := (portion.one (i:=982) (n:=1) (tailChecks.one (show rest store 982 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame983 : portion store 983 1 := (portion.one (i:=983) (n:=1) (tailChecks.one (show rest store 983 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame984 : portion store 984 1 := (portion.one (i:=984) (n:=1) (tailChecks.one (show rest store 984 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame985 : portion store 985 1 := (portion.one (i:=985) (n:=1) (tailChecks.one (show rest store 985 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame986 : portion store 986 1 := (portion.one (i:=986) (n:=1) (tailChecks.one (show rest store 986 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame987 : portion store 987 1 := (portion.one (i:=987) (n:=1) (tailChecks.one (show rest store 987 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame988 : portion store 988 1 := (portion.one (i:=988) (n:=1) (tailChecks.one (show rest store 988 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame989 : portion store 989 1 := (portion.one (i:=989) (n:=1) (tailChecks.one (show rest store 989 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame990 : portion store 990 1 := (portion.one (i:=990) (n:=1) (tailChecks.one (show rest store 990 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame991 : portion store 991 1 := (portion.one (i:=991) (n:=1) (tailChecks.one (show rest store 991 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece992_0_0 : rest store 992 0 0 = true := by decide +kernel
private theorem piece992_1_0 : rest store 992 1 0 = true := by decide +kernel
private theorem piece992_2_0 : rest store 992 2 0 = true := by decide +kernel
private theorem piece992_3_0 : rest store 992 3 0 = true := by decide +kernel
private theorem piece992_4_0 : rest store 992 4 0 = true := by decide +kernel
private theorem piece992_5_0 : rest store 992 5 0 = true := by decide +kernel
private theorem piece992_6_0 : rest store 992 6 0 = true := by decide +kernel
private theorem piece992_7_0 : rest store 992 7 0 = true := by decide +kernel
private theorem piece992_8_0 : rest store 992 8 0 = true := by decide +kernel
private theorem piece992_9_0 : rest store 992 9 0 = true := by decide +kernel
private theorem piece992_10_0 : rest store 992 10 0 = true := by decide +kernel
private theorem piece992_11_0 : rest store 992 11 0 = true := by decide +kernel
private theorem piece992_12_0 : rest store 992 12 0 = true := by decide +kernel
private theorem piece992_13_0 : rest store 992 13 0 = true := by decide +kernel
private theorem piece992_14_0 : rest store 992 14 0 = true := by decide +kernel
private theorem piece992_15_0 : rest store 992 15 0 = true := by decide +kernel
private theorem piece992_16_0 : rest store 992 16 0 = true := by decide +kernel
private theorem piece992_17_0 : rest store 992 17 0 = true := by decide +kernel
private theorem piece992_18_0 : rest store 992 18 0 = true := by decide +kernel
private theorem piece992_19_0 : rest store 992 19 0 = true := by decide +kernel
private theorem frame992 : portion store 992 1 := (portion.one (i:=992) (n:=20) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece992_0_0)
(tailChecks.one piece992_1_0))
(tailChecks.join
(tailChecks.one piece992_2_0)
(tailChecks.join
(tailChecks.one piece992_3_0)
(tailChecks.one piece992_4_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece992_5_0)
(tailChecks.one piece992_6_0))
(tailChecks.join
(tailChecks.one piece992_7_0)
(tailChecks.join
(tailChecks.one piece992_8_0)
(tailChecks.one piece992_9_0)))))
(tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece992_10_0)
(tailChecks.one piece992_11_0))
(tailChecks.join
(tailChecks.one piece992_12_0)
(tailChecks.join
(tailChecks.one piece992_13_0)
(tailChecks.one piece992_14_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece992_15_0)
(tailChecks.one piece992_16_0))
(tailChecks.join
(tailChecks.one piece992_17_0)
(tailChecks.join
(tailChecks.one piece992_18_0)
(tailChecks.one piece992_19_0)))))) (by decide +kernel))
theorem part11 : portion store 658 335 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame658
frame659)
(portion.join
frame660
(portion.join
frame661
frame662)))
(portion.join
(portion.join
frame663
frame664)
(portion.join
frame665
(portion.join
frame666
frame667))))
(portion.join
(portion.join
(portion.join
frame668
frame669)
(portion.join
frame670
(portion.join
frame671
frame672)))
(portion.join
(portion.join
frame673
frame674)
(portion.join
frame675
(portion.join
frame676
frame677)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame678
frame679)
(portion.join
frame680
(portion.join
frame681
frame682)))
(portion.join
(portion.join
frame683
frame684)
(portion.join
frame685
(portion.join
frame686
frame687))))
(portion.join
(portion.join
(portion.join
frame688
frame689)
(portion.join
frame690
(portion.join
frame691
frame692)))
(portion.join
(portion.join
frame693
(portion.join
frame694
frame695))
(portion.join
frame696
(portion.join
frame697
frame698))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame699
frame700)
(portion.join
frame701
(portion.join
frame702
frame703)))
(portion.join
(portion.join
frame704
frame705)
(portion.join
frame706
(portion.join
frame707
frame708))))
(portion.join
(portion.join
(portion.join
frame709
frame710)
(portion.join
frame711
(portion.join
frame712
frame713)))
(portion.join
(portion.join
frame714
(portion.join
frame715
frame716))
(portion.join
frame717
(portion.join
frame718
frame719)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame720
frame721)
(portion.join
frame722
(portion.join
frame723
frame724)))
(portion.join
(portion.join
frame725
frame726)
(portion.join
frame727
(portion.join
frame728
frame729))))
(portion.join
(portion.join
(portion.join
frame730
frame731)
(portion.join
frame732
(portion.join
frame733
frame734)))
(portion.join
(portion.join
frame735
(portion.join
frame736
frame737))
(portion.join
frame738
(portion.join
frame739
frame740)))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame741
frame742)
(portion.join
frame743
(portion.join
frame744
frame745)))
(portion.join
(portion.join
frame746
frame747)
(portion.join
frame748
(portion.join
frame749
frame750))))
(portion.join
(portion.join
(portion.join
frame751
frame752)
(portion.join
frame753
(portion.join
frame754
frame755)))
(portion.join
(portion.join
frame756
(portion.join
frame757
frame758))
(portion.join
frame759
(portion.join
frame760
frame761)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame762
frame763)
(portion.join
frame764
(portion.join
frame765
frame766)))
(portion.join
(portion.join
frame767
frame768)
(portion.join
frame769
(portion.join
frame770
frame771))))
(portion.join
(portion.join
(portion.join
frame772
frame773)
(portion.join
frame774
(portion.join
frame775
frame776)))
(portion.join
(portion.join
frame777
(portion.join
frame778
frame779))
(portion.join
frame780
(portion.join
frame781
frame782))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame783
frame784)
(portion.join
frame785
(portion.join
frame786
frame787)))
(portion.join
(portion.join
frame788
frame789)
(portion.join
frame790
(portion.join
frame791
frame792))))
(portion.join
(portion.join
(portion.join
frame793
frame794)
(portion.join
frame795
(portion.join
frame796
frame797)))
(portion.join
(portion.join
frame798
(portion.join
frame799
frame800))
(portion.join
frame801
(portion.join
frame802
frame803)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame804
frame805)
(portion.join
frame806
(portion.join
frame807
frame808)))
(portion.join
(portion.join
frame809
frame810)
(portion.join
frame811
(portion.join
frame812
frame813))))
(portion.join
(portion.join
(portion.join
frame814
frame815)
(portion.join
frame816
(portion.join
frame817
frame818)))
(portion.join
(portion.join
frame819
(portion.join
frame820
frame821))
(portion.join
frame822
(portion.join
frame823
frame824))))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame825
frame826)
(portion.join
frame827
(portion.join
frame828
frame829)))
(portion.join
(portion.join
frame830
frame831)
(portion.join
frame832
(portion.join
frame833
frame834))))
(portion.join
(portion.join
(portion.join
frame835
frame836)
(portion.join
frame837
(portion.join
frame838
frame839)))
(portion.join
(portion.join
frame840
(portion.join
frame841
frame842))
(portion.join
frame843
(portion.join
frame844
frame845)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame846
frame847)
(portion.join
frame848
(portion.join
frame849
frame850)))
(portion.join
(portion.join
frame851
frame852)
(portion.join
frame853
(portion.join
frame854
frame855))))
(portion.join
(portion.join
(portion.join
frame856
frame857)
(portion.join
frame858
(portion.join
frame859
frame860)))
(portion.join
(portion.join
frame861
(portion.join
frame862
frame863))
(portion.join
frame864
(portion.join
frame865
frame866))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame867
frame868)
(portion.join
frame869
(portion.join
frame870
frame871)))
(portion.join
(portion.join
frame872
frame873)
(portion.join
frame874
(portion.join
frame875
frame876))))
(portion.join
(portion.join
(portion.join
frame877
frame878)
(portion.join
frame879
(portion.join
frame880
frame881)))
(portion.join
(portion.join
frame882
(portion.join
frame883
frame884))
(portion.join
frame885
(portion.join
frame886
frame887)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame888
frame889)
(portion.join
frame890
(portion.join
frame891
frame892)))
(portion.join
(portion.join
frame893
frame894)
(portion.join
frame895
(portion.join
frame896
frame897))))
(portion.join
(portion.join
(portion.join
frame898
frame899)
(portion.join
frame900
(portion.join
frame901
frame902)))
(portion.join
(portion.join
frame903
(portion.join
frame904
frame905))
(portion.join
frame906
(portion.join
frame907
frame908)))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame909
frame910)
(portion.join
frame911
(portion.join
frame912
frame913)))
(portion.join
(portion.join
frame914
frame915)
(portion.join
frame916
(portion.join
frame917
frame918))))
(portion.join
(portion.join
(portion.join
frame919
frame920)
(portion.join
frame921
(portion.join
frame922
frame923)))
(portion.join
(portion.join
frame924
(portion.join
frame925
frame926))
(portion.join
frame927
(portion.join
frame928
frame929)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame930
frame931)
(portion.join
frame932
(portion.join
frame933
frame934)))
(portion.join
(portion.join
frame935
frame936)
(portion.join
frame937
(portion.join
frame938
frame939))))
(portion.join
(portion.join
(portion.join
frame940
frame941)
(portion.join
frame942
(portion.join
frame943
frame944)))
(portion.join
(portion.join
frame945
(portion.join
frame946
frame947))
(portion.join
frame948
(portion.join
frame949
frame950))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame951
frame952)
(portion.join
frame953
(portion.join
frame954
frame955)))
(portion.join
(portion.join
frame956
frame957)
(portion.join
frame958
(portion.join
frame959
frame960))))
(portion.join
(portion.join
(portion.join
frame961
frame962)
(portion.join
frame963
(portion.join
frame964
frame965)))
(portion.join
(portion.join
frame966
(portion.join
frame967
frame968))
(portion.join
frame969
(portion.join
frame970
frame971)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame972
frame973)
(portion.join
frame974
(portion.join
frame975
frame976)))
(portion.join
(portion.join
frame977
frame978)
(portion.join
frame979
(portion.join
frame980
frame981))))
(portion.join
(portion.join
(portion.join
frame982
frame983)
(portion.join
frame984
(portion.join
frame985
frame986)))
(portion.join
(portion.join
frame987
(portion.join
frame988
frame989))
(portion.join
frame990
(portion.join
frame991
frame992)))))))))
end SquareFreeLists.QueryBatch
