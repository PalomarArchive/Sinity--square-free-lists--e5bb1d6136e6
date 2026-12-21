module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece58_0_0 : rest store 58 0 0 = true := by decide +kernel
private theorem piece58_1_0 : rest store 58 1 0 = true := by decide +kernel
private theorem piece58_2_0 : rest store 58 2 0 = true := by decide +kernel
private theorem piece58_3_0 : rest store 58 3 0 = true := by decide +kernel
private theorem piece58_4_0 : rest store 58 4 0 = true := by decide +kernel
private theorem piece58_5_0 : rest store 58 5 0 = true := by decide +kernel
private theorem piece58_6_0 : rest store 58 6 0 = true := by decide +kernel
private theorem piece58_7_0 : rest store 58 7 0 = true := by decide +kernel
private theorem piece58_8_0 : rest store 58 8 0 = true := by decide +kernel
private theorem frame58 : portion store 58 1 := (portion.one (i:=58) (n:=9) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece58_0_0)
(tailChecks.one piece58_1_0))
(tailChecks.join
(tailChecks.one piece58_2_0)
(tailChecks.one piece58_3_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece58_4_0)
(tailChecks.one piece58_5_0))
(tailChecks.join
(tailChecks.one piece58_6_0)
(tailChecks.join
(tailChecks.one piece58_7_0)
(tailChecks.one piece58_8_0))))) (by decide +kernel))
private theorem piece59_0_0 : rest store 59 0 0 = true := by decide +kernel
private theorem piece59_1_0 : rest store 59 1 0 = true := by decide +kernel
private theorem piece59_2_0 : rest store 59 2 0 = true := by decide +kernel
private theorem piece59_3_0 : rest store 59 3 0 = true := by decide +kernel
private theorem piece59_4_0 : rest store 59 4 0 = true := by decide +kernel
private theorem frame59 : portion store 59 1 := (portion.one (i:=59) (n:=5) (tailChecks.join
(tailChecks.join
(tailChecks.one piece59_0_0)
(tailChecks.one piece59_1_0))
(tailChecks.join
(tailChecks.one piece59_2_0)
(tailChecks.join
(tailChecks.one piece59_3_0)
(tailChecks.one piece59_4_0)))) (by decide +kernel))
private theorem piece60_0_0 : rest store 60 0 0 = true := by decide +kernel
private theorem piece60_1_0 : rest store 60 1 0 = true := by decide +kernel
private theorem piece60_2_0 : rest store 60 2 0 = true := by decide +kernel
private theorem frame60 : portion store 60 1 := (portion.one (i:=60) (n:=3) (tailChecks.join
(tailChecks.one piece60_0_0)
(tailChecks.join
(tailChecks.one piece60_1_0)
(tailChecks.one piece60_2_0))) (by decide +kernel))
private theorem piece61_0_0 : rest store 61 0 0 = true := by decide +kernel
private theorem piece61_1_0 : rest store 61 1 0 = true := by decide +kernel
private theorem piece61_2_0 : rest store 61 2 0 = true := by decide +kernel
private theorem frame61 : portion store 61 1 := (portion.one (i:=61) (n:=3) (tailChecks.join
(tailChecks.one piece61_0_0)
(tailChecks.join
(tailChecks.one piece61_1_0)
(tailChecks.one piece61_2_0))) (by decide +kernel))
private theorem piece62_0_0 : rest store 62 0 0 = true := by decide +kernel
private theorem piece62_1_0 : rest store 62 1 0 = true := by decide +kernel
private theorem piece62_2_0 : rest store 62 2 0 = true := by decide +kernel
private theorem frame62 : portion store 62 1 := (portion.one (i:=62) (n:=3) (tailChecks.join
(tailChecks.one piece62_0_0)
(tailChecks.join
(tailChecks.one piece62_1_0)
(tailChecks.one piece62_2_0))) (by decide +kernel))
private theorem piece63_0_0 : rest store 63 0 0 = true := by decide +kernel
private theorem piece63_1_0 : rest store 63 1 0 = true := by decide +kernel
private theorem piece63_2_0 : rest store 63 2 0 = true := by decide +kernel
private theorem frame63 : portion store 63 1 := (portion.one (i:=63) (n:=3) (tailChecks.join
(tailChecks.one piece63_0_0)
(tailChecks.join
(tailChecks.one piece63_1_0)
(tailChecks.one piece63_2_0))) (by decide +kernel))
private theorem piece64_0_0 : rest store 64 0 0 = true := by decide +kernel
private theorem piece64_1_0 : rest store 64 1 0 = true := by decide +kernel
private theorem piece64_2_0 : rest store 64 2 0 = true := by decide +kernel
private theorem frame64 : portion store 64 1 := (portion.one (i:=64) (n:=3) (tailChecks.join
(tailChecks.one piece64_0_0)
(tailChecks.join
(tailChecks.one piece64_1_0)
(tailChecks.one piece64_2_0))) (by decide +kernel))
private theorem piece65_0_0 : rest store 65 0 0 = true := by decide +kernel
private theorem piece65_1_0 : rest store 65 1 0 = true := by decide +kernel
private theorem piece65_2_0 : rest store 65 2 0 = true := by decide +kernel
private theorem frame65 : portion store 65 1 := (portion.one (i:=65) (n:=3) (tailChecks.join
(tailChecks.one piece65_0_0)
(tailChecks.join
(tailChecks.one piece65_1_0)
(tailChecks.one piece65_2_0))) (by decide +kernel))
private theorem piece66_0_0 : rest store 66 0 0 = true := by decide +kernel
private theorem piece66_1_0 : rest store 66 1 0 = true := by decide +kernel
private theorem piece66_2_0 : rest store 66 2 0 = true := by decide +kernel
private theorem frame66 : portion store 66 1 := (portion.one (i:=66) (n:=3) (tailChecks.join
(tailChecks.one piece66_0_0)
(tailChecks.join
(tailChecks.one piece66_1_0)
(tailChecks.one piece66_2_0))) (by decide +kernel))
private theorem piece67_0_0 : rest store 67 0 0 = true := by decide +kernel
private theorem piece67_1_0 : rest store 67 1 0 = true := by decide +kernel
private theorem frame67 : portion store 67 1 := (portion.one (i:=67) (n:=2) (tailChecks.join
(tailChecks.one piece67_0_0)
(tailChecks.one piece67_1_0)) (by decide +kernel))
private theorem piece68_0_0 : rest store 68 0 0 = true := by decide +kernel
private theorem piece68_1_0 : rest store 68 1 0 = true := by decide +kernel
private theorem piece68_2_0 : rest store 68 2 0 = true := by decide +kernel
private theorem frame68 : portion store 68 1 := (portion.one (i:=68) (n:=3) (tailChecks.join
(tailChecks.one piece68_0_0)
(tailChecks.join
(tailChecks.one piece68_1_0)
(tailChecks.one piece68_2_0))) (by decide +kernel))
private theorem frame69 : portion store 69 1 := (portion.one (i:=69) (n:=1) (tailChecks.one (show rest store 69 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame70 : portion store 70 1 := (portion.one (i:=70) (n:=1) (tailChecks.one (show rest store 70 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece71_0_0 : rest store 71 0 0 = true := by decide +kernel
private theorem piece71_1_0 : rest store 71 1 0 = true := by decide +kernel
private theorem frame71 : portion store 71 1 := (portion.one (i:=71) (n:=2) (tailChecks.join
(tailChecks.one piece71_0_0)
(tailChecks.one piece71_1_0)) (by decide +kernel))
private theorem piece72_0_0 : rest store 72 0 0 = true := by decide +kernel
private theorem piece72_1_0 : rest store 72 1 0 = true := by decide +kernel
private theorem frame72 : portion store 72 1 := (portion.one (i:=72) (n:=2) (tailChecks.join
(tailChecks.one piece72_0_0)
(tailChecks.one piece72_1_0)) (by decide +kernel))
private theorem piece73_0_0 : rest store 73 0 0 = true := by decide +kernel
private theorem piece73_1_0 : rest store 73 1 0 = true := by decide +kernel
private theorem frame73 : portion store 73 1 := (portion.one (i:=73) (n:=2) (tailChecks.join
(tailChecks.one piece73_0_0)
(tailChecks.one piece73_1_0)) (by decide +kernel))
private theorem piece74_0_0 : rest store 74 0 0 = true := by decide +kernel
private theorem piece74_1_0 : rest store 74 1 0 = true := by decide +kernel
private theorem frame74 : portion store 74 1 := (portion.one (i:=74) (n:=2) (tailChecks.join
(tailChecks.one piece74_0_0)
(tailChecks.one piece74_1_0)) (by decide +kernel))
private theorem piece75_0_0 : rest store 75 0 0 = true := by decide +kernel
private theorem piece75_1_0 : rest store 75 1 0 = true := by decide +kernel
private theorem frame75 : portion store 75 1 := (portion.one (i:=75) (n:=2) (tailChecks.join
(tailChecks.one piece75_0_0)
(tailChecks.one piece75_1_0)) (by decide +kernel))
private theorem piece76_0_0 : rest store 76 0 0 = true := by decide +kernel
private theorem piece76_1_0 : rest store 76 1 0 = true := by decide +kernel
private theorem frame76 : portion store 76 1 := (portion.one (i:=76) (n:=2) (tailChecks.join
(tailChecks.one piece76_0_0)
(tailChecks.one piece76_1_0)) (by decide +kernel))
private theorem piece77_0_0 : rest store 77 0 0 = true := by decide +kernel
private theorem piece77_1_0 : rest store 77 1 0 = true := by decide +kernel
private theorem frame77 : portion store 77 1 := (portion.one (i:=77) (n:=2) (tailChecks.join
(tailChecks.one piece77_0_0)
(tailChecks.one piece77_1_0)) (by decide +kernel))
private theorem piece78_0_0 : rest store 78 0 0 = true := by decide +kernel
private theorem piece78_1_0 : rest store 78 1 0 = true := by decide +kernel
private theorem frame78 : portion store 78 1 := (portion.one (i:=78) (n:=2) (tailChecks.join
(tailChecks.one piece78_0_0)
(tailChecks.one piece78_1_0)) (by decide +kernel))
private theorem piece79_0_0 : rest store 79 0 0 = true := by decide +kernel
private theorem piece79_1_0 : rest store 79 1 0 = true := by decide +kernel
private theorem frame79 : portion store 79 1 := (portion.one (i:=79) (n:=2) (tailChecks.join
(tailChecks.one piece79_0_0)
(tailChecks.one piece79_1_0)) (by decide +kernel))
private theorem piece80_0_0 : rest store 80 0 0 = true := by decide +kernel
private theorem piece80_1_0 : rest store 80 1 0 = true := by decide +kernel
private theorem frame80 : portion store 80 1 := (portion.one (i:=80) (n:=2) (tailChecks.join
(tailChecks.one piece80_0_0)
(tailChecks.one piece80_1_0)) (by decide +kernel))
private theorem frame81 : portion store 81 1 := (portion.one (i:=81) (n:=1) (tailChecks.one (show rest store 81 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame82 : portion store 82 1 := (portion.one (i:=82) (n:=1) (tailChecks.one (show rest store 82 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame83 : portion store 83 1 := (portion.one (i:=83) (n:=1) (tailChecks.one (show rest store 83 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame84 : portion store 84 1 := (portion.one (i:=84) (n:=1) (tailChecks.one (show rest store 84 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame85 : portion store 85 1 := (portion.one (i:=85) (n:=1) (tailChecks.one (show rest store 85 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame86 : portion store 86 1 := (portion.one (i:=86) (n:=1) (tailChecks.one (show rest store 86 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame87 : portion store 87 1 := (portion.one (i:=87) (n:=1) (tailChecks.one (show rest store 87 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame88 : portion store 88 1 := (portion.one (i:=88) (n:=1) (tailChecks.one (show rest store 88 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame89 : portion store 89 1 := (portion.one (i:=89) (n:=1) (tailChecks.one (show rest store 89 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame90 : portion store 90 1 := (portion.one (i:=90) (n:=1) (tailChecks.one (show rest store 90 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame91 : portion store 91 1 := (portion.one (i:=91) (n:=1) (tailChecks.one (show rest store 91 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame92 : portion store 92 1 := (portion.one (i:=92) (n:=1) (tailChecks.one (show rest store 92 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame93 : portion store 93 1 := (portion.one (i:=93) (n:=1) (tailChecks.one (show rest store 93 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame94 : portion store 94 1 := (portion.one (i:=94) (n:=1) (tailChecks.one (show rest store 94 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame95 : portion store 95 1 := (portion.one (i:=95) (n:=1) (tailChecks.one (show rest store 95 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame96 : portion store 96 1 := (portion.one (i:=96) (n:=1) (tailChecks.one (show rest store 96 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame97 : portion store 97 1 := (portion.one (i:=97) (n:=1) (tailChecks.one (show rest store 97 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame98 : portion store 98 1 := (portion.one (i:=98) (n:=1) (tailChecks.one (show rest store 98 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame99 : portion store 99 1 := (portion.one (i:=99) (n:=1) (tailChecks.one (show rest store 99 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame100 : portion store 100 1 := (portion.one (i:=100) (n:=1) (tailChecks.one (show rest store 100 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame101 : portion store 101 1 := (portion.one (i:=101) (n:=1) (tailChecks.one (show rest store 101 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame102 : portion store 102 1 := (portion.one (i:=102) (n:=1) (tailChecks.one (show rest store 102 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame103 : portion store 103 1 := (portion.one (i:=103) (n:=1) (tailChecks.one (show rest store 103 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame104 : portion store 104 1 := (portion.one (i:=104) (n:=1) (tailChecks.one (show rest store 104 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame105 : portion store 105 1 := (portion.one (i:=105) (n:=1) (tailChecks.one (show rest store 105 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame106 : portion store 106 1 := (portion.one (i:=106) (n:=1) (tailChecks.one (show rest store 106 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame107 : portion store 107 1 := (portion.one (i:=107) (n:=1) (tailChecks.one (show rest store 107 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame108 : portion store 108 1 := (portion.one (i:=108) (n:=1) (tailChecks.one (show rest store 108 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame109 : portion store 109 1 := (portion.one (i:=109) (n:=1) (tailChecks.one (show rest store 109 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece110_0_0 : rest store 110 0 0 = true := by decide +kernel
private theorem piece110_1_0 : rest store 110 1 0 = true := by decide +kernel
private theorem frame110 : portion store 110 1 := (portion.one (i:=110) (n:=2) (tailChecks.join
(tailChecks.one piece110_0_0)
(tailChecks.one piece110_1_0)) (by decide +kernel))
private theorem piece111_0_0 : rest store 111 0 0 = true := by decide +kernel
private theorem piece111_1_0 : rest store 111 1 0 = true := by decide +kernel
private theorem piece111_2_0 : rest store 111 2 0 = true := by decide +kernel
private theorem frame111 : portion store 111 1 := (portion.one (i:=111) (n:=3) (tailChecks.join
(tailChecks.one piece111_0_0)
(tailChecks.join
(tailChecks.one piece111_1_0)
(tailChecks.one piece111_2_0))) (by decide +kernel))
private theorem piece112_0_0 : rest store 112 0 0 = true := by decide +kernel
private theorem piece112_1_0 : rest store 112 1 0 = true := by decide +kernel
private theorem piece112_2_0 : rest store 112 2 0 = true := by decide +kernel
private theorem frame112 : portion store 112 1 := (portion.one (i:=112) (n:=3) (tailChecks.join
(tailChecks.one piece112_0_0)
(tailChecks.join
(tailChecks.one piece112_1_0)
(tailChecks.one piece112_2_0))) (by decide +kernel))
private theorem piece113_0_0 : rest store 113 0 0 = true := by decide +kernel
private theorem piece113_1_0 : rest store 113 1 0 = true := by decide +kernel
private theorem frame113 : portion store 113 1 := (portion.one (i:=113) (n:=2) (tailChecks.join
(tailChecks.one piece113_0_0)
(tailChecks.one piece113_1_0)) (by decide +kernel))
private theorem piece114_0_0 : rest store 114 0 0 = true := by decide +kernel
private theorem piece114_1_0 : rest store 114 1 0 = true := by decide +kernel
private theorem frame114 : portion store 114 1 := (portion.one (i:=114) (n:=2) (tailChecks.join
(tailChecks.one piece114_0_0)
(tailChecks.one piece114_1_0)) (by decide +kernel))
private theorem frame115 : portion store 115 1 := (portion.one (i:=115) (n:=1) (tailChecks.one (show rest store 115 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame116 : portion store 116 1 := (portion.one (i:=116) (n:=1) (tailChecks.one (show rest store 116 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame117 : portion store 117 1 := (portion.one (i:=117) (n:=1) (tailChecks.one (show rest store 117 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame118 : portion store 118 1 := (portion.one (i:=118) (n:=1) (tailChecks.one (show rest store 118 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame119 : portion store 119 1 := (portion.one (i:=119) (n:=1) (tailChecks.one (show rest store 119 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame120 : portion store 120 1 := (portion.one (i:=120) (n:=1) (tailChecks.one (show rest store 120 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame121 : portion store 121 1 := (portion.one (i:=121) (n:=1) (tailChecks.one (show rest store 121 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame122 : portion store 122 1 := (portion.one (i:=122) (n:=1) (tailChecks.one (show rest store 122 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame123 : portion store 123 1 := (portion.one (i:=123) (n:=1) (tailChecks.one (show rest store 123 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame124 : portion store 124 1 := (portion.one (i:=124) (n:=1) (tailChecks.one (show rest store 124 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame125 : portion store 125 1 := (portion.one (i:=125) (n:=1) (tailChecks.one (show rest store 125 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame126 : portion store 126 1 := (portion.one (i:=126) (n:=1) (tailChecks.one (show rest store 126 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame127 : portion store 127 1 := (portion.one (i:=127) (n:=1) (tailChecks.one (show rest store 127 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame128 : portion store 128 1 := (portion.one (i:=128) (n:=1) (tailChecks.one (show rest store 128 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame129 : portion store 129 1 := (portion.one (i:=129) (n:=1) (tailChecks.one (show rest store 129 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame130 : portion store 130 1 := (portion.one (i:=130) (n:=1) (tailChecks.one (show rest store 130 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame131 : portion store 131 1 := (portion.one (i:=131) (n:=1) (tailChecks.one (show rest store 131 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame132 : portion store 132 1 := (portion.one (i:=132) (n:=1) (tailChecks.one (show rest store 132 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame133 : portion store 133 1 := (portion.one (i:=133) (n:=1) (tailChecks.one (show rest store 133 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame134 : portion store 134 1 := (portion.one (i:=134) (n:=1) (tailChecks.one (show rest store 134 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame135 : portion store 135 1 := (portion.one (i:=135) (n:=1) (tailChecks.one (show rest store 135 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame136 : portion store 136 1 := (portion.one (i:=136) (n:=1) (tailChecks.one (show rest store 136 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame137 : portion store 137 1 := (portion.one (i:=137) (n:=1) (tailChecks.one (show rest store 137 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame138 : portion store 138 1 := (portion.one (i:=138) (n:=1) (tailChecks.one (show rest store 138 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame139 : portion store 139 1 := (portion.one (i:=139) (n:=1) (tailChecks.one (show rest store 139 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame140 : portion store 140 1 := (portion.one (i:=140) (n:=1) (tailChecks.one (show rest store 140 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame141 : portion store 141 1 := (portion.one (i:=141) (n:=1) (tailChecks.one (show rest store 141 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame142 : portion store 142 1 := (portion.one (i:=142) (n:=1) (tailChecks.one (show rest store 142 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame143 : portion store 143 1 := (portion.one (i:=143) (n:=1) (tailChecks.one (show rest store 143 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame144 : portion store 144 1 := (portion.one (i:=144) (n:=1) (tailChecks.one (show rest store 144 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame145 : portion store 145 1 := (portion.one (i:=145) (n:=1) (tailChecks.one (show rest store 145 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame146 : portion store 146 1 := (portion.one (i:=146) (n:=1) (tailChecks.one (show rest store 146 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame147 : portion store 147 1 := (portion.one (i:=147) (n:=1) (tailChecks.one (show rest store 147 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame148 : portion store 148 1 := (portion.one (i:=148) (n:=1) (tailChecks.one (show rest store 148 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame149 : portion store 149 1 := (portion.one (i:=149) (n:=1) (tailChecks.one (show rest store 149 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame150 : portion store 150 1 := (portion.one (i:=150) (n:=1) (tailChecks.one (show rest store 150 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame151 : portion store 151 1 := (portion.one (i:=151) (n:=1) (tailChecks.one (show rest store 151 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame152 : portion store 152 1 := (portion.one (i:=152) (n:=1) (tailChecks.one (show rest store 152 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame153 : portion store 153 1 := (portion.one (i:=153) (n:=1) (tailChecks.one (show rest store 153 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame154 : portion store 154 1 := (portion.one (i:=154) (n:=1) (tailChecks.one (show rest store 154 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece155_0_0 : rest store 155 0 0 = true := by decide +kernel
private theorem piece155_1_0 : rest store 155 1 0 = true := by decide +kernel
private theorem piece155_2_0 : rest store 155 2 0 = true := by decide +kernel
private theorem frame155 : portion store 155 1 := (portion.one (i:=155) (n:=3) (tailChecks.join
(tailChecks.one piece155_0_0)
(tailChecks.join
(tailChecks.one piece155_1_0)
(tailChecks.one piece155_2_0))) (by decide +kernel))
private theorem piece156_0_0 : rest store 156 0 0 = true := by decide +kernel
private theorem piece156_1_0 : rest store 156 1 0 = true := by decide +kernel
private theorem piece156_2_0 : rest store 156 2 0 = true := by decide +kernel
private theorem frame156 : portion store 156 1 := (portion.one (i:=156) (n:=3) (tailChecks.join
(tailChecks.one piece156_0_0)
(tailChecks.join
(tailChecks.one piece156_1_0)
(tailChecks.one piece156_2_0))) (by decide +kernel))
private theorem piece157_0_0 : rest store 157 0 0 = true := by decide +kernel
private theorem piece157_1_0 : rest store 157 1 0 = true := by decide +kernel
private theorem piece157_2_0 : rest store 157 2 0 = true := by decide +kernel
private theorem frame157 : portion store 157 1 := (portion.one (i:=157) (n:=3) (tailChecks.join
(tailChecks.one piece157_0_0)
(tailChecks.join
(tailChecks.one piece157_1_0)
(tailChecks.one piece157_2_0))) (by decide +kernel))
private theorem piece158_0_0 : rest store 158 0 0 = true := by decide +kernel
private theorem piece158_1_0 : rest store 158 1 0 = true := by decide +kernel
private theorem piece158_2_0 : rest store 158 2 0 = true := by decide +kernel
private theorem frame158 : portion store 158 1 := (portion.one (i:=158) (n:=3) (tailChecks.join
(tailChecks.one piece158_0_0)
(tailChecks.join
(tailChecks.one piece158_1_0)
(tailChecks.one piece158_2_0))) (by decide +kernel))
private theorem piece159_0_0 : rest store 159 0 0 = true := by decide +kernel
private theorem piece159_1_0 : rest store 159 1 0 = true := by decide +kernel
private theorem piece159_2_0 : rest store 159 2 0 = true := by decide +kernel
private theorem frame159 : portion store 159 1 := (portion.one (i:=159) (n:=3) (tailChecks.join
(tailChecks.one piece159_0_0)
(tailChecks.join
(tailChecks.one piece159_1_0)
(tailChecks.one piece159_2_0))) (by decide +kernel))
private theorem piece160_0_0 : rest store 160 0 0 = true := by decide +kernel
private theorem piece160_1_0 : rest store 160 1 0 = true := by decide +kernel
private theorem frame160 : portion store 160 1 := (portion.one (i:=160) (n:=2) (tailChecks.join
(tailChecks.one piece160_0_0)
(tailChecks.one piece160_1_0)) (by decide +kernel))
private theorem piece161_0_0 : rest store 161 0 0 = true := by decide +kernel
private theorem piece161_1_0 : rest store 161 1 0 = true := by decide +kernel
private theorem frame161 : portion store 161 1 := (portion.one (i:=161) (n:=2) (tailChecks.join
(tailChecks.one piece161_0_0)
(tailChecks.one piece161_1_0)) (by decide +kernel))
theorem part5 : portion store 58 104 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame58
(portion.join
frame59
frame60))
(portion.join
frame61
(portion.join
frame62
frame63)))
(portion.join
(portion.join
frame64
(portion.join
frame65
frame66))
(portion.join
(portion.join
frame67
frame68)
(portion.join
frame69
frame70))))
(portion.join
(portion.join
(portion.join
frame71
(portion.join
frame72
frame73))
(portion.join
frame74
(portion.join
frame75
frame76)))
(portion.join
(portion.join
frame77
(portion.join
frame78
frame79))
(portion.join
(portion.join
frame80
frame81)
(portion.join
frame82
frame83)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame84
(portion.join
frame85
frame86))
(portion.join
frame87
(portion.join
frame88
frame89)))
(portion.join
(portion.join
frame90
(portion.join
frame91
frame92))
(portion.join
(portion.join
frame93
frame94)
(portion.join
frame95
frame96))))
(portion.join
(portion.join
(portion.join
frame97
(portion.join
frame98
frame99))
(portion.join
frame100
(portion.join
frame101
frame102)))
(portion.join
(portion.join
frame103
(portion.join
frame104
frame105))
(portion.join
(portion.join
frame106
frame107)
(portion.join
frame108
frame109))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame110
(portion.join
frame111
frame112))
(portion.join
frame113
(portion.join
frame114
frame115)))
(portion.join
(portion.join
frame116
(portion.join
frame117
frame118))
(portion.join
(portion.join
frame119
frame120)
(portion.join
frame121
frame122))))
(portion.join
(portion.join
(portion.join
frame123
(portion.join
frame124
frame125))
(portion.join
frame126
(portion.join
frame127
frame128)))
(portion.join
(portion.join
frame129
(portion.join
frame130
frame131))
(portion.join
(portion.join
frame132
frame133)
(portion.join
frame134
frame135)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame136
(portion.join
frame137
frame138))
(portion.join
frame139
(portion.join
frame140
frame141)))
(portion.join
(portion.join
frame142
(portion.join
frame143
frame144))
(portion.join
(portion.join
frame145
frame146)
(portion.join
frame147
frame148))))
(portion.join
(portion.join
(portion.join
frame149
(portion.join
frame150
frame151))
(portion.join
frame152
(portion.join
frame153
frame154)))
(portion.join
(portion.join
frame155
(portion.join
frame156
frame157))
(portion.join
(portion.join
frame158
frame159)
(portion.join
frame160
frame161)))))))
end SquareFreeLists.QueryBatch
