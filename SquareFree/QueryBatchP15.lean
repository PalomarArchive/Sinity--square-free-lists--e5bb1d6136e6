module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece1018_0_0 : rest store 1018 0 0 = true := by decide +kernel
private theorem piece1018_1_0 : rest store 1018 1 0 = true := by decide +kernel
private theorem piece1018_2_0 : rest store 1018 2 0 = true := by decide +kernel
private theorem frame1018 : portion store 1018 1 := (portion.one (i:=1018) (n:=3) (tailChecks.join
(tailChecks.one piece1018_0_0)
(tailChecks.join
(tailChecks.one piece1018_1_0)
(tailChecks.one piece1018_2_0))) (by decide +kernel))
private theorem piece1019_0_0 : rest store 1019 0 0 = true := by decide +kernel
private theorem piece1019_1_0 : rest store 1019 1 0 = true := by decide +kernel
private theorem piece1019_2_0 : rest store 1019 2 0 = true := by decide +kernel
private theorem frame1019 : portion store 1019 1 := (portion.one (i:=1019) (n:=3) (tailChecks.join
(tailChecks.one piece1019_0_0)
(tailChecks.join
(tailChecks.one piece1019_1_0)
(tailChecks.one piece1019_2_0))) (by decide +kernel))
private theorem piece1020_0_0 : rest store 1020 0 0 = true := by decide +kernel
private theorem piece1020_1_0 : rest store 1020 1 0 = true := by decide +kernel
private theorem piece1020_2_0 : rest store 1020 2 0 = true := by decide +kernel
private theorem frame1020 : portion store 1020 1 := (portion.one (i:=1020) (n:=3) (tailChecks.join
(tailChecks.one piece1020_0_0)
(tailChecks.join
(tailChecks.one piece1020_1_0)
(tailChecks.one piece1020_2_0))) (by decide +kernel))
private theorem piece1021_0_0 : rest store 1021 0 0 = true := by decide +kernel
private theorem piece1021_1_0 : rest store 1021 1 0 = true := by decide +kernel
private theorem frame1021 : portion store 1021 1 := (portion.one (i:=1021) (n:=2) (tailChecks.join
(tailChecks.one piece1021_0_0)
(tailChecks.one piece1021_1_0)) (by decide +kernel))
private theorem frame1022 : portion store 1022 1 := (portion.one (i:=1022) (n:=1) (tailChecks.one (show rest store 1022 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1023 : portion store 1023 1 := (portion.one (i:=1023) (n:=1) (tailChecks.one (show rest store 1023 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1024 : portion store 1024 1 := (portion.one (i:=1024) (n:=1) (tailChecks.one (show rest store 1024 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1025 : portion store 1025 1 := (portion.one (i:=1025) (n:=1) (tailChecks.one (show rest store 1025 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1026 : portion store 1026 1 := (portion.one (i:=1026) (n:=1) (tailChecks.one (show rest store 1026 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1027_0_0 : rest store 1027 0 0 = true := by decide +kernel
private theorem piece1027_1_0 : rest store 1027 1 0 = true := by decide +kernel
private theorem piece1027_2_0 : rest store 1027 2 0 = true := by decide +kernel
private theorem piece1027_3_0 : rest store 1027 3 0 = true := by decide +kernel
private theorem piece1027_4_0 : rest store 1027 4 0 = true := by decide +kernel
private theorem piece1027_5_0 : rest store 1027 5 0 = true := by decide +kernel
private theorem piece1027_6_0 : rest store 1027 6 0 = true := by decide +kernel
private theorem piece1027_7_0 : rest store 1027 7 0 = true := by decide +kernel
private theorem frame1027 : portion store 1027 1 := (portion.one (i:=1027) (n:=8) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1027_0_0)
(tailChecks.one piece1027_1_0))
(tailChecks.join
(tailChecks.one piece1027_2_0)
(tailChecks.one piece1027_3_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece1027_4_0)
(tailChecks.one piece1027_5_0))
(tailChecks.join
(tailChecks.one piece1027_6_0)
(tailChecks.one piece1027_7_0)))) (by decide +kernel))
private theorem frame1028 : portion store 1028 1 := (portion.one (i:=1028) (n:=1) (tailChecks.one (show rest store 1028 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1029 : portion store 1029 1 := (portion.one (i:=1029) (n:=1) (tailChecks.one (show rest store 1029 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1030 : portion store 1030 1 := (portion.one (i:=1030) (n:=1) (tailChecks.one (show rest store 1030 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1031 : portion store 1031 1 := (portion.one (i:=1031) (n:=1) (tailChecks.one (show rest store 1031 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1032 : portion store 1032 1 := (portion.one (i:=1032) (n:=1) (tailChecks.one (show rest store 1032 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1033 : portion store 1033 1 := (portion.one (i:=1033) (n:=1) (tailChecks.one (show rest store 1033 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1034 : portion store 1034 1 := (portion.one (i:=1034) (n:=1) (tailChecks.one (show rest store 1034 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1035 : portion store 1035 1 := (portion.one (i:=1035) (n:=1) (tailChecks.one (show rest store 1035 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1036 : portion store 1036 1 := (portion.one (i:=1036) (n:=1) (tailChecks.one (show rest store 1036 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1037 : portion store 1037 1 := (portion.one (i:=1037) (n:=1) (tailChecks.one (show rest store 1037 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1038 : portion store 1038 1 := (portion.one (i:=1038) (n:=1) (tailChecks.one (show rest store 1038 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1039 : portion store 1039 1 := (portion.one (i:=1039) (n:=1) (tailChecks.one (show rest store 1039 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1040 : portion store 1040 1 := (portion.one (i:=1040) (n:=1) (tailChecks.one (show rest store 1040 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1041_0_0 : rest store 1041 0 0 = true := by decide +kernel
private theorem piece1041_1_0 : rest store 1041 1 0 = true := by decide +kernel
private theorem frame1041 : portion store 1041 1 := (portion.one (i:=1041) (n:=2) (tailChecks.join
(tailChecks.one piece1041_0_0)
(tailChecks.one piece1041_1_0)) (by decide +kernel))
private theorem frame1042 : portion store 1042 1 := (portion.one (i:=1042) (n:=1) (tailChecks.one (show rest store 1042 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1043 : portion store 1043 1 := (portion.one (i:=1043) (n:=1) (tailChecks.one (show rest store 1043 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1044_0_0 : rest store 1044 0 0 = true := by decide +kernel
private theorem piece1044_1_0 : rest store 1044 1 0 = true := by decide +kernel
private theorem piece1044_2_0 : rest store 1044 2 0 = true := by decide +kernel
private theorem piece1044_3_0 : rest store 1044 3 0 = true := by decide +kernel
private theorem frame1044 : portion store 1044 1 := (portion.one (i:=1044) (n:=4) (tailChecks.join
(tailChecks.join
(tailChecks.one piece1044_0_0)
(tailChecks.one piece1044_1_0))
(tailChecks.join
(tailChecks.one piece1044_2_0)
(tailChecks.one piece1044_3_0))) (by decide +kernel))
private theorem frame1045 : portion store 1045 1 := (portion.one (i:=1045) (n:=1) (tailChecks.one (show rest store 1045 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1046 : portion store 1046 1 := (portion.one (i:=1046) (n:=1) (tailChecks.one (show rest store 1046 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1047 : portion store 1047 1 := (portion.one (i:=1047) (n:=1) (tailChecks.one (show rest store 1047 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1048 : portion store 1048 1 := (portion.one (i:=1048) (n:=1) (tailChecks.one (show rest store 1048 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1049 : portion store 1049 1 := (portion.one (i:=1049) (n:=1) (tailChecks.one (show rest store 1049 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1050 : portion store 1050 1 := (portion.one (i:=1050) (n:=1) (tailChecks.one (show rest store 1050 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1051 : portion store 1051 1 := (portion.one (i:=1051) (n:=1) (tailChecks.one (show rest store 1051 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1052 : portion store 1052 1 := (portion.one (i:=1052) (n:=1) (tailChecks.one (show rest store 1052 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1053 : portion store 1053 1 := (portion.one (i:=1053) (n:=1) (tailChecks.one (show rest store 1053 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1054 : portion store 1054 1 := (portion.one (i:=1054) (n:=1) (tailChecks.one (show rest store 1054 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1055 : portion store 1055 1 := (portion.one (i:=1055) (n:=1) (tailChecks.one (show rest store 1055 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1056 : portion store 1056 1 := (portion.one (i:=1056) (n:=1) (tailChecks.one (show rest store 1056 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1057 : portion store 1057 1 := (portion.one (i:=1057) (n:=1) (tailChecks.one (show rest store 1057 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1058 : portion store 1058 1 := (portion.one (i:=1058) (n:=1) (tailChecks.one (show rest store 1058 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1059 : portion store 1059 1 := (portion.one (i:=1059) (n:=1) (tailChecks.one (show rest store 1059 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1060 : portion store 1060 1 := (portion.one (i:=1060) (n:=1) (tailChecks.one (show rest store 1060 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1061 : portion store 1061 1 := (portion.one (i:=1061) (n:=1) (tailChecks.one (show rest store 1061 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1062 : portion store 1062 1 := (portion.one (i:=1062) (n:=1) (tailChecks.one (show rest store 1062 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1063 : portion store 1063 1 := (portion.one (i:=1063) (n:=1) (tailChecks.one (show rest store 1063 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1064 : portion store 1064 1 := (portion.one (i:=1064) (n:=1) (tailChecks.one (show rest store 1064 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1065 : portion store 1065 1 := (portion.one (i:=1065) (n:=1) (tailChecks.one (show rest store 1065 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1066 : portion store 1066 1 := (portion.one (i:=1066) (n:=1) (tailChecks.one (show rest store 1066 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1067 : portion store 1067 1 := (portion.one (i:=1067) (n:=1) (tailChecks.one (show rest store 1067 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1068 : portion store 1068 1 := (portion.one (i:=1068) (n:=1) (tailChecks.one (show rest store 1068 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1069 : portion store 1069 1 := (portion.one (i:=1069) (n:=1) (tailChecks.one (show rest store 1069 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1070 : portion store 1070 1 := (portion.one (i:=1070) (n:=1) (tailChecks.one (show rest store 1070 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1071 : portion store 1071 1 := (portion.one (i:=1071) (n:=1) (tailChecks.one (show rest store 1071 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1072 : portion store 1072 1 := (portion.one (i:=1072) (n:=1) (tailChecks.one (show rest store 1072 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1073 : portion store 1073 1 := (portion.one (i:=1073) (n:=1) (tailChecks.one (show rest store 1073 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1074 : portion store 1074 1 := (portion.one (i:=1074) (n:=1) (tailChecks.one (show rest store 1074 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1075 : portion store 1075 1 := (portion.one (i:=1075) (n:=1) (tailChecks.one (show rest store 1075 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1076 : portion store 1076 1 := (portion.one (i:=1076) (n:=1) (tailChecks.one (show rest store 1076 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1077 : portion store 1077 1 := (portion.one (i:=1077) (n:=1) (tailChecks.one (show rest store 1077 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1078_0_0 : rest store 1078 0 0 = true := by decide +kernel
private theorem piece1078_1_0 : rest store 1078 1 0 = true := by decide +kernel
private theorem piece1078_2_0 : rest store 1078 2 0 = true := by decide +kernel
private theorem piece1078_3_0 : rest store 1078 3 0 = true := by decide +kernel
private theorem frame1078 : portion store 1078 1 := (portion.one (i:=1078) (n:=4) (tailChecks.join
(tailChecks.join
(tailChecks.one piece1078_0_0)
(tailChecks.one piece1078_1_0))
(tailChecks.join
(tailChecks.one piece1078_2_0)
(tailChecks.one piece1078_3_0))) (by decide +kernel))
private theorem piece1079_0_0 : rest store 1079 0 0 = true := by decide +kernel
private theorem piece1079_1_0 : rest store 1079 1 0 = true := by decide +kernel
private theorem frame1079 : portion store 1079 1 := (portion.one (i:=1079) (n:=2) (tailChecks.join
(tailChecks.one piece1079_0_0)
(tailChecks.one piece1079_1_0)) (by decide +kernel))
private theorem piece1080_0_0 : rest store 1080 0 0 = true := by decide +kernel
private theorem piece1080_1_0 : rest store 1080 1 0 = true := by decide +kernel
private theorem frame1080 : portion store 1080 1 := (portion.one (i:=1080) (n:=2) (tailChecks.join
(tailChecks.one piece1080_0_0)
(tailChecks.one piece1080_1_0)) (by decide +kernel))
private theorem frame1081 : portion store 1081 1 := (portion.one (i:=1081) (n:=1) (tailChecks.one (show rest store 1081 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1082 : portion store 1082 1 := (portion.one (i:=1082) (n:=1) (tailChecks.one (show rest store 1082 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1083 : portion store 1083 1 := (portion.one (i:=1083) (n:=1) (tailChecks.one (show rest store 1083 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1084 : portion store 1084 1 := (portion.one (i:=1084) (n:=1) (tailChecks.one (show rest store 1084 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1085 : portion store 1085 1 := (portion.one (i:=1085) (n:=1) (tailChecks.one (show rest store 1085 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1086 : portion store 1086 1 := (portion.one (i:=1086) (n:=1) (tailChecks.one (show rest store 1086 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1087 : portion store 1087 1 := (portion.one (i:=1087) (n:=1) (tailChecks.one (show rest store 1087 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1088 : portion store 1088 1 := (portion.one (i:=1088) (n:=1) (tailChecks.one (show rest store 1088 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1089 : portion store 1089 1 := (portion.one (i:=1089) (n:=1) (tailChecks.one (show rest store 1089 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1090 : portion store 1090 1 := (portion.one (i:=1090) (n:=1) (tailChecks.one (show rest store 1090 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1091 : portion store 1091 1 := (portion.one (i:=1091) (n:=1) (tailChecks.one (show rest store 1091 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1092 : portion store 1092 1 := (portion.one (i:=1092) (n:=1) (tailChecks.one (show rest store 1092 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1093 : portion store 1093 1 := (portion.one (i:=1093) (n:=1) (tailChecks.one (show rest store 1093 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1094 : portion store 1094 1 := (portion.one (i:=1094) (n:=1) (tailChecks.one (show rest store 1094 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1095 : portion store 1095 1 := (portion.one (i:=1095) (n:=1) (tailChecks.one (show rest store 1095 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1096 : portion store 1096 1 := (portion.one (i:=1096) (n:=1) (tailChecks.one (show rest store 1096 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1097 : portion store 1097 1 := (portion.one (i:=1097) (n:=1) (tailChecks.one (show rest store 1097 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1098 : portion store 1098 1 := (portion.one (i:=1098) (n:=1) (tailChecks.one (show rest store 1098 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1099 : portion store 1099 1 := (portion.one (i:=1099) (n:=1) (tailChecks.one (show rest store 1099 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1100 : portion store 1100 1 := (portion.one (i:=1100) (n:=1) (tailChecks.one (show rest store 1100 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1101 : portion store 1101 1 := (portion.one (i:=1101) (n:=1) (tailChecks.one (show rest store 1101 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1102 : portion store 1102 1 := (portion.one (i:=1102) (n:=1) (tailChecks.one (show rest store 1102 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1103 : portion store 1103 1 := (portion.one (i:=1103) (n:=1) (tailChecks.one (show rest store 1103 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1104 : portion store 1104 1 := (portion.one (i:=1104) (n:=1) (tailChecks.one (show rest store 1104 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1105 : portion store 1105 1 := (portion.one (i:=1105) (n:=1) (tailChecks.one (show rest store 1105 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1106 : portion store 1106 1 := (portion.one (i:=1106) (n:=1) (tailChecks.one (show rest store 1106 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1107 : portion store 1107 1 := (portion.one (i:=1107) (n:=1) (tailChecks.one (show rest store 1107 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1108 : portion store 1108 1 := (portion.one (i:=1108) (n:=1) (tailChecks.one (show rest store 1108 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1109 : portion store 1109 1 := (portion.one (i:=1109) (n:=1) (tailChecks.one (show rest store 1109 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1110 : portion store 1110 1 := (portion.one (i:=1110) (n:=1) (tailChecks.one (show rest store 1110 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1111 : portion store 1111 1 := (portion.one (i:=1111) (n:=1) (tailChecks.one (show rest store 1111 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1112 : portion store 1112 1 := (portion.one (i:=1112) (n:=1) (tailChecks.one (show rest store 1112 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1113 : portion store 1113 1 := (portion.one (i:=1113) (n:=1) (tailChecks.one (show rest store 1113 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1114 : portion store 1114 1 := (portion.one (i:=1114) (n:=1) (tailChecks.one (show rest store 1114 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1115 : portion store 1115 1 := (portion.one (i:=1115) (n:=1) (tailChecks.one (show rest store 1115 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1116 : portion store 1116 1 := (portion.one (i:=1116) (n:=1) (tailChecks.one (show rest store 1116 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1117 : portion store 1117 1 := (portion.one (i:=1117) (n:=1) (tailChecks.one (show rest store 1117 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1118_0_0 : rest store 1118 0 0 = true := by decide +kernel
private theorem piece1118_1_0 : rest store 1118 1 0 = true := by decide +kernel
private theorem frame1118 : portion store 1118 1 := (portion.one (i:=1118) (n:=2) (tailChecks.join
(tailChecks.one piece1118_0_0)
(tailChecks.one piece1118_1_0)) (by decide +kernel))
private theorem piece1119_0_0 : rest store 1119 0 0 = true := by decide +kernel
private theorem piece1119_1_0 : rest store 1119 1 0 = true := by decide +kernel
private theorem frame1119 : portion store 1119 1 := (portion.one (i:=1119) (n:=2) (tailChecks.join
(tailChecks.one piece1119_0_0)
(tailChecks.one piece1119_1_0)) (by decide +kernel))
private theorem frame1120 : portion store 1120 1 := (portion.one (i:=1120) (n:=1) (tailChecks.one (show rest store 1120 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1121 : portion store 1121 1 := (portion.one (i:=1121) (n:=1) (tailChecks.one (show rest store 1121 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1122 : portion store 1122 1 := (portion.one (i:=1122) (n:=1) (tailChecks.one (show rest store 1122 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1123 : portion store 1123 1 := (portion.one (i:=1123) (n:=1) (tailChecks.one (show rest store 1123 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1124 : portion store 1124 1 := (portion.one (i:=1124) (n:=1) (tailChecks.one (show rest store 1124 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1125 : portion store 1125 1 := (portion.one (i:=1125) (n:=1) (tailChecks.one (show rest store 1125 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1126 : portion store 1126 1 := (portion.one (i:=1126) (n:=1) (tailChecks.one (show rest store 1126 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1127 : portion store 1127 1 := (portion.one (i:=1127) (n:=1) (tailChecks.one (show rest store 1127 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1128 : portion store 1128 1 := (portion.one (i:=1128) (n:=1) (tailChecks.one (show rest store 1128 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1129 : portion store 1129 1 := (portion.one (i:=1129) (n:=1) (tailChecks.one (show rest store 1129 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1130 : portion store 1130 1 := (portion.one (i:=1130) (n:=1) (tailChecks.one (show rest store 1130 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1131 : portion store 1131 1 := (portion.one (i:=1131) (n:=1) (tailChecks.one (show rest store 1131 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1132 : portion store 1132 1 := (portion.one (i:=1132) (n:=1) (tailChecks.one (show rest store 1132 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1133 : portion store 1133 1 := (portion.one (i:=1133) (n:=1) (tailChecks.one (show rest store 1133 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1134 : portion store 1134 1 := (portion.one (i:=1134) (n:=1) (tailChecks.one (show rest store 1134 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1135 : portion store 1135 1 := (portion.one (i:=1135) (n:=1) (tailChecks.one (show rest store 1135 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1136 : portion store 1136 1 := (portion.one (i:=1136) (n:=1) (tailChecks.one (show rest store 1136 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1137 : portion store 1137 1 := (portion.one (i:=1137) (n:=1) (tailChecks.one (show rest store 1137 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1138 : portion store 1138 1 := (portion.one (i:=1138) (n:=1) (tailChecks.one (show rest store 1138 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1139 : portion store 1139 1 := (portion.one (i:=1139) (n:=1) (tailChecks.one (show rest store 1139 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1140 : portion store 1140 1 := (portion.one (i:=1140) (n:=1) (tailChecks.one (show rest store 1140 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1141 : portion store 1141 1 := (portion.one (i:=1141) (n:=1) (tailChecks.one (show rest store 1141 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1142 : portion store 1142 1 := (portion.one (i:=1142) (n:=1) (tailChecks.one (show rest store 1142 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1143 : portion store 1143 1 := (portion.one (i:=1143) (n:=1) (tailChecks.one (show rest store 1143 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1144 : portion store 1144 1 := (portion.one (i:=1144) (n:=1) (tailChecks.one (show rest store 1144 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1145 : portion store 1145 1 := (portion.one (i:=1145) (n:=1) (tailChecks.one (show rest store 1145 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1146 : portion store 1146 1 := (portion.one (i:=1146) (n:=1) (tailChecks.one (show rest store 1146 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1147 : portion store 1147 1 := (portion.one (i:=1147) (n:=1) (tailChecks.one (show rest store 1147 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1148 : portion store 1148 1 := (portion.one (i:=1148) (n:=1) (tailChecks.one (show rest store 1148 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1149 : portion store 1149 1 := (portion.one (i:=1149) (n:=1) (tailChecks.one (show rest store 1149 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1150 : portion store 1150 1 := (portion.one (i:=1150) (n:=1) (tailChecks.one (show rest store 1150 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1151 : portion store 1151 1 := (portion.one (i:=1151) (n:=1) (tailChecks.one (show rest store 1151 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1152 : portion store 1152 1 := (portion.one (i:=1152) (n:=1) (tailChecks.one (show rest store 1152 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1153 : portion store 1153 1 := (portion.one (i:=1153) (n:=1) (tailChecks.one (show rest store 1153 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1154 : portion store 1154 1 := (portion.one (i:=1154) (n:=1) (tailChecks.one (show rest store 1154 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1155 : portion store 1155 1 := (portion.one (i:=1155) (n:=1) (tailChecks.one (show rest store 1155 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1156 : portion store 1156 1 := (portion.one (i:=1156) (n:=1) (tailChecks.one (show rest store 1156 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1157 : portion store 1157 1 := (portion.one (i:=1157) (n:=1) (tailChecks.one (show rest store 1157 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1158 : portion store 1158 1 := (portion.one (i:=1158) (n:=1) (tailChecks.one (show rest store 1158 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1159 : portion store 1159 1 := (portion.one (i:=1159) (n:=1) (tailChecks.one (show rest store 1159 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1160 : portion store 1160 1 := (portion.one (i:=1160) (n:=1) (tailChecks.one (show rest store 1160 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1161 : portion store 1161 1 := (portion.one (i:=1161) (n:=1) (tailChecks.one (show rest store 1161 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1162 : portion store 1162 1 := (portion.one (i:=1162) (n:=1) (tailChecks.one (show rest store 1162 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1163 : portion store 1163 1 := (portion.one (i:=1163) (n:=1) (tailChecks.one (show rest store 1163 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1164 : portion store 1164 1 := (portion.one (i:=1164) (n:=1) (tailChecks.one (show rest store 1164 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1165_0_0 : rest store 1165 0 0 = true := by decide +kernel
private theorem piece1165_1_0 : rest store 1165 1 0 = true := by decide +kernel
private theorem piece1165_2_0 : rest store 1165 2 0 = true := by decide +kernel
private theorem piece1165_3_0 : rest store 1165 3 0 = true := by decide +kernel
private theorem frame1165 : portion store 1165 1 := (portion.one (i:=1165) (n:=4) (tailChecks.join
(tailChecks.join
(tailChecks.one piece1165_0_0)
(tailChecks.one piece1165_1_0))
(tailChecks.join
(tailChecks.one piece1165_2_0)
(tailChecks.one piece1165_3_0))) (by decide +kernel))
private theorem piece1166_0_0 : rest store 1166 0 0 = true := by decide +kernel
private theorem piece1166_1_0 : rest store 1166 1 0 = true := by decide +kernel
private theorem piece1166_2_0 : rest store 1166 2 0 = true := by decide +kernel
private theorem piece1166_3_0 : rest store 1166 3 0 = true := by decide +kernel
private theorem frame1166 : portion store 1166 1 := (portion.one (i:=1166) (n:=4) (tailChecks.join
(tailChecks.join
(tailChecks.one piece1166_0_0)
(tailChecks.one piece1166_1_0))
(tailChecks.join
(tailChecks.one piece1166_2_0)
(tailChecks.one piece1166_3_0))) (by decide +kernel))
private theorem piece1167_0_0 : rest store 1167 0 0 = true := by decide +kernel
private theorem piece1167_1_0 : rest store 1167 1 0 = true := by decide +kernel
private theorem frame1167 : portion store 1167 1 := (portion.one (i:=1167) (n:=2) (tailChecks.join
(tailChecks.one piece1167_0_0)
(tailChecks.one piece1167_1_0)) (by decide +kernel))
private theorem piece1168_0_0 : rest store 1168 0 0 = true := by decide +kernel
private theorem piece1168_1_0 : rest store 1168 1 0 = true := by decide +kernel
private theorem frame1168 : portion store 1168 1 := (portion.one (i:=1168) (n:=2) (tailChecks.join
(tailChecks.one piece1168_0_0)
(tailChecks.one piece1168_1_0)) (by decide +kernel))
private theorem piece1169_0_0 : rest store 1169 0 0 = true := by decide +kernel
private theorem piece1169_1_0 : rest store 1169 1 0 = true := by decide +kernel
private theorem frame1169 : portion store 1169 1 := (portion.one (i:=1169) (n:=2) (tailChecks.join
(tailChecks.one piece1169_0_0)
(tailChecks.one piece1169_1_0)) (by decide +kernel))
private theorem piece1170_0_0 : rest store 1170 0 0 = true := by decide +kernel
private theorem piece1170_1_0 : rest store 1170 1 0 = true := by decide +kernel
private theorem frame1170 : portion store 1170 1 := (portion.one (i:=1170) (n:=2) (tailChecks.join
(tailChecks.one piece1170_0_0)
(tailChecks.one piece1170_1_0)) (by decide +kernel))
private theorem piece1171_0_0 : rest store 1171 0 0 = true := by decide +kernel
private theorem piece1171_1_0 : rest store 1171 1 0 = true := by decide +kernel
private theorem frame1171 : portion store 1171 1 := (portion.one (i:=1171) (n:=2) (tailChecks.join
(tailChecks.one piece1171_0_0)
(tailChecks.one piece1171_1_0)) (by decide +kernel))
private theorem piece1172_0_0 : rest store 1172 0 0 = true := by decide +kernel
private theorem piece1172_1_0 : rest store 1172 1 0 = true := by decide +kernel
private theorem frame1172 : portion store 1172 1 := (portion.one (i:=1172) (n:=2) (tailChecks.join
(tailChecks.one piece1172_0_0)
(tailChecks.one piece1172_1_0)) (by decide +kernel))
private theorem piece1173_0_0 : rest store 1173 0 0 = true := by decide +kernel
private theorem piece1173_1_0 : rest store 1173 1 0 = true := by decide +kernel
private theorem frame1173 : portion store 1173 1 := (portion.one (i:=1173) (n:=2) (tailChecks.join
(tailChecks.one piece1173_0_0)
(tailChecks.one piece1173_1_0)) (by decide +kernel))
private theorem frame1174 : portion store 1174 1 := (portion.one (i:=1174) (n:=1) (tailChecks.one (show rest store 1174 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1175 : portion store 1175 1 := (portion.one (i:=1175) (n:=1) (tailChecks.one (show rest store 1175 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1176 : portion store 1176 1 := (portion.one (i:=1176) (n:=1) (tailChecks.one (show rest store 1176 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1177 : portion store 1177 1 := (portion.one (i:=1177) (n:=1) (tailChecks.one (show rest store 1177 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1178 : portion store 1178 1 := (portion.one (i:=1178) (n:=1) (tailChecks.one (show rest store 1178 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1179 : portion store 1179 1 := (portion.one (i:=1179) (n:=1) (tailChecks.one (show rest store 1179 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1180 : portion store 1180 1 := (portion.one (i:=1180) (n:=1) (tailChecks.one (show rest store 1180 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1181 : portion store 1181 1 := (portion.one (i:=1181) (n:=1) (tailChecks.one (show rest store 1181 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1182 : portion store 1182 1 := (portion.one (i:=1182) (n:=1) (tailChecks.one (show rest store 1182 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1183 : portion store 1183 1 := (portion.one (i:=1183) (n:=1) (tailChecks.one (show rest store 1183 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1184 : portion store 1184 1 := (portion.one (i:=1184) (n:=1) (tailChecks.one (show rest store 1184 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1185 : portion store 1185 1 := (portion.one (i:=1185) (n:=1) (tailChecks.one (show rest store 1185 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1186 : portion store 1186 1 := (portion.one (i:=1186) (n:=1) (tailChecks.one (show rest store 1186 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1187 : portion store 1187 1 := (portion.one (i:=1187) (n:=1) (tailChecks.one (show rest store 1187 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1188 : portion store 1188 1 := (portion.one (i:=1188) (n:=1) (tailChecks.one (show rest store 1188 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1189 : portion store 1189 1 := (portion.one (i:=1189) (n:=1) (tailChecks.one (show rest store 1189 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1190 : portion store 1190 1 := (portion.one (i:=1190) (n:=1) (tailChecks.one (show rest store 1190 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1191 : portion store 1191 1 := (portion.one (i:=1191) (n:=1) (tailChecks.one (show rest store 1191 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1192 : portion store 1192 1 := (portion.one (i:=1192) (n:=1) (tailChecks.one (show rest store 1192 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1193 : portion store 1193 1 := (portion.one (i:=1193) (n:=1) (tailChecks.one (show rest store 1193 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1194 : portion store 1194 1 := (portion.one (i:=1194) (n:=1) (tailChecks.one (show rest store 1194 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1195 : portion store 1195 1 := (portion.one (i:=1195) (n:=1) (tailChecks.one (show rest store 1195 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1196 : portion store 1196 1 := (portion.one (i:=1196) (n:=1) (tailChecks.one (show rest store 1196 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1197 : portion store 1197 1 := (portion.one (i:=1197) (n:=1) (tailChecks.one (show rest store 1197 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1198 : portion store 1198 1 := (portion.one (i:=1198) (n:=1) (tailChecks.one (show rest store 1198 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1199 : portion store 1199 1 := (portion.one (i:=1199) (n:=1) (tailChecks.one (show rest store 1199 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1200 : portion store 1200 1 := (portion.one (i:=1200) (n:=1) (tailChecks.one (show rest store 1200 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1201 : portion store 1201 1 := (portion.one (i:=1201) (n:=1) (tailChecks.one (show rest store 1201 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1202 : portion store 1202 1 := (portion.one (i:=1202) (n:=1) (tailChecks.one (show rest store 1202 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1203 : portion store 1203 1 := (portion.one (i:=1203) (n:=1) (tailChecks.one (show rest store 1203 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1204 : portion store 1204 1 := (portion.one (i:=1204) (n:=1) (tailChecks.one (show rest store 1204 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1205 : portion store 1205 1 := (portion.one (i:=1205) (n:=1) (tailChecks.one (show rest store 1205 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1206 : portion store 1206 1 := (portion.one (i:=1206) (n:=1) (tailChecks.one (show rest store 1206 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1207 : portion store 1207 1 := (portion.one (i:=1207) (n:=1) (tailChecks.one (show rest store 1207 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1208 : portion store 1208 1 := (portion.one (i:=1208) (n:=1) (tailChecks.one (show rest store 1208 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1209 : portion store 1209 1 := (portion.one (i:=1209) (n:=1) (tailChecks.one (show rest store 1209 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1210 : portion store 1210 1 := (portion.one (i:=1210) (n:=1) (tailChecks.one (show rest store 1210 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1211 : portion store 1211 1 := (portion.one (i:=1211) (n:=1) (tailChecks.one (show rest store 1211 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1212 : portion store 1212 1 := (portion.one (i:=1212) (n:=1) (tailChecks.one (show rest store 1212 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1213 : portion store 1213 1 := (portion.one (i:=1213) (n:=1) (tailChecks.one (show rest store 1213 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1214 : portion store 1214 1 := (portion.one (i:=1214) (n:=1) (tailChecks.one (show rest store 1214 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1215 : portion store 1215 1 := (portion.one (i:=1215) (n:=1) (tailChecks.one (show rest store 1215 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1216 : portion store 1216 1 := (portion.one (i:=1216) (n:=1) (tailChecks.one (show rest store 1216 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1217 : portion store 1217 1 := (portion.one (i:=1217) (n:=1) (tailChecks.one (show rest store 1217 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1218 : portion store 1218 1 := (portion.one (i:=1218) (n:=1) (tailChecks.one (show rest store 1218 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1219 : portion store 1219 1 := (portion.one (i:=1219) (n:=1) (tailChecks.one (show rest store 1219 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1220 : portion store 1220 1 := (portion.one (i:=1220) (n:=1) (tailChecks.one (show rest store 1220 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1221 : portion store 1221 1 := (portion.one (i:=1221) (n:=1) (tailChecks.one (show rest store 1221 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1222 : portion store 1222 1 := (portion.one (i:=1222) (n:=1) (tailChecks.one (show rest store 1222 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1223 : portion store 1223 1 := (portion.one (i:=1223) (n:=1) (tailChecks.one (show rest store 1223 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1224 : portion store 1224 1 := (portion.one (i:=1224) (n:=1) (tailChecks.one (show rest store 1224 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1225 : portion store 1225 1 := (portion.one (i:=1225) (n:=1) (tailChecks.one (show rest store 1225 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1226_0_0 : part store 1226 0 0 140 = true := by decide +kernel
private theorem piece1226_0_140 : part store 1226 0 140 141 = true := by decide +kernel
private theorem piece1226_0_281 : rest store 1226 0 281 = true := by decide +kernel
private theorem frame1226 : portion store 1226 1 := (portion.one (i:=1226) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece1226_0_0
(rest.prepend (a:=140) (n:=141) piece1226_0_140
piece1226_0_281))) (by decide +kernel))
private theorem piece1227_0_0 : part store 1227 0 0 140 = true := by decide +kernel
private theorem piece1227_0_140 : part store 1227 0 140 141 = true := by decide +kernel
private theorem piece1227_0_281 : rest store 1227 0 281 = true := by decide +kernel
private theorem frame1227 : portion store 1227 1 := (portion.one (i:=1227) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece1227_0_0
(rest.prepend (a:=140) (n:=141) piece1227_0_140
piece1227_0_281))) (by decide +kernel))
private theorem piece1228_0_0 : part store 1228 0 0 142 = true := by decide +kernel
private theorem piece1228_0_142 : part store 1228 0 142 142 = true := by decide +kernel
private theorem piece1228_0_284 : part store 1228 0 284 142 = true := by decide +kernel
private theorem piece1228_0_426 : rest store 1228 0 426 = true := by decide +kernel
private theorem frame1228 : portion store 1228 1 := (portion.one (i:=1228) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1228_0_0
(rest.prepend (a:=142) (n:=142) piece1228_0_142
(rest.prepend (a:=284) (n:=142) piece1228_0_284
piece1228_0_426)))) (by decide +kernel))
private theorem piece1229_0_0 : part store 1229 0 0 152 = true := by decide +kernel
private theorem piece1229_0_152 : rest store 1229 0 152 = true := by decide +kernel
private theorem frame1229 : portion store 1229 1 := (portion.one (i:=1229) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece1229_0_0
piece1229_0_152)) (by decide +kernel))
private theorem frame1230 : portion store 1230 1 := (portion.one (i:=1230) (n:=1) (tailChecks.one (show rest store 1230 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1231 : portion store 1231 1 := (portion.one (i:=1231) (n:=1) (tailChecks.one (show rest store 1231 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1232 : portion store 1232 1 := (portion.one (i:=1232) (n:=1) (tailChecks.one (show rest store 1232 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1233 : portion store 1233 1 := (portion.one (i:=1233) (n:=1) (tailChecks.one (show rest store 1233 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1234_0_0 : part store 1234 0 0 140 = true := by decide +kernel
private theorem piece1234_0_140 : part store 1234 0 140 141 = true := by decide +kernel
private theorem piece1234_0_281 : rest store 1234 0 281 = true := by decide +kernel
private theorem frame1234 : portion store 1234 1 := (portion.one (i:=1234) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece1234_0_0
(rest.prepend (a:=140) (n:=141) piece1234_0_140
piece1234_0_281))) (by decide +kernel))
theorem part15 : portion store 1018 217 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1018
(portion.join
frame1019
frame1020))
(portion.join
frame1021
(portion.join
frame1022
frame1023)))
(portion.join
(portion.join
frame1024
(portion.join
frame1025
frame1026))
(portion.join
(portion.join
frame1027
frame1028)
(portion.join
frame1029
frame1030))))
(portion.join
(portion.join
(portion.join
frame1031
(portion.join
frame1032
frame1033))
(portion.join
(portion.join
frame1034
frame1035)
(portion.join
frame1036
frame1037)))
(portion.join
(portion.join
frame1038
(portion.join
frame1039
frame1040))
(portion.join
(portion.join
frame1041
frame1042)
(portion.join
frame1043
frame1044)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1045
(portion.join
frame1046
frame1047))
(portion.join
frame1048
(portion.join
frame1049
frame1050)))
(portion.join
(portion.join
frame1051
(portion.join
frame1052
frame1053))
(portion.join
(portion.join
frame1054
frame1055)
(portion.join
frame1056
frame1057))))
(portion.join
(portion.join
(portion.join
frame1058
(portion.join
frame1059
frame1060))
(portion.join
(portion.join
frame1061
frame1062)
(portion.join
frame1063
frame1064)))
(portion.join
(portion.join
frame1065
(portion.join
frame1066
frame1067))
(portion.join
(portion.join
frame1068
frame1069)
(portion.join
frame1070
frame1071))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1072
(portion.join
frame1073
frame1074))
(portion.join
frame1075
(portion.join
frame1076
frame1077)))
(portion.join
(portion.join
frame1078
(portion.join
frame1079
frame1080))
(portion.join
(portion.join
frame1081
frame1082)
(portion.join
frame1083
frame1084))))
(portion.join
(portion.join
(portion.join
frame1085
(portion.join
frame1086
frame1087))
(portion.join
(portion.join
frame1088
frame1089)
(portion.join
frame1090
frame1091)))
(portion.join
(portion.join
frame1092
(portion.join
frame1093
frame1094))
(portion.join
(portion.join
frame1095
frame1096)
(portion.join
frame1097
frame1098)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1099
(portion.join
frame1100
frame1101))
(portion.join
frame1102
(portion.join
frame1103
frame1104)))
(portion.join
(portion.join
frame1105
(portion.join
frame1106
frame1107))
(portion.join
(portion.join
frame1108
frame1109)
(portion.join
frame1110
frame1111))))
(portion.join
(portion.join
(portion.join
frame1112
(portion.join
frame1113
frame1114))
(portion.join
(portion.join
frame1115
frame1116)
(portion.join
frame1117
frame1118)))
(portion.join
(portion.join
frame1119
(portion.join
frame1120
frame1121))
(portion.join
(portion.join
frame1122
frame1123)
(portion.join
frame1124
frame1125)))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1126
(portion.join
frame1127
frame1128))
(portion.join
frame1129
(portion.join
frame1130
frame1131)))
(portion.join
(portion.join
frame1132
(portion.join
frame1133
frame1134))
(portion.join
(portion.join
frame1135
frame1136)
(portion.join
frame1137
frame1138))))
(portion.join
(portion.join
(portion.join
frame1139
(portion.join
frame1140
frame1141))
(portion.join
(portion.join
frame1142
frame1143)
(portion.join
frame1144
frame1145)))
(portion.join
(portion.join
frame1146
(portion.join
frame1147
frame1148))
(portion.join
(portion.join
frame1149
frame1150)
(portion.join
frame1151
frame1152)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1153
(portion.join
frame1154
frame1155))
(portion.join
frame1156
(portion.join
frame1157
frame1158)))
(portion.join
(portion.join
frame1159
(portion.join
frame1160
frame1161))
(portion.join
(portion.join
frame1162
frame1163)
(portion.join
frame1164
frame1165))))
(portion.join
(portion.join
(portion.join
frame1166
(portion.join
frame1167
frame1168))
(portion.join
(portion.join
frame1169
frame1170)
(portion.join
frame1171
frame1172)))
(portion.join
(portion.join
frame1173
(portion.join
frame1174
frame1175))
(portion.join
(portion.join
frame1176
frame1177)
(portion.join
frame1178
frame1179))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1180
(portion.join
frame1181
frame1182))
(portion.join
frame1183
(portion.join
frame1184
frame1185)))
(portion.join
(portion.join
frame1186
(portion.join
frame1187
frame1188))
(portion.join
(portion.join
frame1189
frame1190)
(portion.join
frame1191
frame1192))))
(portion.join
(portion.join
(portion.join
frame1193
(portion.join
frame1194
frame1195))
(portion.join
(portion.join
frame1196
frame1197)
(portion.join
frame1198
frame1199)))
(portion.join
(portion.join
frame1200
(portion.join
frame1201
frame1202))
(portion.join
(portion.join
frame1203
frame1204)
(portion.join
frame1205
frame1206)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1207
(portion.join
frame1208
frame1209))
(portion.join
(portion.join
frame1210
frame1211)
(portion.join
frame1212
frame1213)))
(portion.join
(portion.join
frame1214
(portion.join
frame1215
frame1216))
(portion.join
(portion.join
frame1217
frame1218)
(portion.join
frame1219
frame1220))))
(portion.join
(portion.join
(portion.join
frame1221
(portion.join
frame1222
frame1223))
(portion.join
(portion.join
frame1224
frame1225)
(portion.join
frame1226
frame1227)))
(portion.join
(portion.join
frame1228
(portion.join
frame1229
frame1230))
(portion.join
(portion.join
frame1231
frame1232)
(portion.join
frame1233
frame1234))))))))
end SquareFreeLists.QueryBatch
