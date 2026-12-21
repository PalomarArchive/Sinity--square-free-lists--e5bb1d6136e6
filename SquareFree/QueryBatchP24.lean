module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2079_0_0 : rest store 2079 0 0 = true := by decide +kernel
private theorem piece2079_1_0 : rest store 2079 1 0 = true := by decide +kernel
private theorem frame2079 : portion store 2079 1 := (portion.one (i:=2079) (n:=2) (tailChecks.join
(tailChecks.one piece2079_0_0)
(tailChecks.one piece2079_1_0)) (by decide +kernel))
private theorem piece2080_0_0 : rest store 2080 0 0 = true := by decide +kernel
private theorem piece2080_1_0 : rest store 2080 1 0 = true := by decide +kernel
private theorem frame2080 : portion store 2080 1 := (portion.one (i:=2080) (n:=2) (tailChecks.join
(tailChecks.one piece2080_0_0)
(tailChecks.one piece2080_1_0)) (by decide +kernel))
private theorem piece2081_0_0 : rest store 2081 0 0 = true := by decide +kernel
private theorem piece2081_1_0 : rest store 2081 1 0 = true := by decide +kernel
private theorem piece2081_2_0 : rest store 2081 2 0 = true := by decide +kernel
private theorem piece2081_3_0 : rest store 2081 3 0 = true := by decide +kernel
private theorem frame2081 : portion store 2081 1 := (portion.one (i:=2081) (n:=4) (tailChecks.join
(tailChecks.join
(tailChecks.one piece2081_0_0)
(tailChecks.one piece2081_1_0))
(tailChecks.join
(tailChecks.one piece2081_2_0)
(tailChecks.one piece2081_3_0))) (by decide +kernel))
private theorem piece2082_0_0 : rest store 2082 0 0 = true := by decide +kernel
private theorem piece2082_1_0 : rest store 2082 1 0 = true := by decide +kernel
private theorem piece2082_2_0 : rest store 2082 2 0 = true := by decide +kernel
private theorem frame2082 : portion store 2082 1 := (portion.one (i:=2082) (n:=3) (tailChecks.join
(tailChecks.one piece2082_0_0)
(tailChecks.join
(tailChecks.one piece2082_1_0)
(tailChecks.one piece2082_2_0))) (by decide +kernel))
private theorem frame2083 : portion store 2083 1 := (portion.one (i:=2083) (n:=1) (tailChecks.one (show rest store 2083 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2084 : portion store 2084 1 := (portion.one (i:=2084) (n:=1) (tailChecks.one (show rest store 2084 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2085 : portion store 2085 1 := (portion.one (i:=2085) (n:=1) (tailChecks.one (show rest store 2085 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2086 : portion store 2086 1 := (portion.one (i:=2086) (n:=1) (tailChecks.one (show rest store 2086 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2087 : portion store 2087 1 := (portion.one (i:=2087) (n:=1) (tailChecks.one (show rest store 2087 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2088 : portion store 2088 1 := (portion.one (i:=2088) (n:=1) (tailChecks.one (show rest store 2088 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2089 : portion store 2089 1 := (portion.one (i:=2089) (n:=1) (tailChecks.one (show rest store 2089 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2090_0_0 : part store 2090 0 0 150 = true := by decide +kernel
private theorem piece2090_0_150 : rest store 2090 0 150 = true := by decide +kernel
private theorem frame2090 : portion store 2090 1 := (portion.one (i:=2090) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece2090_0_0
piece2090_0_150)) (by decide +kernel))
private theorem piece2091_0_0 : part store 2091 0 0 142 = true := by decide +kernel
private theorem piece2091_0_142 : part store 2091 0 142 142 = true := by decide +kernel
private theorem piece2091_0_284 : part store 2091 0 284 142 = true := by decide +kernel
private theorem piece2091_0_426 : rest store 2091 0 426 = true := by decide +kernel
private theorem frame2091 : portion store 2091 1 := (portion.one (i:=2091) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2091_0_0
(rest.prepend (a:=142) (n:=142) piece2091_0_142
(rest.prepend (a:=284) (n:=142) piece2091_0_284
piece2091_0_426)))) (by decide +kernel))
private theorem piece2092_0_0 : part store 2092 0 0 150 = true := by decide +kernel
private theorem piece2092_0_150 : rest store 2092 0 150 = true := by decide +kernel
private theorem frame2092 : portion store 2092 1 := (portion.one (i:=2092) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece2092_0_0
piece2092_0_150)) (by decide +kernel))
private theorem piece2093_0_0 : part store 2093 0 0 142 = true := by decide +kernel
private theorem piece2093_0_142 : part store 2093 0 142 142 = true := by decide +kernel
private theorem piece2093_0_284 : part store 2093 0 284 142 = true := by decide +kernel
private theorem piece2093_0_426 : rest store 2093 0 426 = true := by decide +kernel
private theorem frame2093 : portion store 2093 1 := (portion.one (i:=2093) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2093_0_0
(rest.prepend (a:=142) (n:=142) piece2093_0_142
(rest.prepend (a:=284) (n:=142) piece2093_0_284
piece2093_0_426)))) (by decide +kernel))
private theorem piece2094_0_0 : part store 2094 0 0 152 = true := by decide +kernel
private theorem piece2094_0_152 : rest store 2094 0 152 = true := by decide +kernel
private theorem frame2094 : portion store 2094 1 := (portion.one (i:=2094) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece2094_0_0
piece2094_0_152)) (by decide +kernel))
private theorem frame2095 : portion store 2095 1 := (portion.one (i:=2095) (n:=1) (tailChecks.one (show rest store 2095 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2096 : portion store 2096 1 := (portion.one (i:=2096) (n:=1) (tailChecks.one (show rest store 2096 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2097 : portion store 2097 1 := (portion.one (i:=2097) (n:=1) (tailChecks.one (show rest store 2097 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2098 : portion store 2098 1 := (portion.one (i:=2098) (n:=1) (tailChecks.one (show rest store 2098 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2099 : portion store 2099 1 := (portion.one (i:=2099) (n:=1) (tailChecks.one (show rest store 2099 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2100 : portion store 2100 1 := (portion.one (i:=2100) (n:=1) (tailChecks.one (show rest store 2100 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2101 : portion store 2101 1 := (portion.one (i:=2101) (n:=1) (tailChecks.one (show rest store 2101 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2102 : portion store 2102 1 := (portion.one (i:=2102) (n:=1) (tailChecks.one (show rest store 2102 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2103 : portion store 2103 1 := (portion.one (i:=2103) (n:=1) (tailChecks.one (show rest store 2103 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2104 : portion store 2104 1 := (portion.one (i:=2104) (n:=1) (tailChecks.one (show rest store 2104 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2105_0_0 : rest store 2105 0 0 = true := by decide +kernel
private theorem piece2105_1_0 : rest store 2105 1 0 = true := by decide +kernel
private theorem frame2105 : portion store 2105 1 := (portion.one (i:=2105) (n:=2) (tailChecks.join
(tailChecks.one piece2105_0_0)
(tailChecks.one piece2105_1_0)) (by decide +kernel))
private theorem piece2106_0_0 : rest store 2106 0 0 = true := by decide +kernel
private theorem piece2106_1_0 : rest store 2106 1 0 = true := by decide +kernel
private theorem frame2106 : portion store 2106 1 := (portion.one (i:=2106) (n:=2) (tailChecks.join
(tailChecks.one piece2106_0_0)
(tailChecks.one piece2106_1_0)) (by decide +kernel))
private theorem frame2107 : portion store 2107 1 := (portion.one (i:=2107) (n:=1) (tailChecks.one (show rest store 2107 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2108 : portion store 2108 1 := (portion.one (i:=2108) (n:=1) (tailChecks.one (show rest store 2108 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2109 : portion store 2109 1 := (portion.one (i:=2109) (n:=1) (tailChecks.one (show rest store 2109 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2110_0_0 : part store 2110 0 0 145 = true := by decide +kernel
private theorem piece2110_0_145 : part store 2110 0 145 145 = true := by decide +kernel
private theorem piece2110_0_290 : rest store 2110 0 290 = true := by decide +kernel
private theorem frame2110 : portion store 2110 1 := (portion.one (i:=2110) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece2110_0_0
(rest.prepend (a:=145) (n:=145) piece2110_0_145
piece2110_0_290))) (by decide +kernel))
private theorem frame2111 : portion store 2111 1 := (portion.one (i:=2111) (n:=1) (tailChecks.one (show rest store 2111 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2112 : portion store 2112 1 := (portion.one (i:=2112) (n:=1) (tailChecks.one (show rest store 2112 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2113 : portion store 2113 1 := (portion.one (i:=2113) (n:=1) (tailChecks.one (show rest store 2113 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2114 : portion store 2114 1 := (portion.one (i:=2114) (n:=1) (tailChecks.one (show rest store 2114 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2115 : portion store 2115 1 := (portion.one (i:=2115) (n:=1) (tailChecks.one (show rest store 2115 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2116 : portion store 2116 1 := (portion.one (i:=2116) (n:=1) (tailChecks.one (show rest store 2116 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2117 : portion store 2117 1 := (portion.one (i:=2117) (n:=1) (tailChecks.one (show rest store 2117 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2118 : portion store 2118 1 := (portion.one (i:=2118) (n:=1) (tailChecks.one (show rest store 2118 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2119 : portion store 2119 1 := (portion.one (i:=2119) (n:=1) (tailChecks.one (show rest store 2119 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2120 : portion store 2120 1 := (portion.one (i:=2120) (n:=1) (tailChecks.one (show rest store 2120 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2121_0_0 : part store 2121 0 0 145 = true := by decide +kernel
private theorem piece2121_0_145 : part store 2121 0 145 145 = true := by decide +kernel
private theorem piece2121_0_290 : rest store 2121 0 290 = true := by decide +kernel
private theorem frame2121 : portion store 2121 1 := (portion.one (i:=2121) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece2121_0_0
(rest.prepend (a:=145) (n:=145) piece2121_0_145
piece2121_0_290))) (by decide +kernel))
private theorem frame2122 : portion store 2122 1 := (portion.one (i:=2122) (n:=1) (tailChecks.one (show rest store 2122 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2123 : portion store 2123 1 := (portion.one (i:=2123) (n:=1) (tailChecks.one (show rest store 2123 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2124 : portion store 2124 1 := (portion.one (i:=2124) (n:=1) (tailChecks.one (show rest store 2124 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2125 : portion store 2125 1 := (portion.one (i:=2125) (n:=1) (tailChecks.one (show rest store 2125 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2126_0_0 : part store 2126 0 0 145 = true := by decide +kernel
private theorem piece2126_0_145 : part store 2126 0 145 145 = true := by decide +kernel
private theorem piece2126_0_290 : rest store 2126 0 290 = true := by decide +kernel
private theorem frame2126 : portion store 2126 1 := (portion.one (i:=2126) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece2126_0_0
(rest.prepend (a:=145) (n:=145) piece2126_0_145
piece2126_0_290))) (by decide +kernel))
private theorem frame2127 : portion store 2127 1 := (portion.one (i:=2127) (n:=1) (tailChecks.one (show rest store 2127 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2128 : portion store 2128 1 := (portion.one (i:=2128) (n:=1) (tailChecks.one (show rest store 2128 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2129 : portion store 2129 1 := (portion.one (i:=2129) (n:=1) (tailChecks.one (show rest store 2129 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2130 : portion store 2130 1 := (portion.one (i:=2130) (n:=1) (tailChecks.one (show rest store 2130 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2131_0_0 : part store 2131 0 0 132 = true := by decide +kernel
private theorem piece2131_0_132 : part store 2131 0 132 133 = true := by decide +kernel
private theorem piece2131_0_265 : rest store 2131 0 265 = true := by decide +kernel
private theorem frame2131 : portion store 2131 1 := (portion.one (i:=2131) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece2131_0_0
(rest.prepend (a:=132) (n:=133) piece2131_0_132
piece2131_0_265))) (by decide +kernel))
private theorem frame2132 : portion store 2132 1 := (portion.one (i:=2132) (n:=1) (tailChecks.one (show rest store 2132 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2133 : portion store 2133 1 := (portion.one (i:=2133) (n:=1) (tailChecks.one (show rest store 2133 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2134 : portion store 2134 1 := (portion.one (i:=2134) (n:=1) (tailChecks.one (show rest store 2134 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2135 : portion store 2135 1 := (portion.one (i:=2135) (n:=1) (tailChecks.one (show rest store 2135 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2136 : portion store 2136 1 := (portion.one (i:=2136) (n:=1) (tailChecks.one (show rest store 2136 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2137 : portion store 2137 1 := (portion.one (i:=2137) (n:=1) (tailChecks.one (show rest store 2137 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2138 : portion store 2138 1 := (portion.one (i:=2138) (n:=1) (tailChecks.one (show rest store 2138 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2139 : portion store 2139 1 := (portion.one (i:=2139) (n:=1) (tailChecks.one (show rest store 2139 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2140 : portion store 2140 1 := (portion.one (i:=2140) (n:=1) (tailChecks.one (show rest store 2140 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2141 : portion store 2141 1 := (portion.one (i:=2141) (n:=1) (tailChecks.one (show rest store 2141 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2142_0_0 : part store 2142 0 0 145 = true := by decide +kernel
private theorem piece2142_0_145 : part store 2142 0 145 145 = true := by decide +kernel
private theorem piece2142_0_290 : rest store 2142 0 290 = true := by decide +kernel
private theorem frame2142 : portion store 2142 1 := (portion.one (i:=2142) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece2142_0_0
(rest.prepend (a:=145) (n:=145) piece2142_0_145
piece2142_0_290))) (by decide +kernel))
private theorem frame2143 : portion store 2143 1 := (portion.one (i:=2143) (n:=1) (tailChecks.one (show rest store 2143 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2144 : portion store 2144 1 := (portion.one (i:=2144) (n:=1) (tailChecks.one (show rest store 2144 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2145 : portion store 2145 1 := (portion.one (i:=2145) (n:=1) (tailChecks.one (show rest store 2145 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2146 : portion store 2146 1 := (portion.one (i:=2146) (n:=1) (tailChecks.one (show rest store 2146 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2147 : portion store 2147 1 := (portion.one (i:=2147) (n:=1) (tailChecks.one (show rest store 2147 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2148 : portion store 2148 1 := (portion.one (i:=2148) (n:=1) (tailChecks.one (show rest store 2148 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2149_0_0 : part store 2149 0 0 145 = true := by decide +kernel
private theorem piece2149_0_145 : part store 2149 0 145 145 = true := by decide +kernel
private theorem piece2149_0_290 : rest store 2149 0 290 = true := by decide +kernel
private theorem frame2149 : portion store 2149 1 := (portion.one (i:=2149) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece2149_0_0
(rest.prepend (a:=145) (n:=145) piece2149_0_145
piece2149_0_290))) (by decide +kernel))
private theorem frame2150 : portion store 2150 1 := (portion.one (i:=2150) (n:=1) (tailChecks.one (show rest store 2150 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2151_0_0 : part store 2151 0 0 145 = true := by decide +kernel
private theorem piece2151_0_145 : part store 2151 0 145 145 = true := by decide +kernel
private theorem piece2151_0_290 : rest store 2151 0 290 = true := by decide +kernel
private theorem frame2151 : portion store 2151 1 := (portion.one (i:=2151) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece2151_0_0
(rest.prepend (a:=145) (n:=145) piece2151_0_145
piece2151_0_290))) (by decide +kernel))
private theorem piece2152_0_0 : part store 2152 0 0 142 = true := by decide +kernel
private theorem piece2152_0_142 : part store 2152 0 142 142 = true := by decide +kernel
private theorem piece2152_0_284 : part store 2152 0 284 142 = true := by decide +kernel
private theorem piece2152_0_426 : rest store 2152 0 426 = true := by decide +kernel
private theorem frame2152 : portion store 2152 1 := (portion.one (i:=2152) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2152_0_0
(rest.prepend (a:=142) (n:=142) piece2152_0_142
(rest.prepend (a:=284) (n:=142) piece2152_0_284
piece2152_0_426)))) (by decide +kernel))
private theorem piece2153_0_0 : part store 2153 0 0 152 = true := by decide +kernel
private theorem piece2153_0_152 : rest store 2153 0 152 = true := by decide +kernel
private theorem frame2153 : portion store 2153 1 := (portion.one (i:=2153) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece2153_0_0
piece2153_0_152)) (by decide +kernel))
private theorem frame2154 : portion store 2154 1 := (portion.one (i:=2154) (n:=1) (tailChecks.one (show rest store 2154 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2155 : portion store 2155 1 := (portion.one (i:=2155) (n:=1) (tailChecks.one (show rest store 2155 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2156 : portion store 2156 1 := (portion.one (i:=2156) (n:=1) (tailChecks.one (show rest store 2156 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2157 : portion store 2157 1 := (portion.one (i:=2157) (n:=1) (tailChecks.one (show rest store 2157 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2158_0_0 : part store 2158 0 0 85 = true := by decide +kernel
private theorem piece2158_0_85 : rest store 2158 0 85 = true := by decide +kernel
private theorem frame2158 : portion store 2158 1 := (portion.one (i:=2158) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece2158_0_0
piece2158_0_85)) (by decide +kernel))
private theorem frame2159 : portion store 2159 1 := (portion.one (i:=2159) (n:=1) (tailChecks.one (show rest store 2159 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2160 : portion store 2160 1 := (portion.one (i:=2160) (n:=1) (tailChecks.one (show rest store 2160 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2161 : portion store 2161 1 := (portion.one (i:=2161) (n:=1) (tailChecks.one (show rest store 2161 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2162 : portion store 2162 1 := (portion.one (i:=2162) (n:=1) (tailChecks.one (show rest store 2162 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2163 : portion store 2163 1 := (portion.one (i:=2163) (n:=1) (tailChecks.one (show rest store 2163 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2164_0_0 : part store 2164 0 0 85 = true := by decide +kernel
private theorem piece2164_0_85 : rest store 2164 0 85 = true := by decide +kernel
private theorem frame2164 : portion store 2164 1 := (portion.one (i:=2164) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece2164_0_0
piece2164_0_85)) (by decide +kernel))
private theorem frame2165 : portion store 2165 1 := (portion.one (i:=2165) (n:=1) (tailChecks.one (show rest store 2165 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2166 : portion store 2166 1 := (portion.one (i:=2166) (n:=1) (tailChecks.one (show rest store 2166 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2167_0_0 : part store 2167 0 0 150 = true := by decide +kernel
private theorem piece2167_0_150 : rest store 2167 0 150 = true := by decide +kernel
private theorem frame2167 : portion store 2167 1 := (portion.one (i:=2167) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece2167_0_0
piece2167_0_150)) (by decide +kernel))
private theorem frame2168 : portion store 2168 1 := (portion.one (i:=2168) (n:=1) (tailChecks.one (show rest store 2168 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2169 : portion store 2169 1 := (portion.one (i:=2169) (n:=1) (tailChecks.one (show rest store 2169 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2170 : portion store 2170 1 := (portion.one (i:=2170) (n:=1) (tailChecks.one (show rest store 2170 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2171 : portion store 2171 1 := (portion.one (i:=2171) (n:=1) (tailChecks.one (show rest store 2171 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2172 : portion store 2172 1 := (portion.one (i:=2172) (n:=1) (tailChecks.one (show rest store 2172 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2173 : portion store 2173 1 := (portion.one (i:=2173) (n:=1) (tailChecks.one (show rest store 2173 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2174 : portion store 2174 1 := (portion.one (i:=2174) (n:=1) (tailChecks.one (show rest store 2174 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2175 : portion store 2175 1 := (portion.one (i:=2175) (n:=1) (tailChecks.one (show rest store 2175 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2176_0_0 : part store 2176 0 0 113 = true := by decide +kernel
private theorem piece2176_0_113 : rest store 2176 0 113 = true := by decide +kernel
private theorem frame2176 : portion store 2176 1 := (portion.one (i:=2176) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=113) piece2176_0_0
piece2176_0_113)) (by decide +kernel))
private theorem piece2177_0_0 : part store 2177 0 0 132 = true := by decide +kernel
private theorem piece2177_0_132 : part store 2177 0 132 132 = true := by decide +kernel
private theorem piece2177_0_264 : rest store 2177 0 264 = true := by decide +kernel
private theorem frame2177 : portion store 2177 1 := (portion.one (i:=2177) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece2177_0_0
(rest.prepend (a:=132) (n:=132) piece2177_0_132
piece2177_0_264))) (by decide +kernel))
private theorem piece2178_0_0 : part store 2178 0 0 142 = true := by decide +kernel
private theorem piece2178_0_142 : part store 2178 0 142 142 = true := by decide +kernel
private theorem piece2178_0_284 : part store 2178 0 284 142 = true := by decide +kernel
private theorem piece2178_0_426 : rest store 2178 0 426 = true := by decide +kernel
private theorem frame2178 : portion store 2178 1 := (portion.one (i:=2178) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2178_0_0
(rest.prepend (a:=142) (n:=142) piece2178_0_142
(rest.prepend (a:=284) (n:=142) piece2178_0_284
piece2178_0_426)))) (by decide +kernel))
private theorem piece2179_0_0 : part store 2179 0 0 152 = true := by decide +kernel
private theorem piece2179_0_152 : rest store 2179 0 152 = true := by decide +kernel
private theorem frame2179 : portion store 2179 1 := (portion.one (i:=2179) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece2179_0_0
piece2179_0_152)) (by decide +kernel))
private theorem frame2180 : portion store 2180 1 := (portion.one (i:=2180) (n:=1) (tailChecks.one (show rest store 2180 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2181 : portion store 2181 1 := (portion.one (i:=2181) (n:=1) (tailChecks.one (show rest store 2181 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2182 : portion store 2182 1 := (portion.one (i:=2182) (n:=1) (tailChecks.one (show rest store 2182 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2183 : portion store 2183 1 := (portion.one (i:=2183) (n:=1) (tailChecks.one (show rest store 2183 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2184_0_0 : part store 2184 0 0 132 = true := by decide +kernel
private theorem piece2184_0_132 : part store 2184 0 132 132 = true := by decide +kernel
private theorem piece2184_0_264 : rest store 2184 0 264 = true := by decide +kernel
private theorem frame2184 : portion store 2184 1 := (portion.one (i:=2184) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece2184_0_0
(rest.prepend (a:=132) (n:=132) piece2184_0_132
piece2184_0_264))) (by decide +kernel))
private theorem piece2185_0_0 : part store 2185 0 0 142 = true := by decide +kernel
private theorem piece2185_0_142 : part store 2185 0 142 142 = true := by decide +kernel
private theorem piece2185_0_284 : part store 2185 0 284 142 = true := by decide +kernel
private theorem piece2185_0_426 : rest store 2185 0 426 = true := by decide +kernel
private theorem frame2185 : portion store 2185 1 := (portion.one (i:=2185) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2185_0_0
(rest.prepend (a:=142) (n:=142) piece2185_0_142
(rest.prepend (a:=284) (n:=142) piece2185_0_284
piece2185_0_426)))) (by decide +kernel))
private theorem frame2186 : portion store 2186 1 := (portion.one (i:=2186) (n:=1) (tailChecks.one (show rest store 2186 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2187 : portion store 2187 1 := (portion.one (i:=2187) (n:=1) (tailChecks.one (show rest store 2187 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2188_0_0 : rest store 2188 0 0 = true := by decide +kernel
private theorem piece2188_1_0 : rest store 2188 1 0 = true := by decide +kernel
private theorem frame2188 : portion store 2188 1 := (portion.one (i:=2188) (n:=2) (tailChecks.join
(tailChecks.one piece2188_0_0)
(tailChecks.one piece2188_1_0)) (by decide +kernel))
private theorem frame2189 : portion store 2189 1 := (portion.one (i:=2189) (n:=1) (tailChecks.one (show rest store 2189 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2190_0_0 : part store 2190 0 0 144 = true := by decide +kernel
private theorem piece2190_0_144 : part store 2190 0 144 145 = true := by decide +kernel
private theorem piece2190_0_289 : rest store 2190 0 289 = true := by decide +kernel
private theorem frame2190 : portion store 2190 1 := (portion.one (i:=2190) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2190_0_0
(rest.prepend (a:=144) (n:=145) piece2190_0_144
piece2190_0_289))) (by decide +kernel))
private theorem piece2191_0_0 : part store 2191 0 0 144 = true := by decide +kernel
private theorem piece2191_0_144 : part store 2191 0 144 145 = true := by decide +kernel
private theorem piece2191_0_289 : rest store 2191 0 289 = true := by decide +kernel
private theorem frame2191 : portion store 2191 1 := (portion.one (i:=2191) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2191_0_0
(rest.prepend (a:=144) (n:=145) piece2191_0_144
piece2191_0_289))) (by decide +kernel))
private theorem piece2192_0_0 : part store 2192 0 0 142 = true := by decide +kernel
private theorem piece2192_0_142 : part store 2192 0 142 142 = true := by decide +kernel
private theorem piece2192_0_284 : part store 2192 0 284 142 = true := by decide +kernel
private theorem piece2192_0_426 : rest store 2192 0 426 = true := by decide +kernel
private theorem frame2192 : portion store 2192 1 := (portion.one (i:=2192) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2192_0_0
(rest.prepend (a:=142) (n:=142) piece2192_0_142
(rest.prepend (a:=284) (n:=142) piece2192_0_284
piece2192_0_426)))) (by decide +kernel))
private theorem piece2193_0_0 : part store 2193 0 0 152 = true := by decide +kernel
private theorem piece2193_0_152 : rest store 2193 0 152 = true := by decide +kernel
private theorem frame2193 : portion store 2193 1 := (portion.one (i:=2193) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece2193_0_0
piece2193_0_152)) (by decide +kernel))
private theorem frame2194 : portion store 2194 1 := (portion.one (i:=2194) (n:=1) (tailChecks.one (show rest store 2194 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2195 : portion store 2195 1 := (portion.one (i:=2195) (n:=1) (tailChecks.one (show rest store 2195 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2196 : portion store 2196 1 := (portion.one (i:=2196) (n:=1) (tailChecks.one (show rest store 2196 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2197_0_0 : rest store 2197 0 0 = true := by decide +kernel
private theorem piece2197_1_0 : rest store 2197 1 0 = true := by decide +kernel
private theorem frame2197 : portion store 2197 1 := (portion.one (i:=2197) (n:=2) (tailChecks.join
(tailChecks.one piece2197_0_0)
(tailChecks.one piece2197_1_0)) (by decide +kernel))
private theorem piece2198_0_0 : part store 2198 0 0 144 = true := by decide +kernel
private theorem piece2198_0_144 : part store 2198 0 144 145 = true := by decide +kernel
private theorem piece2198_0_289 : rest store 2198 0 289 = true := by decide +kernel
private theorem frame2198 : portion store 2198 1 := (portion.one (i:=2198) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2198_0_0
(rest.prepend (a:=144) (n:=145) piece2198_0_144
piece2198_0_289))) (by decide +kernel))
private theorem piece2199_0_0 : part store 2199 0 0 142 = true := by decide +kernel
private theorem piece2199_0_142 : part store 2199 0 142 142 = true := by decide +kernel
private theorem piece2199_0_284 : part store 2199 0 284 142 = true := by decide +kernel
private theorem piece2199_0_426 : rest store 2199 0 426 = true := by decide +kernel
private theorem frame2199 : portion store 2199 1 := (portion.one (i:=2199) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2199_0_0
(rest.prepend (a:=142) (n:=142) piece2199_0_142
(rest.prepend (a:=284) (n:=142) piece2199_0_284
piece2199_0_426)))) (by decide +kernel))
private theorem piece2200_0_0 : part store 2200 0 0 150 = true := by decide +kernel
private theorem piece2200_0_150 : rest store 2200 0 150 = true := by decide +kernel
private theorem frame2200 : portion store 2200 1 := (portion.one (i:=2200) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece2200_0_0
piece2200_0_150)) (by decide +kernel))
private theorem frame2201 : portion store 2201 1 := (portion.one (i:=2201) (n:=1) (tailChecks.one (show rest store 2201 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2202 : portion store 2202 1 := (portion.one (i:=2202) (n:=1) (tailChecks.one (show rest store 2202 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2203 : portion store 2203 1 := (portion.one (i:=2203) (n:=1) (tailChecks.one (show rest store 2203 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2204 : portion store 2204 1 := (portion.one (i:=2204) (n:=1) (tailChecks.one (show rest store 2204 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2205_0_0 : part store 2205 0 0 144 = true := by decide +kernel
private theorem piece2205_0_144 : part store 2205 0 144 145 = true := by decide +kernel
private theorem piece2205_0_289 : rest store 2205 0 289 = true := by decide +kernel
private theorem frame2205 : portion store 2205 1 := (portion.one (i:=2205) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2205_0_0
(rest.prepend (a:=144) (n:=145) piece2205_0_144
piece2205_0_289))) (by decide +kernel))
private theorem piece2206_0_0 : part store 2206 0 0 141 = true := by decide +kernel
private theorem piece2206_0_141 : part store 2206 0 141 141 = true := by decide +kernel
private theorem piece2206_0_282 : rest store 2206 0 282 = true := by decide +kernel
private theorem frame2206 : portion store 2206 1 := (portion.one (i:=2206) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2206_0_0
(rest.prepend (a:=141) (n:=141) piece2206_0_141
piece2206_0_282))) (by decide +kernel))
theorem part24 : portion store 2079 128 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2079
frame2080)
(portion.join
frame2081
frame2082))
(portion.join
(portion.join
frame2083
frame2084)
(portion.join
frame2085
frame2086)))
(portion.join
(portion.join
(portion.join
frame2087
frame2088)
(portion.join
frame2089
frame2090))
(portion.join
(portion.join
frame2091
frame2092)
(portion.join
frame2093
frame2094))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2095
frame2096)
(portion.join
frame2097
frame2098))
(portion.join
(portion.join
frame2099
frame2100)
(portion.join
frame2101
frame2102)))
(portion.join
(portion.join
(portion.join
frame2103
frame2104)
(portion.join
frame2105
frame2106))
(portion.join
(portion.join
frame2107
frame2108)
(portion.join
frame2109
frame2110)))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2111
frame2112)
(portion.join
frame2113
frame2114))
(portion.join
(portion.join
frame2115
frame2116)
(portion.join
frame2117
frame2118)))
(portion.join
(portion.join
(portion.join
frame2119
frame2120)
(portion.join
frame2121
frame2122))
(portion.join
(portion.join
frame2123
frame2124)
(portion.join
frame2125
frame2126))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2127
frame2128)
(portion.join
frame2129
frame2130))
(portion.join
(portion.join
frame2131
frame2132)
(portion.join
frame2133
frame2134)))
(portion.join
(portion.join
(portion.join
frame2135
frame2136)
(portion.join
frame2137
frame2138))
(portion.join
(portion.join
frame2139
frame2140)
(portion.join
frame2141
frame2142))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2143
frame2144)
(portion.join
frame2145
frame2146))
(portion.join
(portion.join
frame2147
frame2148)
(portion.join
frame2149
frame2150)))
(portion.join
(portion.join
(portion.join
frame2151
frame2152)
(portion.join
frame2153
frame2154))
(portion.join
(portion.join
frame2155
frame2156)
(portion.join
frame2157
frame2158))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2159
frame2160)
(portion.join
frame2161
frame2162))
(portion.join
(portion.join
frame2163
frame2164)
(portion.join
frame2165
frame2166)))
(portion.join
(portion.join
(portion.join
frame2167
frame2168)
(portion.join
frame2169
frame2170))
(portion.join
(portion.join
frame2171
frame2172)
(portion.join
frame2173
frame2174)))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2175
frame2176)
(portion.join
frame2177
frame2178))
(portion.join
(portion.join
frame2179
frame2180)
(portion.join
frame2181
frame2182)))
(portion.join
(portion.join
(portion.join
frame2183
frame2184)
(portion.join
frame2185
frame2186))
(portion.join
(portion.join
frame2187
frame2188)
(portion.join
frame2189
frame2190))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2191
frame2192)
(portion.join
frame2193
frame2194))
(portion.join
(portion.join
frame2195
frame2196)
(portion.join
frame2197
frame2198)))
(portion.join
(portion.join
(portion.join
frame2199
frame2200)
(portion.join
frame2201
frame2202))
(portion.join
(portion.join
frame2203
frame2204)
(portion.join
frame2205
frame2206)))))))
end SquareFreeLists.QueryBatch
