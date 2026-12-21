module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2207_0_0 : part store 2207 0 0 142 = true := by decide +kernel
private theorem piece2207_0_142 : part store 2207 0 142 142 = true := by decide +kernel
private theorem piece2207_0_284 : part store 2207 0 284 142 = true := by decide +kernel
private theorem piece2207_0_426 : rest store 2207 0 426 = true := by decide +kernel
private theorem frame2207 : portion store 2207 1 := (portion.one (i:=2207) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2207_0_0
(rest.prepend (a:=142) (n:=142) piece2207_0_142
(rest.prepend (a:=284) (n:=142) piece2207_0_284
piece2207_0_426)))) (by decide +kernel))
private theorem piece2208_0_0 : part store 2208 0 0 146 = true := by decide +kernel
private theorem piece2208_0_146 : rest store 2208 0 146 = true := by decide +kernel
private theorem frame2208 : portion store 2208 1 := (portion.one (i:=2208) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=146) piece2208_0_0
piece2208_0_146)) (by decide +kernel))
private theorem frame2209 : portion store 2209 1 := (portion.one (i:=2209) (n:=1) (tailChecks.one (show rest store 2209 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2210 : portion store 2210 1 := (portion.one (i:=2210) (n:=1) (tailChecks.one (show rest store 2210 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2211 : portion store 2211 1 := (portion.one (i:=2211) (n:=1) (tailChecks.one (show rest store 2211 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2212 : portion store 2212 1 := (portion.one (i:=2212) (n:=1) (tailChecks.one (show rest store 2212 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2213_0_0 : part store 2213 0 0 136 = true := by decide +kernel
private theorem piece2213_0_136 : part store 2213 0 136 137 = true := by decide +kernel
private theorem piece2213_0_273 : part store 2213 0 273 136 = true := by decide +kernel
private theorem piece2213_0_409 : rest store 2213 0 409 = true := by decide +kernel
private theorem frame2213 : portion store 2213 1 := (portion.one (i:=2213) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=136) piece2213_0_0
(rest.prepend (a:=136) (n:=137) piece2213_0_136
(rest.prepend (a:=273) (n:=136) piece2213_0_273
piece2213_0_409)))) (by decide +kernel))
private theorem piece2214_0_0 : part store 2214 0 0 117 = true := by decide +kernel
private theorem piece2214_0_117 : rest store 2214 0 117 = true := by decide +kernel
private theorem frame2214 : portion store 2214 1 := (portion.one (i:=2214) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=117) piece2214_0_0
piece2214_0_117)) (by decide +kernel))
private theorem piece2215_0_0 : part store 2215 0 0 150 = true := by decide +kernel
private theorem piece2215_0_150 : rest store 2215 0 150 = true := by decide +kernel
private theorem frame2215 : portion store 2215 1 := (portion.one (i:=2215) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece2215_0_0
piece2215_0_150)) (by decide +kernel))
private theorem piece2216_0_0 : part store 2216 0 0 142 = true := by decide +kernel
private theorem piece2216_0_142 : part store 2216 0 142 142 = true := by decide +kernel
private theorem piece2216_0_284 : part store 2216 0 284 142 = true := by decide +kernel
private theorem piece2216_0_426 : rest store 2216 0 426 = true := by decide +kernel
private theorem frame2216 : portion store 2216 1 := (portion.one (i:=2216) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2216_0_0
(rest.prepend (a:=142) (n:=142) piece2216_0_142
(rest.prepend (a:=284) (n:=142) piece2216_0_284
piece2216_0_426)))) (by decide +kernel))
private theorem piece2217_0_0 : part store 2217 0 0 150 = true := by decide +kernel
private theorem piece2217_0_150 : rest store 2217 0 150 = true := by decide +kernel
private theorem frame2217 : portion store 2217 1 := (portion.one (i:=2217) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece2217_0_0
piece2217_0_150)) (by decide +kernel))
private theorem piece2218_0_0 : part store 2218 0 0 142 = true := by decide +kernel
private theorem piece2218_0_142 : part store 2218 0 142 142 = true := by decide +kernel
private theorem piece2218_0_284 : part store 2218 0 284 142 = true := by decide +kernel
private theorem piece2218_0_426 : rest store 2218 0 426 = true := by decide +kernel
private theorem frame2218 : portion store 2218 1 := (portion.one (i:=2218) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2218_0_0
(rest.prepend (a:=142) (n:=142) piece2218_0_142
(rest.prepend (a:=284) (n:=142) piece2218_0_284
piece2218_0_426)))) (by decide +kernel))
private theorem piece2219_0_0 : part store 2219 0 0 152 = true := by decide +kernel
private theorem piece2219_0_152 : rest store 2219 0 152 = true := by decide +kernel
private theorem frame2219 : portion store 2219 1 := (portion.one (i:=2219) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece2219_0_0
piece2219_0_152)) (by decide +kernel))
private theorem frame2220 : portion store 2220 1 := (portion.one (i:=2220) (n:=1) (tailChecks.one (show rest store 2220 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2221 : portion store 2221 1 := (portion.one (i:=2221) (n:=1) (tailChecks.one (show rest store 2221 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2222 : portion store 2222 1 := (portion.one (i:=2222) (n:=1) (tailChecks.one (show rest store 2222 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2223 : portion store 2223 1 := (portion.one (i:=2223) (n:=1) (tailChecks.one (show rest store 2223 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2224_0_0 : part store 2224 0 0 144 = true := by decide +kernel
private theorem piece2224_0_144 : part store 2224 0 144 145 = true := by decide +kernel
private theorem piece2224_0_289 : rest store 2224 0 289 = true := by decide +kernel
private theorem frame2224 : portion store 2224 1 := (portion.one (i:=2224) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2224_0_0
(rest.prepend (a:=144) (n:=145) piece2224_0_144
piece2224_0_289))) (by decide +kernel))
private theorem piece2225_0_0 : part store 2225 0 0 142 = true := by decide +kernel
private theorem piece2225_0_142 : part store 2225 0 142 142 = true := by decide +kernel
private theorem piece2225_0_284 : part store 2225 0 284 142 = true := by decide +kernel
private theorem piece2225_0_426 : rest store 2225 0 426 = true := by decide +kernel
private theorem frame2225 : portion store 2225 1 := (portion.one (i:=2225) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2225_0_0
(rest.prepend (a:=142) (n:=142) piece2225_0_142
(rest.prepend (a:=284) (n:=142) piece2225_0_284
piece2225_0_426)))) (by decide +kernel))
private theorem piece2226_0_0 : part store 2226 0 0 150 = true := by decide +kernel
private theorem piece2226_0_150 : rest store 2226 0 150 = true := by decide +kernel
private theorem frame2226 : portion store 2226 1 := (portion.one (i:=2226) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece2226_0_0
piece2226_0_150)) (by decide +kernel))
private theorem frame2227 : portion store 2227 1 := (portion.one (i:=2227) (n:=1) (tailChecks.one (show rest store 2227 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2228 : portion store 2228 1 := (portion.one (i:=2228) (n:=1) (tailChecks.one (show rest store 2228 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2229 : portion store 2229 1 := (portion.one (i:=2229) (n:=1) (tailChecks.one (show rest store 2229 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2230 : portion store 2230 1 := (portion.one (i:=2230) (n:=1) (tailChecks.one (show rest store 2230 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2231 : portion store 2231 1 := (portion.one (i:=2231) (n:=1) (tailChecks.one (show rest store 2231 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2232_0_0 : part store 2232 0 0 144 = true := by decide +kernel
private theorem piece2232_0_144 : part store 2232 0 144 145 = true := by decide +kernel
private theorem piece2232_0_289 : rest store 2232 0 289 = true := by decide +kernel
private theorem frame2232 : portion store 2232 1 := (portion.one (i:=2232) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2232_0_0
(rest.prepend (a:=144) (n:=145) piece2232_0_144
piece2232_0_289))) (by decide +kernel))
private theorem piece2233_0_0 : part store 2233 0 0 142 = true := by decide +kernel
private theorem piece2233_0_142 : part store 2233 0 142 142 = true := by decide +kernel
private theorem piece2233_0_284 : part store 2233 0 284 142 = true := by decide +kernel
private theorem piece2233_0_426 : rest store 2233 0 426 = true := by decide +kernel
private theorem frame2233 : portion store 2233 1 := (portion.one (i:=2233) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2233_0_0
(rest.prepend (a:=142) (n:=142) piece2233_0_142
(rest.prepend (a:=284) (n:=142) piece2233_0_284
piece2233_0_426)))) (by decide +kernel))
private theorem piece2234_0_0 : part store 2234 0 0 152 = true := by decide +kernel
private theorem piece2234_0_152 : rest store 2234 0 152 = true := by decide +kernel
private theorem frame2234 : portion store 2234 1 := (portion.one (i:=2234) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece2234_0_0
piece2234_0_152)) (by decide +kernel))
private theorem frame2235 : portion store 2235 1 := (portion.one (i:=2235) (n:=1) (tailChecks.one (show rest store 2235 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2236 : portion store 2236 1 := (portion.one (i:=2236) (n:=1) (tailChecks.one (show rest store 2236 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2237 : portion store 2237 1 := (portion.one (i:=2237) (n:=1) (tailChecks.one (show rest store 2237 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2238_0_0 : rest store 2238 0 0 = true := by decide +kernel
private theorem piece2238_1_0 : rest store 2238 1 0 = true := by decide +kernel
private theorem frame2238 : portion store 2238 1 := (portion.one (i:=2238) (n:=2) (tailChecks.join
(tailChecks.one piece2238_0_0)
(tailChecks.one piece2238_1_0)) (by decide +kernel))
private theorem piece2239_0_0 : part store 2239 0 0 144 = true := by decide +kernel
private theorem piece2239_0_144 : part store 2239 0 144 145 = true := by decide +kernel
private theorem piece2239_0_289 : rest store 2239 0 289 = true := by decide +kernel
private theorem frame2239 : portion store 2239 1 := (portion.one (i:=2239) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2239_0_0
(rest.prepend (a:=144) (n:=145) piece2239_0_144
piece2239_0_289))) (by decide +kernel))
private theorem piece2240_0_0 : part store 2240 0 0 142 = true := by decide +kernel
private theorem piece2240_0_142 : part store 2240 0 142 142 = true := by decide +kernel
private theorem piece2240_0_284 : part store 2240 0 284 142 = true := by decide +kernel
private theorem piece2240_0_426 : rest store 2240 0 426 = true := by decide +kernel
private theorem frame2240 : portion store 2240 1 := (portion.one (i:=2240) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2240_0_0
(rest.prepend (a:=142) (n:=142) piece2240_0_142
(rest.prepend (a:=284) (n:=142) piece2240_0_284
piece2240_0_426)))) (by decide +kernel))
private theorem piece2241_0_0 : part store 2241 0 0 152 = true := by decide +kernel
private theorem piece2241_0_152 : rest store 2241 0 152 = true := by decide +kernel
private theorem frame2241 : portion store 2241 1 := (portion.one (i:=2241) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece2241_0_0
piece2241_0_152)) (by decide +kernel))
private theorem frame2242 : portion store 2242 1 := (portion.one (i:=2242) (n:=1) (tailChecks.one (show rest store 2242 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2243 : portion store 2243 1 := (portion.one (i:=2243) (n:=1) (tailChecks.one (show rest store 2243 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2244 : portion store 2244 1 := (portion.one (i:=2244) (n:=1) (tailChecks.one (show rest store 2244 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2245_0_0 : part store 2245 0 0 139 = true := by decide +kernel
private theorem piece2245_0_139 : part store 2245 0 139 139 = true := by decide +kernel
private theorem piece2245_0_278 : part store 2245 0 278 139 = true := by decide +kernel
private theorem piece2245_0_417 : rest store 2245 0 417 = true := by decide +kernel
private theorem frame2245 : portion store 2245 1 := (portion.one (i:=2245) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=139) piece2245_0_0
(rest.prepend (a:=139) (n:=139) piece2245_0_139
(rest.prepend (a:=278) (n:=139) piece2245_0_278
piece2245_0_417)))) (by decide +kernel))
private theorem frame2246 : portion store 2246 1 := (portion.one (i:=2246) (n:=1) (tailChecks.one (show rest store 2246 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2247 : portion store 2247 1 := (portion.one (i:=2247) (n:=1) (tailChecks.one (show rest store 2247 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2248_0_0 : part store 2248 0 0 144 = true := by decide +kernel
private theorem piece2248_0_144 : part store 2248 0 144 145 = true := by decide +kernel
private theorem piece2248_0_289 : rest store 2248 0 289 = true := by decide +kernel
private theorem frame2248 : portion store 2248 1 := (portion.one (i:=2248) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2248_0_0
(rest.prepend (a:=144) (n:=145) piece2248_0_144
piece2248_0_289))) (by decide +kernel))
private theorem piece2249_0_0 : part store 2249 0 0 142 = true := by decide +kernel
private theorem piece2249_0_142 : part store 2249 0 142 142 = true := by decide +kernel
private theorem piece2249_0_284 : part store 2249 0 284 142 = true := by decide +kernel
private theorem piece2249_0_426 : rest store 2249 0 426 = true := by decide +kernel
private theorem frame2249 : portion store 2249 1 := (portion.one (i:=2249) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2249_0_0
(rest.prepend (a:=142) (n:=142) piece2249_0_142
(rest.prepend (a:=284) (n:=142) piece2249_0_284
piece2249_0_426)))) (by decide +kernel))
private theorem piece2250_0_0 : part store 2250 0 0 141 = true := by decide +kernel
private theorem piece2250_0_141 : rest store 2250 0 141 = true := by decide +kernel
private theorem frame2250 : portion store 2250 1 := (portion.one (i:=2250) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2250_0_0
piece2250_0_141)) (by decide +kernel))
private theorem frame2251 : portion store 2251 1 := (portion.one (i:=2251) (n:=1) (tailChecks.one (show rest store 2251 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2252 : portion store 2252 1 := (portion.one (i:=2252) (n:=1) (tailChecks.one (show rest store 2252 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2253 : portion store 2253 1 := (portion.one (i:=2253) (n:=1) (tailChecks.one (show rest store 2253 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2254 : portion store 2254 1 := (portion.one (i:=2254) (n:=1) (tailChecks.one (show rest store 2254 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2255_0_0 : part store 2255 0 0 144 = true := by decide +kernel
private theorem piece2255_0_144 : part store 2255 0 144 145 = true := by decide +kernel
private theorem piece2255_0_289 : rest store 2255 0 289 = true := by decide +kernel
private theorem frame2255 : portion store 2255 1 := (portion.one (i:=2255) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2255_0_0
(rest.prepend (a:=144) (n:=145) piece2255_0_144
piece2255_0_289))) (by decide +kernel))
private theorem piece2256_0_0 : part store 2256 0 0 142 = true := by decide +kernel
private theorem piece2256_0_142 : part store 2256 0 142 142 = true := by decide +kernel
private theorem piece2256_0_284 : part store 2256 0 284 142 = true := by decide +kernel
private theorem piece2256_0_426 : rest store 2256 0 426 = true := by decide +kernel
private theorem frame2256 : portion store 2256 1 := (portion.one (i:=2256) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2256_0_0
(rest.prepend (a:=142) (n:=142) piece2256_0_142
(rest.prepend (a:=284) (n:=142) piece2256_0_284
piece2256_0_426)))) (by decide +kernel))
private theorem piece2257_0_0 : part store 2257 0 0 123 = true := by decide +kernel
private theorem piece2257_0_123 : rest store 2257 0 123 = true := by decide +kernel
private theorem frame2257 : portion store 2257 1 := (portion.one (i:=2257) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=123) piece2257_0_0
piece2257_0_123)) (by decide +kernel))
private theorem frame2258 : portion store 2258 1 := (portion.one (i:=2258) (n:=1) (tailChecks.one (show rest store 2258 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2259 : portion store 2259 1 := (portion.one (i:=2259) (n:=1) (tailChecks.one (show rest store 2259 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2260 : portion store 2260 1 := (portion.one (i:=2260) (n:=1) (tailChecks.one (show rest store 2260 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2261 : portion store 2261 1 := (portion.one (i:=2261) (n:=1) (tailChecks.one (show rest store 2261 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2262_0_0 : part store 2262 0 0 141 = true := by decide +kernel
private theorem piece2262_0_141 : part store 2262 0 141 141 = true := by decide +kernel
private theorem piece2262_0_282 : rest store 2262 0 282 = true := by decide +kernel
private theorem frame2262 : portion store 2262 1 := (portion.one (i:=2262) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2262_0_0
(rest.prepend (a:=141) (n:=141) piece2262_0_141
piece2262_0_282))) (by decide +kernel))
private theorem frame2263 : portion store 2263 1 := (portion.one (i:=2263) (n:=1) (tailChecks.one (show rest store 2263 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2264_0_0 : part store 2264 0 0 117 = true := by decide +kernel
private theorem piece2264_0_117 : rest store 2264 0 117 = true := by decide +kernel
private theorem frame2264 : portion store 2264 1 := (portion.one (i:=2264) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=117) piece2264_0_0
piece2264_0_117)) (by decide +kernel))
private theorem piece2265_0_0 : part store 2265 0 0 142 = true := by decide +kernel
private theorem piece2265_0_142 : part store 2265 0 142 142 = true := by decide +kernel
private theorem piece2265_0_284 : part store 2265 0 284 142 = true := by decide +kernel
private theorem piece2265_0_426 : rest store 2265 0 426 = true := by decide +kernel
private theorem frame2265 : portion store 2265 1 := (portion.one (i:=2265) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2265_0_0
(rest.prepend (a:=142) (n:=142) piece2265_0_142
(rest.prepend (a:=284) (n:=142) piece2265_0_284
piece2265_0_426)))) (by decide +kernel))
private theorem piece2266_0_0 : part store 2266 0 0 85 = true := by decide +kernel
private theorem piece2266_0_85 : rest store 2266 0 85 = true := by decide +kernel
private theorem frame2266 : portion store 2266 1 := (portion.one (i:=2266) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece2266_0_0
piece2266_0_85)) (by decide +kernel))
private theorem frame2267 : portion store 2267 1 := (portion.one (i:=2267) (n:=1) (tailChecks.one (show rest store 2267 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2268 : portion store 2268 1 := (portion.one (i:=2268) (n:=1) (tailChecks.one (show rest store 2268 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2269 : portion store 2269 1 := (portion.one (i:=2269) (n:=1) (tailChecks.one (show rest store 2269 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2270 : portion store 2270 1 := (portion.one (i:=2270) (n:=1) (tailChecks.one (show rest store 2270 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2271_0_0 : part store 2271 0 0 140 = true := by decide +kernel
private theorem piece2271_0_140 : part store 2271 0 140 141 = true := by decide +kernel
private theorem piece2271_0_281 : rest store 2271 0 281 = true := by decide +kernel
private theorem frame2271 : portion store 2271 1 := (portion.one (i:=2271) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece2271_0_0
(rest.prepend (a:=140) (n:=141) piece2271_0_140
piece2271_0_281))) (by decide +kernel))
private theorem piece2272_0_0 : part store 2272 0 0 139 = true := by decide +kernel
private theorem piece2272_0_139 : part store 2272 0 139 139 = true := by decide +kernel
private theorem piece2272_0_278 : part store 2272 0 278 139 = true := by decide +kernel
private theorem piece2272_0_417 : rest store 2272 0 417 = true := by decide +kernel
private theorem frame2272 : portion store 2272 1 := (portion.one (i:=2272) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=139) piece2272_0_0
(rest.prepend (a:=139) (n:=139) piece2272_0_139
(rest.prepend (a:=278) (n:=139) piece2272_0_278
piece2272_0_417)))) (by decide +kernel))
private theorem piece2273_0_0 : part store 2273 0 0 142 = true := by decide +kernel
private theorem piece2273_0_142 : part store 2273 0 142 142 = true := by decide +kernel
private theorem piece2273_0_284 : part store 2273 0 284 142 = true := by decide +kernel
private theorem piece2273_0_426 : rest store 2273 0 426 = true := by decide +kernel
private theorem frame2273 : portion store 2273 1 := (portion.one (i:=2273) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2273_0_0
(rest.prepend (a:=142) (n:=142) piece2273_0_142
(rest.prepend (a:=284) (n:=142) piece2273_0_284
piece2273_0_426)))) (by decide +kernel))
private theorem piece2274_0_0 : part store 2274 0 0 146 = true := by decide +kernel
private theorem piece2274_0_146 : rest store 2274 0 146 = true := by decide +kernel
private theorem frame2274 : portion store 2274 1 := (portion.one (i:=2274) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=146) piece2274_0_0
piece2274_0_146)) (by decide +kernel))
private theorem frame2275 : portion store 2275 1 := (portion.one (i:=2275) (n:=1) (tailChecks.one (show rest store 2275 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2276 : portion store 2276 1 := (portion.one (i:=2276) (n:=1) (tailChecks.one (show rest store 2276 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2277 : portion store 2277 1 := (portion.one (i:=2277) (n:=1) (tailChecks.one (show rest store 2277 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2278 : portion store 2278 1 := (portion.one (i:=2278) (n:=1) (tailChecks.one (show rest store 2278 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2279_0_0 : part store 2279 0 0 152 = true := by decide +kernel
private theorem piece2279_0_152 : rest store 2279 0 152 = true := by decide +kernel
private theorem frame2279 : portion store 2279 1 := (portion.one (i:=2279) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece2279_0_0
piece2279_0_152)) (by decide +kernel))
private theorem frame2280 : portion store 2280 1 := (portion.one (i:=2280) (n:=1) (tailChecks.one (show rest store 2280 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2281 : portion store 2281 1 := (portion.one (i:=2281) (n:=1) (tailChecks.one (show rest store 2281 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2282 : portion store 2282 1 := (portion.one (i:=2282) (n:=1) (tailChecks.one (show rest store 2282 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2283_0_0 : part store 2283 0 0 141 = true := by decide +kernel
private theorem piece2283_0_141 : part store 2283 0 141 141 = true := by decide +kernel
private theorem piece2283_0_282 : rest store 2283 0 282 = true := by decide +kernel
private theorem frame2283 : portion store 2283 1 := (portion.one (i:=2283) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2283_0_0
(rest.prepend (a:=141) (n:=141) piece2283_0_141
piece2283_0_282))) (by decide +kernel))
private theorem piece2284_0_0 : part store 2284 0 0 142 = true := by decide +kernel
private theorem piece2284_0_142 : part store 2284 0 142 142 = true := by decide +kernel
private theorem piece2284_0_284 : part store 2284 0 284 142 = true := by decide +kernel
private theorem piece2284_0_426 : rest store 2284 0 426 = true := by decide +kernel
private theorem frame2284 : portion store 2284 1 := (portion.one (i:=2284) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2284_0_0
(rest.prepend (a:=142) (n:=142) piece2284_0_142
(rest.prepend (a:=284) (n:=142) piece2284_0_284
piece2284_0_426)))) (by decide +kernel))
private theorem piece2285_0_0 : part store 2285 0 0 146 = true := by decide +kernel
private theorem piece2285_0_146 : rest store 2285 0 146 = true := by decide +kernel
private theorem frame2285 : portion store 2285 1 := (portion.one (i:=2285) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=146) piece2285_0_0
piece2285_0_146)) (by decide +kernel))
private theorem frame2286 : portion store 2286 1 := (portion.one (i:=2286) (n:=1) (tailChecks.one (show rest store 2286 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2287 : portion store 2287 1 := (portion.one (i:=2287) (n:=1) (tailChecks.one (show rest store 2287 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2288 : portion store 2288 1 := (portion.one (i:=2288) (n:=1) (tailChecks.one (show rest store 2288 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2289 : portion store 2289 1 := (portion.one (i:=2289) (n:=1) (tailChecks.one (show rest store 2289 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2290_0_0 : part store 2290 0 0 139 = true := by decide +kernel
private theorem piece2290_0_139 : part store 2290 0 139 139 = true := by decide +kernel
private theorem piece2290_0_278 : part store 2290 0 278 139 = true := by decide +kernel
private theorem piece2290_0_417 : rest store 2290 0 417 = true := by decide +kernel
private theorem frame2290 : portion store 2290 1 := (portion.one (i:=2290) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=139) piece2290_0_0
(rest.prepend (a:=139) (n:=139) piece2290_0_139
(rest.prepend (a:=278) (n:=139) piece2290_0_278
piece2290_0_417)))) (by decide +kernel))
private theorem piece2291_0_0 : part store 2291 0 0 85 = true := by decide +kernel
private theorem piece2291_0_85 : rest store 2291 0 85 = true := by decide +kernel
private theorem frame2291 : portion store 2291 1 := (portion.one (i:=2291) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece2291_0_0
piece2291_0_85)) (by decide +kernel))
private theorem frame2292 : portion store 2292 1 := (portion.one (i:=2292) (n:=1) (tailChecks.one (show rest store 2292 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2293 : portion store 2293 1 := (portion.one (i:=2293) (n:=1) (tailChecks.one (show rest store 2293 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2294 : portion store 2294 1 := (portion.one (i:=2294) (n:=1) (tailChecks.one (show rest store 2294 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2295 : portion store 2295 1 := (portion.one (i:=2295) (n:=1) (tailChecks.one (show rest store 2295 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2296_0_0 : part store 2296 0 0 142 = true := by decide +kernel
private theorem piece2296_0_142 : part store 2296 0 142 142 = true := by decide +kernel
private theorem piece2296_0_284 : part store 2296 0 284 142 = true := by decide +kernel
private theorem piece2296_0_426 : rest store 2296 0 426 = true := by decide +kernel
private theorem frame2296 : portion store 2296 1 := (portion.one (i:=2296) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2296_0_0
(rest.prepend (a:=142) (n:=142) piece2296_0_142
(rest.prepend (a:=284) (n:=142) piece2296_0_284
piece2296_0_426)))) (by decide +kernel))
private theorem frame2297 : portion store 2297 1 := (portion.one (i:=2297) (n:=1) (tailChecks.one (show rest store 2297 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2298 : portion store 2298 1 := (portion.one (i:=2298) (n:=1) (tailChecks.one (show rest store 2298 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2299 : portion store 2299 1 := (portion.one (i:=2299) (n:=1) (tailChecks.one (show rest store 2299 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2300 : portion store 2300 1 := (portion.one (i:=2300) (n:=1) (tailChecks.one (show rest store 2300 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2301 : portion store 2301 1 := (portion.one (i:=2301) (n:=1) (tailChecks.one (show rest store 2301 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2302 : portion store 2302 1 := (portion.one (i:=2302) (n:=1) (tailChecks.one (show rest store 2302 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2303 : portion store 2303 1 := (portion.one (i:=2303) (n:=1) (tailChecks.one (show rest store 2303 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2304 : portion store 2304 1 := (portion.one (i:=2304) (n:=1) (tailChecks.one (show rest store 2304 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2305 : portion store 2305 1 := (portion.one (i:=2305) (n:=1) (tailChecks.one (show rest store 2305 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2306 : portion store 2306 1 := (portion.one (i:=2306) (n:=1) (tailChecks.one (show rest store 2306 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2307 : portion store 2307 1 := (portion.one (i:=2307) (n:=1) (tailChecks.one (show rest store 2307 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2308 : portion store 2308 1 := (portion.one (i:=2308) (n:=1) (tailChecks.one (show rest store 2308 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2309 : portion store 2309 1 := (portion.one (i:=2309) (n:=1) (tailChecks.one (show rest store 2309 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2310 : portion store 2310 1 := (portion.one (i:=2310) (n:=1) (tailChecks.one (show rest store 2310 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2311_0_0 : part store 2311 0 0 132 = true := by decide +kernel
private theorem piece2311_0_132 : part store 2311 0 132 132 = true := by decide +kernel
private theorem piece2311_0_264 : rest store 2311 0 264 = true := by decide +kernel
private theorem frame2311 : portion store 2311 1 := (portion.one (i:=2311) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece2311_0_0
(rest.prepend (a:=132) (n:=132) piece2311_0_132
piece2311_0_264))) (by decide +kernel))
private theorem piece2312_0_0 : part store 2312 0 0 142 = true := by decide +kernel
private theorem piece2312_0_142 : part store 2312 0 142 142 = true := by decide +kernel
private theorem piece2312_0_284 : part store 2312 0 284 142 = true := by decide +kernel
private theorem piece2312_0_426 : rest store 2312 0 426 = true := by decide +kernel
private theorem frame2312 : portion store 2312 1 := (portion.one (i:=2312) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2312_0_0
(rest.prepend (a:=142) (n:=142) piece2312_0_142
(rest.prepend (a:=284) (n:=142) piece2312_0_284
piece2312_0_426)))) (by decide +kernel))
private theorem piece2313_0_0 : part store 2313 0 0 150 = true := by decide +kernel
private theorem piece2313_0_150 : rest store 2313 0 150 = true := by decide +kernel
private theorem frame2313 : portion store 2313 1 := (portion.one (i:=2313) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece2313_0_0
piece2313_0_150)) (by decide +kernel))
private theorem frame2314 : portion store 2314 1 := (portion.one (i:=2314) (n:=1) (tailChecks.one (show rest store 2314 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2315 : portion store 2315 1 := (portion.one (i:=2315) (n:=1) (tailChecks.one (show rest store 2315 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2316 : portion store 2316 1 := (portion.one (i:=2316) (n:=1) (tailChecks.one (show rest store 2316 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2317 : portion store 2317 1 := (portion.one (i:=2317) (n:=1) (tailChecks.one (show rest store 2317 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2318 : portion store 2318 1 := (portion.one (i:=2318) (n:=1) (tailChecks.one (show rest store 2318 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2319 : portion store 2319 1 := (portion.one (i:=2319) (n:=1) (tailChecks.one (show rest store 2319 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2320 : portion store 2320 1 := (portion.one (i:=2320) (n:=1) (tailChecks.one (show rest store 2320 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2321 : portion store 2321 1 := (portion.one (i:=2321) (n:=1) (tailChecks.one (show rest store 2321 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2322 : portion store 2322 1 := (portion.one (i:=2322) (n:=1) (tailChecks.one (show rest store 2322 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2323 : portion store 2323 1 := (portion.one (i:=2323) (n:=1) (tailChecks.one (show rest store 2323 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2324 : portion store 2324 1 := (portion.one (i:=2324) (n:=1) (tailChecks.one (show rest store 2324 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2325 : portion store 2325 1 := (portion.one (i:=2325) (n:=1) (tailChecks.one (show rest store 2325 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2326 : portion store 2326 1 := (portion.one (i:=2326) (n:=1) (tailChecks.one (show rest store 2326 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2327 : portion store 2327 1 := (portion.one (i:=2327) (n:=1) (tailChecks.one (show rest store 2327 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2328_0_0 : part store 2328 0 0 144 = true := by decide +kernel
private theorem piece2328_0_144 : part store 2328 0 144 144 = true := by decide +kernel
private theorem piece2328_0_288 : rest store 2328 0 288 = true := by decide +kernel
private theorem frame2328 : portion store 2328 1 := (portion.one (i:=2328) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2328_0_0
(rest.prepend (a:=144) (n:=144) piece2328_0_144
piece2328_0_288))) (by decide +kernel))
private theorem piece2329_0_0 : part store 2329 0 0 141 = true := by decide +kernel
private theorem piece2329_0_141 : part store 2329 0 141 142 = true := by decide +kernel
private theorem piece2329_0_283 : part store 2329 0 283 142 = true := by decide +kernel
private theorem piece2329_0_425 : rest store 2329 0 425 = true := by decide +kernel
private theorem frame2329 : portion store 2329 1 := (portion.one (i:=2329) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2329_0_0
(rest.prepend (a:=141) (n:=142) piece2329_0_141
(rest.prepend (a:=283) (n:=142) piece2329_0_283
piece2329_0_425)))) (by decide +kernel))
private theorem frame2330 : portion store 2330 1 := (portion.one (i:=2330) (n:=1) (tailChecks.one (show rest store 2330 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2331 : portion store 2331 1 := (portion.one (i:=2331) (n:=1) (tailChecks.one (show rest store 2331 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2332_0_0 : rest store 2332 0 0 = true := by decide +kernel
private theorem piece2332_1_0 : rest store 2332 1 0 = true := by decide +kernel
private theorem frame2332 : portion store 2332 1 := (portion.one (i:=2332) (n:=2) (tailChecks.join
(tailChecks.one piece2332_0_0)
(tailChecks.one piece2332_1_0)) (by decide +kernel))
private theorem piece2333_0_0 : part store 2333 0 0 144 = true := by decide +kernel
private theorem piece2333_0_144 : part store 2333 0 144 144 = true := by decide +kernel
private theorem piece2333_0_288 : rest store 2333 0 288 = true := by decide +kernel
private theorem frame2333 : portion store 2333 1 := (portion.one (i:=2333) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2333_0_0
(rest.prepend (a:=144) (n:=144) piece2333_0_144
piece2333_0_288))) (by decide +kernel))
private theorem piece2334_0_0 : part store 2334 0 0 149 = true := by decide +kernel
private theorem piece2334_0_149 : rest store 2334 0 149 = true := by decide +kernel
private theorem frame2334 : portion store 2334 1 := (portion.one (i:=2334) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=149) piece2334_0_0
piece2334_0_149)) (by decide +kernel))
private theorem frame2335 : portion store 2335 1 := (portion.one (i:=2335) (n:=1) (tailChecks.one (show rest store 2335 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2336 : portion store 2336 1 := (portion.one (i:=2336) (n:=1) (tailChecks.one (show rest store 2336 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2337 : portion store 2337 1 := (portion.one (i:=2337) (n:=1) (tailChecks.one (show rest store 2337 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2338 : portion store 2338 1 := (portion.one (i:=2338) (n:=1) (tailChecks.one (show rest store 2338 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2339_0_0 : part store 2339 0 0 140 = true := by decide +kernel
private theorem piece2339_0_140 : part store 2339 0 140 141 = true := by decide +kernel
private theorem piece2339_0_281 : rest store 2339 0 281 = true := by decide +kernel
private theorem frame2339 : portion store 2339 1 := (portion.one (i:=2339) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece2339_0_0
(rest.prepend (a:=140) (n:=141) piece2339_0_140
piece2339_0_281))) (by decide +kernel))
private theorem frame2340 : portion store 2340 1 := (portion.one (i:=2340) (n:=1) (tailChecks.one (show rest store 2340 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2341_0_0 : part store 2341 0 0 136 = true := by decide +kernel
private theorem piece2341_0_136 : part store 2341 0 136 136 = true := by decide +kernel
private theorem piece2341_0_272 : part store 2341 0 272 136 = true := by decide +kernel
private theorem piece2341_0_408 : rest store 2341 0 408 = true := by decide +kernel
private theorem frame2341 : portion store 2341 1 := (portion.one (i:=2341) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=136) piece2341_0_0
(rest.prepend (a:=136) (n:=136) piece2341_0_136
(rest.prepend (a:=272) (n:=136) piece2341_0_272
piece2341_0_408)))) (by decide +kernel))
private theorem piece2342_0_0 : part store 2342 0 0 146 = true := by decide +kernel
private theorem piece2342_0_146 : rest store 2342 0 146 = true := by decide +kernel
private theorem frame2342 : portion store 2342 1 := (portion.one (i:=2342) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=146) piece2342_0_0
piece2342_0_146)) (by decide +kernel))
private theorem frame2343 : portion store 2343 1 := (portion.one (i:=2343) (n:=1) (tailChecks.one (show rest store 2343 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2344 : portion store 2344 1 := (portion.one (i:=2344) (n:=1) (tailChecks.one (show rest store 2344 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2345 : portion store 2345 1 := (portion.one (i:=2345) (n:=1) (tailChecks.one (show rest store 2345 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2346_0_0 : part store 2346 0 0 152 = true := by decide +kernel
private theorem piece2346_0_152 : rest store 2346 0 152 = true := by decide +kernel
private theorem frame2346 : portion store 2346 1 := (portion.one (i:=2346) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece2346_0_0
piece2346_0_152)) (by decide +kernel))
private theorem frame2347 : portion store 2347 1 := (portion.one (i:=2347) (n:=1) (tailChecks.one (show rest store 2347 0 0 = true from by decide +kernel)) (by decide +kernel))
theorem part25 : portion store 2207 141 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2207
frame2208)
(portion.join
frame2209
frame2210))
(portion.join
(portion.join
frame2211
frame2212)
(portion.join
frame2213
frame2214)))
(portion.join
(portion.join
(portion.join
frame2215
frame2216)
(portion.join
frame2217
frame2218))
(portion.join
(portion.join
frame2219
frame2220)
(portion.join
frame2221
(portion.join
frame2222
frame2223)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2224
frame2225)
(portion.join
frame2226
frame2227))
(portion.join
(portion.join
frame2228
frame2229)
(portion.join
frame2230
(portion.join
frame2231
frame2232))))
(portion.join
(portion.join
(portion.join
frame2233
frame2234)
(portion.join
frame2235
frame2236))
(portion.join
(portion.join
frame2237
frame2238)
(portion.join
frame2239
(portion.join
frame2240
frame2241))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2242
frame2243)
(portion.join
frame2244
frame2245))
(portion.join
(portion.join
frame2246
frame2247)
(portion.join
frame2248
frame2249)))
(portion.join
(portion.join
(portion.join
frame2250
frame2251)
(portion.join
frame2252
frame2253))
(portion.join
(portion.join
frame2254
frame2255)
(portion.join
frame2256
(portion.join
frame2257
frame2258)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2259
frame2260)
(portion.join
frame2261
frame2262))
(portion.join
(portion.join
frame2263
frame2264)
(portion.join
frame2265
(portion.join
frame2266
frame2267))))
(portion.join
(portion.join
(portion.join
frame2268
frame2269)
(portion.join
frame2270
frame2271))
(portion.join
(portion.join
frame2272
frame2273)
(portion.join
frame2274
(portion.join
frame2275
frame2276)))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2277
frame2278)
(portion.join
frame2279
frame2280))
(portion.join
(portion.join
frame2281
frame2282)
(portion.join
frame2283
frame2284)))
(portion.join
(portion.join
(portion.join
frame2285
frame2286)
(portion.join
frame2287
frame2288))
(portion.join
(portion.join
frame2289
frame2290)
(portion.join
frame2291
(portion.join
frame2292
frame2293)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2294
frame2295)
(portion.join
frame2296
frame2297))
(portion.join
(portion.join
frame2298
frame2299)
(portion.join
frame2300
(portion.join
frame2301
frame2302))))
(portion.join
(portion.join
(portion.join
frame2303
frame2304)
(portion.join
frame2305
frame2306))
(portion.join
(portion.join
frame2307
frame2308)
(portion.join
frame2309
(portion.join
frame2310
frame2311))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2312
frame2313)
(portion.join
frame2314
frame2315))
(portion.join
(portion.join
frame2316
frame2317)
(portion.join
frame2318
(portion.join
frame2319
frame2320))))
(portion.join
(portion.join
(portion.join
frame2321
frame2322)
(portion.join
frame2323
frame2324))
(portion.join
(portion.join
frame2325
frame2326)
(portion.join
frame2327
(portion.join
frame2328
frame2329)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2330
frame2331)
(portion.join
frame2332
frame2333))
(portion.join
(portion.join
frame2334
frame2335)
(portion.join
frame2336
(portion.join
frame2337
frame2338))))
(portion.join
(portion.join
(portion.join
frame2339
frame2340)
(portion.join
frame2341
frame2342))
(portion.join
(portion.join
frame2343
frame2344)
(portion.join
frame2345
(portion.join
frame2346
frame2347))))))))
end SquareFreeLists.QueryBatch
