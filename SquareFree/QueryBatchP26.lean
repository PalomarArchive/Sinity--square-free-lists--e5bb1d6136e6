module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2348_0_0 : part store 2348 0 0 137 = true := by decide +kernel
private theorem piece2348_0_137 : part store 2348 0 137 137 = true := by decide +kernel
private theorem piece2348_0_274 : rest store 2348 0 274 = true := by decide +kernel
private theorem frame2348 : portion store 2348 1 := (portion.one (i:=2348) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=137) piece2348_0_0
(rest.prepend (a:=137) (n:=137) piece2348_0_137
piece2348_0_274))) (by decide +kernel))
private theorem piece2349_0_0 : part store 2349 0 0 117 = true := by decide +kernel
private theorem piece2349_0_117 : rest store 2349 0 117 = true := by decide +kernel
private theorem frame2349 : portion store 2349 1 := (portion.one (i:=2349) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=117) piece2349_0_0
piece2349_0_117)) (by decide +kernel))
private theorem frame2350 : portion store 2350 1 := (portion.one (i:=2350) (n:=1) (tailChecks.one (show rest store 2350 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2351_0_0 : part store 2351 0 0 140 = true := by decide +kernel
private theorem piece2351_0_140 : part store 2351 0 140 140 = true := by decide +kernel
private theorem piece2351_0_280 : rest store 2351 0 280 = true := by decide +kernel
private theorem frame2351 : portion store 2351 1 := (portion.one (i:=2351) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece2351_0_0
(rest.prepend (a:=140) (n:=140) piece2351_0_140
piece2351_0_280))) (by decide +kernel))
private theorem piece2352_0_0 : part store 2352 0 0 140 = true := by decide +kernel
private theorem piece2352_0_140 : part store 2352 0 140 140 = true := by decide +kernel
private theorem piece2352_0_280 : rest store 2352 0 280 = true := by decide +kernel
private theorem frame2352 : portion store 2352 1 := (portion.one (i:=2352) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece2352_0_0
(rest.prepend (a:=140) (n:=140) piece2352_0_140
piece2352_0_280))) (by decide +kernel))
private theorem frame2353 : portion store 2353 1 := (portion.one (i:=2353) (n:=1) (tailChecks.one (show rest store 2353 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2354 : portion store 2354 1 := (portion.one (i:=2354) (n:=1) (tailChecks.one (show rest store 2354 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2355 : portion store 2355 1 := (portion.one (i:=2355) (n:=1) (tailChecks.one (show rest store 2355 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2356_0_0 : part store 2356 0 0 129 = true := by decide +kernel
private theorem piece2356_0_129 : rest store 2356 0 129 = true := by decide +kernel
private theorem frame2356 : portion store 2356 1 := (portion.one (i:=2356) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=129) piece2356_0_0
piece2356_0_129)) (by decide +kernel))
private theorem piece2357_0_0 : part store 2357 0 0 132 = true := by decide +kernel
private theorem piece2357_0_132 : part store 2357 0 132 132 = true := by decide +kernel
private theorem piece2357_0_264 : rest store 2357 0 264 = true := by decide +kernel
private theorem frame2357 : portion store 2357 1 := (portion.one (i:=2357) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece2357_0_0
(rest.prepend (a:=132) (n:=132) piece2357_0_132
piece2357_0_264))) (by decide +kernel))
private theorem frame2358 : portion store 2358 1 := (portion.one (i:=2358) (n:=1) (tailChecks.one (show rest store 2358 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2359 : portion store 2359 1 := (portion.one (i:=2359) (n:=1) (tailChecks.one (show rest store 2359 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2360 : portion store 2360 1 := (portion.one (i:=2360) (n:=1) (tailChecks.one (show rest store 2360 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2361_0_0 : part store 2361 0 0 140 = true := by decide +kernel
private theorem piece2361_0_140 : part store 2361 0 140 141 = true := by decide +kernel
private theorem piece2361_0_281 : rest store 2361 0 281 = true := by decide +kernel
private theorem frame2361 : portion store 2361 1 := (portion.one (i:=2361) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece2361_0_0
(rest.prepend (a:=140) (n:=141) piece2361_0_140
piece2361_0_281))) (by decide +kernel))
private theorem piece2362_0_0 : part store 2362 0 0 146 = true := by decide +kernel
private theorem piece2362_0_146 : rest store 2362 0 146 = true := by decide +kernel
private theorem frame2362 : portion store 2362 1 := (portion.one (i:=2362) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=146) piece2362_0_0
piece2362_0_146)) (by decide +kernel))
private theorem piece2363_0_0 : part store 2363 0 0 117 = true := by decide +kernel
private theorem piece2363_0_117 : rest store 2363 0 117 = true := by decide +kernel
private theorem frame2363 : portion store 2363 1 := (portion.one (i:=2363) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=117) piece2363_0_0
piece2363_0_117)) (by decide +kernel))
private theorem frame2364 : portion store 2364 1 := (portion.one (i:=2364) (n:=1) (tailChecks.one (show rest store 2364 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2365_0_0 : part store 2365 0 0 141 = true := by decide +kernel
private theorem piece2365_0_141 : rest store 2365 0 141 = true := by decide +kernel
private theorem frame2365 : portion store 2365 1 := (portion.one (i:=2365) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2365_0_0
piece2365_0_141)) (by decide +kernel))
private theorem frame2366 : portion store 2366 1 := (portion.one (i:=2366) (n:=1) (tailChecks.one (show rest store 2366 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2367 : portion store 2367 1 := (portion.one (i:=2367) (n:=1) (tailChecks.one (show rest store 2367 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2368_0_0 : part store 2368 0 0 150 = true := by decide +kernel
private theorem piece2368_0_150 : rest store 2368 0 150 = true := by decide +kernel
private theorem frame2368 : portion store 2368 1 := (portion.one (i:=2368) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece2368_0_0
piece2368_0_150)) (by decide +kernel))
private theorem piece2369_0_0 : part store 2369 0 0 141 = true := by decide +kernel
private theorem piece2369_0_141 : part store 2369 0 141 142 = true := by decide +kernel
private theorem piece2369_0_283 : part store 2369 0 283 141 = true := by decide +kernel
private theorem piece2369_0_424 : rest store 2369 0 424 = true := by decide +kernel
private theorem frame2369 : portion store 2369 1 := (portion.one (i:=2369) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2369_0_0
(rest.prepend (a:=141) (n:=142) piece2369_0_141
(rest.prepend (a:=283) (n:=141) piece2369_0_283
piece2369_0_424)))) (by decide +kernel))
private theorem piece2370_0_0 : part store 2370 0 0 151 = true := by decide +kernel
private theorem piece2370_0_151 : rest store 2370 0 151 = true := by decide +kernel
private theorem frame2370 : portion store 2370 1 := (portion.one (i:=2370) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece2370_0_0
piece2370_0_151)) (by decide +kernel))
private theorem frame2371 : portion store 2371 1 := (portion.one (i:=2371) (n:=1) (tailChecks.one (show rest store 2371 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2372 : portion store 2372 1 := (portion.one (i:=2372) (n:=1) (tailChecks.one (show rest store 2372 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2373 : portion store 2373 1 := (portion.one (i:=2373) (n:=1) (tailChecks.one (show rest store 2373 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2374_0_0 : rest store 2374 0 0 = true := by decide +kernel
private theorem piece2374_1_0 : rest store 2374 1 0 = true := by decide +kernel
private theorem frame2374 : portion store 2374 1 := (portion.one (i:=2374) (n:=2) (tailChecks.join
(tailChecks.one piece2374_0_0)
(tailChecks.one piece2374_1_0)) (by decide +kernel))
private theorem frame2375 : portion store 2375 1 := (portion.one (i:=2375) (n:=1) (tailChecks.one (show rest store 2375 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2376_0_0 : part store 2376 0 0 144 = true := by decide +kernel
private theorem piece2376_0_144 : part store 2376 0 144 144 = true := by decide +kernel
private theorem piece2376_0_288 : rest store 2376 0 288 = true := by decide +kernel
private theorem frame2376 : portion store 2376 1 := (portion.one (i:=2376) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2376_0_0
(rest.prepend (a:=144) (n:=144) piece2376_0_144
piece2376_0_288))) (by decide +kernel))
private theorem piece2377_0_0 : part store 2377 0 0 144 = true := by decide +kernel
private theorem piece2377_0_144 : part store 2377 0 144 144 = true := by decide +kernel
private theorem piece2377_0_288 : rest store 2377 0 288 = true := by decide +kernel
private theorem frame2377 : portion store 2377 1 := (portion.one (i:=2377) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2377_0_0
(rest.prepend (a:=144) (n:=144) piece2377_0_144
piece2377_0_288))) (by decide +kernel))
private theorem piece2378_0_0 : part store 2378 0 0 141 = true := by decide +kernel
private theorem piece2378_0_141 : part store 2378 0 141 142 = true := by decide +kernel
private theorem piece2378_0_283 : part store 2378 0 283 141 = true := by decide +kernel
private theorem piece2378_0_424 : rest store 2378 0 424 = true := by decide +kernel
private theorem frame2378 : portion store 2378 1 := (portion.one (i:=2378) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2378_0_0
(rest.prepend (a:=141) (n:=142) piece2378_0_141
(rest.prepend (a:=283) (n:=141) piece2378_0_283
piece2378_0_424)))) (by decide +kernel))
private theorem piece2379_0_0 : part store 2379 0 0 151 = true := by decide +kernel
private theorem piece2379_0_151 : rest store 2379 0 151 = true := by decide +kernel
private theorem frame2379 : portion store 2379 1 := (portion.one (i:=2379) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece2379_0_0
piece2379_0_151)) (by decide +kernel))
private theorem frame2380 : portion store 2380 1 := (portion.one (i:=2380) (n:=1) (tailChecks.one (show rest store 2380 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2381 : portion store 2381 1 := (portion.one (i:=2381) (n:=1) (tailChecks.one (show rest store 2381 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2382 : portion store 2382 1 := (portion.one (i:=2382) (n:=1) (tailChecks.one (show rest store 2382 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2383_0_0 : rest store 2383 0 0 = true := by decide +kernel
private theorem piece2383_1_0 : rest store 2383 1 0 = true := by decide +kernel
private theorem piece2383_2_0 : rest store 2383 2 0 = true := by decide +kernel
private theorem frame2383 : portion store 2383 1 := (portion.one (i:=2383) (n:=3) (tailChecks.join
(tailChecks.one piece2383_0_0)
(tailChecks.join
(tailChecks.one piece2383_1_0)
(tailChecks.one piece2383_2_0))) (by decide +kernel))
private theorem piece2384_0_0 : part store 2384 0 0 144 = true := by decide +kernel
private theorem piece2384_0_144 : part store 2384 0 144 144 = true := by decide +kernel
private theorem piece2384_0_288 : rest store 2384 0 288 = true := by decide +kernel
private theorem frame2384 : portion store 2384 1 := (portion.one (i:=2384) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2384_0_0
(rest.prepend (a:=144) (n:=144) piece2384_0_144
piece2384_0_288))) (by decide +kernel))
private theorem piece2385_0_0 : part store 2385 0 0 141 = true := by decide +kernel
private theorem piece2385_0_141 : part store 2385 0 141 142 = true := by decide +kernel
private theorem piece2385_0_283 : part store 2385 0 283 141 = true := by decide +kernel
private theorem piece2385_0_424 : rest store 2385 0 424 = true := by decide +kernel
private theorem frame2385 : portion store 2385 1 := (portion.one (i:=2385) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2385_0_0
(rest.prepend (a:=141) (n:=142) piece2385_0_141
(rest.prepend (a:=283) (n:=141) piece2385_0_283
piece2385_0_424)))) (by decide +kernel))
private theorem piece2386_0_0 : part store 2386 0 0 151 = true := by decide +kernel
private theorem piece2386_0_151 : rest store 2386 0 151 = true := by decide +kernel
private theorem frame2386 : portion store 2386 1 := (portion.one (i:=2386) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece2386_0_0
piece2386_0_151)) (by decide +kernel))
private theorem frame2387 : portion store 2387 1 := (portion.one (i:=2387) (n:=1) (tailChecks.one (show rest store 2387 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2388 : portion store 2388 1 := (portion.one (i:=2388) (n:=1) (tailChecks.one (show rest store 2388 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2389 : portion store 2389 1 := (portion.one (i:=2389) (n:=1) (tailChecks.one (show rest store 2389 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2390 : portion store 2390 1 := (portion.one (i:=2390) (n:=1) (tailChecks.one (show rest store 2390 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2391_0_0 : part store 2391 0 0 150 = true := by decide +kernel
private theorem piece2391_0_150 : rest store 2391 0 150 = true := by decide +kernel
private theorem frame2391 : portion store 2391 1 := (portion.one (i:=2391) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece2391_0_0
piece2391_0_150)) (by decide +kernel))
private theorem piece2392_0_0 : part store 2392 0 0 141 = true := by decide +kernel
private theorem piece2392_0_141 : part store 2392 0 141 142 = true := by decide +kernel
private theorem piece2392_0_283 : part store 2392 0 283 141 = true := by decide +kernel
private theorem piece2392_0_424 : rest store 2392 0 424 = true := by decide +kernel
private theorem frame2392 : portion store 2392 1 := (portion.one (i:=2392) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2392_0_0
(rest.prepend (a:=141) (n:=142) piece2392_0_141
(rest.prepend (a:=283) (n:=141) piece2392_0_283
piece2392_0_424)))) (by decide +kernel))
private theorem piece2393_0_0 : part store 2393 0 0 151 = true := by decide +kernel
private theorem piece2393_0_151 : rest store 2393 0 151 = true := by decide +kernel
private theorem frame2393 : portion store 2393 1 := (portion.one (i:=2393) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece2393_0_0
piece2393_0_151)) (by decide +kernel))
private theorem frame2394 : portion store 2394 1 := (portion.one (i:=2394) (n:=1) (tailChecks.one (show rest store 2394 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2395 : portion store 2395 1 := (portion.one (i:=2395) (n:=1) (tailChecks.one (show rest store 2395 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2396 : portion store 2396 1 := (portion.one (i:=2396) (n:=1) (tailChecks.one (show rest store 2396 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2397 : portion store 2397 1 := (portion.one (i:=2397) (n:=1) (tailChecks.one (show rest store 2397 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2398_0_0 : part store 2398 0 0 144 = true := by decide +kernel
private theorem piece2398_0_144 : part store 2398 0 144 144 = true := by decide +kernel
private theorem piece2398_0_288 : rest store 2398 0 288 = true := by decide +kernel
private theorem frame2398 : portion store 2398 1 := (portion.one (i:=2398) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2398_0_0
(rest.prepend (a:=144) (n:=144) piece2398_0_144
piece2398_0_288))) (by decide +kernel))
private theorem piece2399_0_0 : part store 2399 0 0 141 = true := by decide +kernel
private theorem piece2399_0_141 : part store 2399 0 141 142 = true := by decide +kernel
private theorem piece2399_0_283 : part store 2399 0 283 141 = true := by decide +kernel
private theorem piece2399_0_424 : rest store 2399 0 424 = true := by decide +kernel
private theorem frame2399 : portion store 2399 1 := (portion.one (i:=2399) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2399_0_0
(rest.prepend (a:=141) (n:=142) piece2399_0_141
(rest.prepend (a:=283) (n:=141) piece2399_0_283
piece2399_0_424)))) (by decide +kernel))
private theorem piece2400_0_0 : part store 2400 0 0 151 = true := by decide +kernel
private theorem piece2400_0_151 : rest store 2400 0 151 = true := by decide +kernel
private theorem frame2400 : portion store 2400 1 := (portion.one (i:=2400) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece2400_0_0
piece2400_0_151)) (by decide +kernel))
private theorem frame2401 : portion store 2401 1 := (portion.one (i:=2401) (n:=1) (tailChecks.one (show rest store 2401 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2402 : portion store 2402 1 := (portion.one (i:=2402) (n:=1) (tailChecks.one (show rest store 2402 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2403 : portion store 2403 1 := (portion.one (i:=2403) (n:=1) (tailChecks.one (show rest store 2403 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2404 : portion store 2404 1 := (portion.one (i:=2404) (n:=1) (tailChecks.one (show rest store 2404 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2405 : portion store 2405 1 := (portion.one (i:=2405) (n:=1) (tailChecks.one (show rest store 2405 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2406_0_0 : part store 2406 0 0 144 = true := by decide +kernel
private theorem piece2406_0_144 : part store 2406 0 144 144 = true := by decide +kernel
private theorem piece2406_0_288 : rest store 2406 0 288 = true := by decide +kernel
private theorem frame2406 : portion store 2406 1 := (portion.one (i:=2406) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2406_0_0
(rest.prepend (a:=144) (n:=144) piece2406_0_144
piece2406_0_288))) (by decide +kernel))
private theorem piece2407_0_0 : part store 2407 0 0 141 = true := by decide +kernel
private theorem piece2407_0_141 : part store 2407 0 141 142 = true := by decide +kernel
private theorem piece2407_0_283 : part store 2407 0 283 141 = true := by decide +kernel
private theorem piece2407_0_424 : rest store 2407 0 424 = true := by decide +kernel
private theorem frame2407 : portion store 2407 1 := (portion.one (i:=2407) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2407_0_0
(rest.prepend (a:=141) (n:=142) piece2407_0_141
(rest.prepend (a:=283) (n:=141) piece2407_0_283
piece2407_0_424)))) (by decide +kernel))
private theorem piece2408_0_0 : part store 2408 0 0 151 = true := by decide +kernel
private theorem piece2408_0_151 : rest store 2408 0 151 = true := by decide +kernel
private theorem frame2408 : portion store 2408 1 := (portion.one (i:=2408) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece2408_0_0
piece2408_0_151)) (by decide +kernel))
private theorem frame2409 : portion store 2409 1 := (portion.one (i:=2409) (n:=1) (tailChecks.one (show rest store 2409 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2410 : portion store 2410 1 := (portion.one (i:=2410) (n:=1) (tailChecks.one (show rest store 2410 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2411 : portion store 2411 1 := (portion.one (i:=2411) (n:=1) (tailChecks.one (show rest store 2411 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2412_0_0 : rest store 2412 0 0 = true := by decide +kernel
private theorem piece2412_1_0 : rest store 2412 1 0 = true := by decide +kernel
private theorem frame2412 : portion store 2412 1 := (portion.one (i:=2412) (n:=2) (tailChecks.join
(tailChecks.one piece2412_0_0)
(tailChecks.one piece2412_1_0)) (by decide +kernel))
private theorem piece2413_0_0 : part store 2413 0 0 144 = true := by decide +kernel
private theorem piece2413_0_144 : part store 2413 0 144 144 = true := by decide +kernel
private theorem piece2413_0_288 : rest store 2413 0 288 = true := by decide +kernel
private theorem frame2413 : portion store 2413 1 := (portion.one (i:=2413) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2413_0_0
(rest.prepend (a:=144) (n:=144) piece2413_0_144
piece2413_0_288))) (by decide +kernel))
private theorem piece2414_0_0 : part store 2414 0 0 141 = true := by decide +kernel
private theorem piece2414_0_141 : part store 2414 0 141 142 = true := by decide +kernel
private theorem piece2414_0_283 : part store 2414 0 283 141 = true := by decide +kernel
private theorem piece2414_0_424 : rest store 2414 0 424 = true := by decide +kernel
private theorem frame2414 : portion store 2414 1 := (portion.one (i:=2414) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2414_0_0
(rest.prepend (a:=141) (n:=142) piece2414_0_141
(rest.prepend (a:=283) (n:=141) piece2414_0_283
piece2414_0_424)))) (by decide +kernel))
private theorem piece2415_0_0 : part store 2415 0 0 85 = true := by decide +kernel
private theorem piece2415_0_85 : rest store 2415 0 85 = true := by decide +kernel
private theorem frame2415 : portion store 2415 1 := (portion.one (i:=2415) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece2415_0_0
piece2415_0_85)) (by decide +kernel))
private theorem frame2416 : portion store 2416 1 := (portion.one (i:=2416) (n:=1) (tailChecks.one (show rest store 2416 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2417 : portion store 2417 1 := (portion.one (i:=2417) (n:=1) (tailChecks.one (show rest store 2417 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2418 : portion store 2418 1 := (portion.one (i:=2418) (n:=1) (tailChecks.one (show rest store 2418 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2419_0_0 : part store 2419 0 0 141 = true := by decide +kernel
private theorem piece2419_0_141 : part store 2419 0 141 142 = true := by decide +kernel
private theorem piece2419_0_283 : part store 2419 0 283 141 = true := by decide +kernel
private theorem piece2419_0_424 : rest store 2419 0 424 = true := by decide +kernel
private theorem frame2419 : portion store 2419 1 := (portion.one (i:=2419) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2419_0_0
(rest.prepend (a:=141) (n:=142) piece2419_0_141
(rest.prepend (a:=283) (n:=141) piece2419_0_283
piece2419_0_424)))) (by decide +kernel))
private theorem piece2420_0_0 : part store 2420 0 0 106 = true := by decide +kernel
private theorem piece2420_0_106 : rest store 2420 0 106 = true := by decide +kernel
private theorem frame2420 : portion store 2420 1 := (portion.one (i:=2420) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=106) piece2420_0_0
piece2420_0_106)) (by decide +kernel))
private theorem frame2421 : portion store 2421 1 := (portion.one (i:=2421) (n:=1) (tailChecks.one (show rest store 2421 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2422_0_0 : part store 2422 0 0 144 = true := by decide +kernel
private theorem piece2422_0_144 : part store 2422 0 144 144 = true := by decide +kernel
private theorem piece2422_0_288 : rest store 2422 0 288 = true := by decide +kernel
private theorem frame2422 : portion store 2422 1 := (portion.one (i:=2422) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2422_0_0
(rest.prepend (a:=144) (n:=144) piece2422_0_144
piece2422_0_288))) (by decide +kernel))
private theorem piece2423_0_0 : part store 2423 0 0 140 = true := by decide +kernel
private theorem piece2423_0_140 : part store 2423 0 140 141 = true := by decide +kernel
private theorem piece2423_0_281 : rest store 2423 0 281 = true := by decide +kernel
private theorem frame2423 : portion store 2423 1 := (portion.one (i:=2423) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece2423_0_0
(rest.prepend (a:=140) (n:=141) piece2423_0_140
piece2423_0_281))) (by decide +kernel))
private theorem piece2424_0_0 : part store 2424 0 0 141 = true := by decide +kernel
private theorem piece2424_0_141 : part store 2424 0 141 142 = true := by decide +kernel
private theorem piece2424_0_283 : part store 2424 0 283 141 = true := by decide +kernel
private theorem piece2424_0_424 : rest store 2424 0 424 = true := by decide +kernel
private theorem frame2424 : portion store 2424 1 := (portion.one (i:=2424) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2424_0_0
(rest.prepend (a:=141) (n:=142) piece2424_0_141
(rest.prepend (a:=283) (n:=141) piece2424_0_283
piece2424_0_424)))) (by decide +kernel))
private theorem piece2425_0_0 : part store 2425 0 0 145 = true := by decide +kernel
private theorem piece2425_0_145 : rest store 2425 0 145 = true := by decide +kernel
private theorem frame2425 : portion store 2425 1 := (portion.one (i:=2425) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece2425_0_0
piece2425_0_145)) (by decide +kernel))
private theorem frame2426 : portion store 2426 1 := (portion.one (i:=2426) (n:=1) (tailChecks.one (show rest store 2426 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2427 : portion store 2427 1 := (portion.one (i:=2427) (n:=1) (tailChecks.one (show rest store 2427 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2428 : portion store 2428 1 := (portion.one (i:=2428) (n:=1) (tailChecks.one (show rest store 2428 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2429 : portion store 2429 1 := (portion.one (i:=2429) (n:=1) (tailChecks.one (show rest store 2429 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2430_0_0 : part store 2430 0 0 128 = true := by decide +kernel
private theorem piece2430_0_128 : rest store 2430 0 128 = true := by decide +kernel
private theorem frame2430 : portion store 2430 1 := (portion.one (i:=2430) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=128) piece2430_0_0
piece2430_0_128)) (by decide +kernel))
private theorem piece2431_0_0 : part store 2431 0 0 132 = true := by decide +kernel
private theorem piece2431_0_132 : part store 2431 0 132 132 = true := by decide +kernel
private theorem piece2431_0_264 : rest store 2431 0 264 = true := by decide +kernel
private theorem frame2431 : portion store 2431 1 := (portion.one (i:=2431) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece2431_0_0
(rest.prepend (a:=132) (n:=132) piece2431_0_132
piece2431_0_264))) (by decide +kernel))
private theorem piece2432_0_0 : part store 2432 0 0 141 = true := by decide +kernel
private theorem piece2432_0_141 : part store 2432 0 141 142 = true := by decide +kernel
private theorem piece2432_0_283 : part store 2432 0 283 141 = true := by decide +kernel
private theorem piece2432_0_424 : rest store 2432 0 424 = true := by decide +kernel
private theorem frame2432 : portion store 2432 1 := (portion.one (i:=2432) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2432_0_0
(rest.prepend (a:=141) (n:=142) piece2432_0_141
(rest.prepend (a:=283) (n:=141) piece2432_0_283
piece2432_0_424)))) (by decide +kernel))
private theorem piece2433_0_0 : part store 2433 0 0 151 = true := by decide +kernel
private theorem piece2433_0_151 : rest store 2433 0 151 = true := by decide +kernel
private theorem frame2433 : portion store 2433 1 := (portion.one (i:=2433) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece2433_0_0
piece2433_0_151)) (by decide +kernel))
private theorem frame2434 : portion store 2434 1 := (portion.one (i:=2434) (n:=1) (tailChecks.one (show rest store 2434 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2435 : portion store 2435 1 := (portion.one (i:=2435) (n:=1) (tailChecks.one (show rest store 2435 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2436 : portion store 2436 1 := (portion.one (i:=2436) (n:=1) (tailChecks.one (show rest store 2436 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2437 : portion store 2437 1 := (portion.one (i:=2437) (n:=1) (tailChecks.one (show rest store 2437 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2438_0_0 : part store 2438 0 0 118 = true := by decide +kernel
private theorem piece2438_0_118 : rest store 2438 0 118 = true := by decide +kernel
private theorem frame2438 : portion store 2438 1 := (portion.one (i:=2438) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=118) piece2438_0_0
piece2438_0_118)) (by decide +kernel))
theorem part26 : portion store 2348 91 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2348
frame2349)
(portion.join
frame2350
(portion.join
frame2351
frame2352)))
(portion.join
(portion.join
frame2353
(portion.join
frame2354
frame2355))
(portion.join
frame2356
(portion.join
frame2357
frame2358))))
(portion.join
(portion.join
(portion.join
frame2359
frame2360)
(portion.join
frame2361
(portion.join
frame2362
frame2363)))
(portion.join
(portion.join
frame2364
(portion.join
frame2365
frame2366))
(portion.join
frame2367
(portion.join
frame2368
frame2369)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2370
frame2371)
(portion.join
frame2372
(portion.join
frame2373
frame2374)))
(portion.join
(portion.join
frame2375
(portion.join
frame2376
frame2377))
(portion.join
frame2378
(portion.join
frame2379
frame2380))))
(portion.join
(portion.join
(portion.join
frame2381
(portion.join
frame2382
frame2383))
(portion.join
frame2384
(portion.join
frame2385
frame2386)))
(portion.join
(portion.join
frame2387
(portion.join
frame2388
frame2389))
(portion.join
frame2390
(portion.join
frame2391
frame2392))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2393
frame2394)
(portion.join
frame2395
(portion.join
frame2396
frame2397)))
(portion.join
(portion.join
frame2398
(portion.join
frame2399
frame2400))
(portion.join
frame2401
(portion.join
frame2402
frame2403))))
(portion.join
(portion.join
(portion.join
frame2404
(portion.join
frame2405
frame2406))
(portion.join
frame2407
(portion.join
frame2408
frame2409)))
(portion.join
(portion.join
frame2410
(portion.join
frame2411
frame2412))
(portion.join
frame2413
(portion.join
frame2414
frame2415)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2416
frame2417)
(portion.join
frame2418
(portion.join
frame2419
frame2420)))
(portion.join
(portion.join
frame2421
(portion.join
frame2422
frame2423))
(portion.join
frame2424
(portion.join
frame2425
frame2426))))
(portion.join
(portion.join
(portion.join
frame2427
(portion.join
frame2428
frame2429))
(portion.join
frame2430
(portion.join
frame2431
frame2432)))
(portion.join
(portion.join
frame2433
(portion.join
frame2434
frame2435))
(portion.join
frame2436
(portion.join
frame2437
frame2438)))))))
end SquareFreeLists.QueryBatch
