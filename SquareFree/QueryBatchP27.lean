module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2439_0_0 : part store 2439 0 0 141 = true := by decide +kernel
private theorem piece2439_0_141 : part store 2439 0 141 142 = true := by decide +kernel
private theorem piece2439_0_283 : part store 2439 0 283 141 = true := by decide +kernel
private theorem piece2439_0_424 : rest store 2439 0 424 = true := by decide +kernel
private theorem frame2439 : portion store 2439 1 := (portion.one (i:=2439) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2439_0_0
(rest.prepend (a:=141) (n:=142) piece2439_0_141
(rest.prepend (a:=283) (n:=141) piece2439_0_283
piece2439_0_424)))) (by decide +kernel))
private theorem piece2440_0_0 : part store 2440 0 0 132 = true := by decide +kernel
private theorem piece2440_0_132 : part store 2440 0 132 132 = true := by decide +kernel
private theorem piece2440_0_264 : rest store 2440 0 264 = true := by decide +kernel
private theorem frame2440 : portion store 2440 1 := (portion.one (i:=2440) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece2440_0_0
(rest.prepend (a:=132) (n:=132) piece2440_0_132
piece2440_0_264))) (by decide +kernel))
private theorem frame2441 : portion store 2441 1 := (portion.one (i:=2441) (n:=1) (tailChecks.one (show rest store 2441 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2442 : portion store 2442 1 := (portion.one (i:=2442) (n:=1) (tailChecks.one (show rest store 2442 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2443_0_0 : part store 2443 0 0 134 = true := by decide +kernel
private theorem piece2443_0_134 : part store 2443 0 134 134 = true := by decide +kernel
private theorem piece2443_0_268 : part store 2443 0 268 134 = true := by decide +kernel
private theorem piece2443_0_402 : rest store 2443 0 402 = true := by decide +kernel
private theorem frame2443 : portion store 2443 1 := (portion.one (i:=2443) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=134) piece2443_0_0
(rest.prepend (a:=134) (n:=134) piece2443_0_134
(rest.prepend (a:=268) (n:=134) piece2443_0_268
piece2443_0_402)))) (by decide +kernel))
private theorem piece2444_0_0 : part store 2444 0 0 116 = true := by decide +kernel
private theorem piece2444_0_116 : rest store 2444 0 116 = true := by decide +kernel
private theorem frame2444 : portion store 2444 1 := (portion.one (i:=2444) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=116) piece2444_0_0
piece2444_0_116)) (by decide +kernel))
private theorem piece2445_0_0 : part store 2445 0 0 141 = true := by decide +kernel
private theorem piece2445_0_141 : part store 2445 0 141 142 = true := by decide +kernel
private theorem piece2445_0_283 : part store 2445 0 283 141 = true := by decide +kernel
private theorem piece2445_0_424 : rest store 2445 0 424 = true := by decide +kernel
private theorem frame2445 : portion store 2445 1 := (portion.one (i:=2445) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2445_0_0
(rest.prepend (a:=141) (n:=142) piece2445_0_141
(rest.prepend (a:=283) (n:=141) piece2445_0_283
piece2445_0_424)))) (by decide +kernel))
private theorem piece2446_0_0 : part store 2446 0 0 151 = true := by decide +kernel
private theorem piece2446_0_151 : rest store 2446 0 151 = true := by decide +kernel
private theorem frame2446 : portion store 2446 1 := (portion.one (i:=2446) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece2446_0_0
piece2446_0_151)) (by decide +kernel))
private theorem frame2447 : portion store 2447 1 := (portion.one (i:=2447) (n:=1) (tailChecks.one (show rest store 2447 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2448 : portion store 2448 1 := (portion.one (i:=2448) (n:=1) (tailChecks.one (show rest store 2448 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2449 : portion store 2449 1 := (portion.one (i:=2449) (n:=1) (tailChecks.one (show rest store 2449 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2450 : portion store 2450 1 := (portion.one (i:=2450) (n:=1) (tailChecks.one (show rest store 2450 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2451_0_0 : part store 2451 0 0 140 = true := by decide +kernel
private theorem piece2451_0_140 : part store 2451 0 140 140 = true := by decide +kernel
private theorem piece2451_0_280 : rest store 2451 0 280 = true := by decide +kernel
private theorem frame2451 : portion store 2451 1 := (portion.one (i:=2451) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece2451_0_0
(rest.prepend (a:=140) (n:=140) piece2451_0_140
piece2451_0_280))) (by decide +kernel))
private theorem piece2452_0_0 : part store 2452 0 0 140 = true := by decide +kernel
private theorem piece2452_0_140 : part store 2452 0 140 140 = true := by decide +kernel
private theorem piece2452_0_280 : rest store 2452 0 280 = true := by decide +kernel
private theorem frame2452 : portion store 2452 1 := (portion.one (i:=2452) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece2452_0_0
(rest.prepend (a:=140) (n:=140) piece2452_0_140
piece2452_0_280))) (by decide +kernel))
private theorem piece2453_0_0 : part store 2453 0 0 141 = true := by decide +kernel
private theorem piece2453_0_141 : part store 2453 0 141 142 = true := by decide +kernel
private theorem piece2453_0_283 : part store 2453 0 283 141 = true := by decide +kernel
private theorem piece2453_0_424 : rest store 2453 0 424 = true := by decide +kernel
private theorem frame2453 : portion store 2453 1 := (portion.one (i:=2453) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2453_0_0
(rest.prepend (a:=141) (n:=142) piece2453_0_141
(rest.prepend (a:=283) (n:=141) piece2453_0_283
piece2453_0_424)))) (by decide +kernel))
private theorem piece2454_0_0 : part store 2454 0 0 151 = true := by decide +kernel
private theorem piece2454_0_151 : rest store 2454 0 151 = true := by decide +kernel
private theorem frame2454 : portion store 2454 1 := (portion.one (i:=2454) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece2454_0_0
piece2454_0_151)) (by decide +kernel))
private theorem frame2455 : portion store 2455 1 := (portion.one (i:=2455) (n:=1) (tailChecks.one (show rest store 2455 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2456 : portion store 2456 1 := (portion.one (i:=2456) (n:=1) (tailChecks.one (show rest store 2456 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2457 : portion store 2457 1 := (portion.one (i:=2457) (n:=1) (tailChecks.one (show rest store 2457 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2458 : portion store 2458 1 := (portion.one (i:=2458) (n:=1) (tailChecks.one (show rest store 2458 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2459_0_0 : part store 2459 0 0 140 = true := by decide +kernel
private theorem piece2459_0_140 : part store 2459 0 140 140 = true := by decide +kernel
private theorem piece2459_0_280 : rest store 2459 0 280 = true := by decide +kernel
private theorem frame2459 : portion store 2459 1 := (portion.one (i:=2459) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece2459_0_0
(rest.prepend (a:=140) (n:=140) piece2459_0_140
piece2459_0_280))) (by decide +kernel))
private theorem piece2460_0_0 : part store 2460 0 0 145 = true := by decide +kernel
private theorem piece2460_0_145 : rest store 2460 0 145 = true := by decide +kernel
private theorem frame2460 : portion store 2460 1 := (portion.one (i:=2460) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece2460_0_0
piece2460_0_145)) (by decide +kernel))
private theorem frame2461 : portion store 2461 1 := (portion.one (i:=2461) (n:=1) (tailChecks.one (show rest store 2461 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2462 : portion store 2462 1 := (portion.one (i:=2462) (n:=1) (tailChecks.one (show rest store 2462 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2463_0_0 : part store 2463 0 0 141 = true := by decide +kernel
private theorem piece2463_0_141 : part store 2463 0 141 142 = true := by decide +kernel
private theorem piece2463_0_283 : part store 2463 0 283 141 = true := by decide +kernel
private theorem piece2463_0_424 : rest store 2463 0 424 = true := by decide +kernel
private theorem frame2463 : portion store 2463 1 := (portion.one (i:=2463) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2463_0_0
(rest.prepend (a:=141) (n:=142) piece2463_0_141
(rest.prepend (a:=283) (n:=141) piece2463_0_283
piece2463_0_424)))) (by decide +kernel))
private theorem piece2464_0_0 : part store 2464 0 0 140 = true := by decide +kernel
private theorem piece2464_0_140 : part store 2464 0 140 140 = true := by decide +kernel
private theorem piece2464_0_280 : rest store 2464 0 280 = true := by decide +kernel
private theorem frame2464 : portion store 2464 1 := (portion.one (i:=2464) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece2464_0_0
(rest.prepend (a:=140) (n:=140) piece2464_0_140
piece2464_0_280))) (by decide +kernel))
private theorem piece2465_0_0 : part store 2465 0 0 141 = true := by decide +kernel
private theorem piece2465_0_141 : part store 2465 0 141 142 = true := by decide +kernel
private theorem piece2465_0_283 : part store 2465 0 283 141 = true := by decide +kernel
private theorem piece2465_0_424 : rest store 2465 0 424 = true := by decide +kernel
private theorem frame2465 : portion store 2465 1 := (portion.one (i:=2465) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2465_0_0
(rest.prepend (a:=141) (n:=142) piece2465_0_141
(rest.prepend (a:=283) (n:=141) piece2465_0_283
piece2465_0_424)))) (by decide +kernel))
private theorem piece2466_0_0 : part store 2466 0 0 145 = true := by decide +kernel
private theorem piece2466_0_145 : rest store 2466 0 145 = true := by decide +kernel
private theorem frame2466 : portion store 2466 1 := (portion.one (i:=2466) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece2466_0_0
piece2466_0_145)) (by decide +kernel))
private theorem frame2467 : portion store 2467 1 := (portion.one (i:=2467) (n:=1) (tailChecks.one (show rest store 2467 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2468 : portion store 2468 1 := (portion.one (i:=2468) (n:=1) (tailChecks.one (show rest store 2468 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2469 : portion store 2469 1 := (portion.one (i:=2469) (n:=1) (tailChecks.one (show rest store 2469 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2470 : portion store 2470 1 := (portion.one (i:=2470) (n:=1) (tailChecks.one (show rest store 2470 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2471_0_0 : part store 2471 0 0 85 = true := by decide +kernel
private theorem piece2471_0_85 : rest store 2471 0 85 = true := by decide +kernel
private theorem frame2471 : portion store 2471 1 := (portion.one (i:=2471) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece2471_0_0
piece2471_0_85)) (by decide +kernel))
private theorem frame2472 : portion store 2472 1 := (portion.one (i:=2472) (n:=1) (tailChecks.one (show rest store 2472 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2473 : portion store 2473 1 := (portion.one (i:=2473) (n:=1) (tailChecks.one (show rest store 2473 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2474 : portion store 2474 1 := (portion.one (i:=2474) (n:=1) (tailChecks.one (show rest store 2474 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2475 : portion store 2475 1 := (portion.one (i:=2475) (n:=1) (tailChecks.one (show rest store 2475 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2476 : portion store 2476 1 := (portion.one (i:=2476) (n:=1) (tailChecks.one (show rest store 2476 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2477 : portion store 2477 1 := (portion.one (i:=2477) (n:=1) (tailChecks.one (show rest store 2477 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2478 : portion store 2478 1 := (portion.one (i:=2478) (n:=1) (tailChecks.one (show rest store 2478 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2479_0_0 : part store 2479 0 0 150 = true := by decide +kernel
private theorem piece2479_0_150 : rest store 2479 0 150 = true := by decide +kernel
private theorem frame2479 : portion store 2479 1 := (portion.one (i:=2479) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece2479_0_0
piece2479_0_150)) (by decide +kernel))
private theorem frame2480 : portion store 2480 1 := (portion.one (i:=2480) (n:=1) (tailChecks.one (show rest store 2480 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2481_0_0 : part store 2481 0 0 134 = true := by decide +kernel
private theorem piece2481_0_134 : part store 2481 0 134 135 = true := by decide +kernel
private theorem piece2481_0_269 : rest store 2481 0 269 = true := by decide +kernel
private theorem frame2481 : portion store 2481 1 := (portion.one (i:=2481) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=134) piece2481_0_0
(rest.prepend (a:=134) (n:=135) piece2481_0_134
piece2481_0_269))) (by decide +kernel))
private theorem piece2482_0_0 : part store 2482 0 0 134 = true := by decide +kernel
private theorem piece2482_0_134 : part store 2482 0 134 134 = true := by decide +kernel
private theorem piece2482_0_268 : part store 2482 0 268 134 = true := by decide +kernel
private theorem piece2482_0_402 : rest store 2482 0 402 = true := by decide +kernel
private theorem frame2482 : portion store 2482 1 := (portion.one (i:=2482) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=134) piece2482_0_0
(rest.prepend (a:=134) (n:=134) piece2482_0_134
(rest.prepend (a:=268) (n:=134) piece2482_0_268
piece2482_0_402)))) (by decide +kernel))
private theorem piece2483_0_0 : part store 2483 0 0 131 = true := by decide +kernel
private theorem piece2483_0_131 : rest store 2483 0 131 = true := by decide +kernel
private theorem frame2483 : portion store 2483 1 := (portion.one (i:=2483) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=131) piece2483_0_0
piece2483_0_131)) (by decide +kernel))
private theorem frame2484 : portion store 2484 1 := (portion.one (i:=2484) (n:=1) (tailChecks.one (show rest store 2484 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2485 : portion store 2485 1 := (portion.one (i:=2485) (n:=1) (tailChecks.one (show rest store 2485 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2486 : portion store 2486 1 := (portion.one (i:=2486) (n:=1) (tailChecks.one (show rest store 2486 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2487 : portion store 2487 1 := (portion.one (i:=2487) (n:=1) (tailChecks.one (show rest store 2487 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2488_0_0 : part store 2488 0 0 134 = true := by decide +kernel
private theorem piece2488_0_134 : part store 2488 0 134 135 = true := by decide +kernel
private theorem piece2488_0_269 : rest store 2488 0 269 = true := by decide +kernel
private theorem frame2488 : portion store 2488 1 := (portion.one (i:=2488) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=134) piece2488_0_0
(rest.prepend (a:=134) (n:=135) piece2488_0_134
piece2488_0_269))) (by decide +kernel))
private theorem piece2489_0_0 : part store 2489 0 0 134 = true := by decide +kernel
private theorem piece2489_0_134 : part store 2489 0 134 134 = true := by decide +kernel
private theorem piece2489_0_268 : part store 2489 0 268 134 = true := by decide +kernel
private theorem piece2489_0_402 : rest store 2489 0 402 = true := by decide +kernel
private theorem frame2489 : portion store 2489 1 := (portion.one (i:=2489) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=134) piece2489_0_0
(rest.prepend (a:=134) (n:=134) piece2489_0_134
(rest.prepend (a:=268) (n:=134) piece2489_0_268
piece2489_0_402)))) (by decide +kernel))
private theorem frame2490 : portion store 2490 1 := (portion.one (i:=2490) (n:=1) (tailChecks.one (show rest store 2490 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2491 : portion store 2491 1 := (portion.one (i:=2491) (n:=1) (tailChecks.one (show rest store 2491 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2492 : portion store 2492 1 := (portion.one (i:=2492) (n:=1) (tailChecks.one (show rest store 2492 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2493 : portion store 2493 1 := (portion.one (i:=2493) (n:=1) (tailChecks.one (show rest store 2493 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2494_0_0 : part store 2494 0 0 141 = true := by decide +kernel
private theorem piece2494_0_141 : part store 2494 0 141 142 = true := by decide +kernel
private theorem piece2494_0_283 : part store 2494 0 283 141 = true := by decide +kernel
private theorem piece2494_0_424 : rest store 2494 0 424 = true := by decide +kernel
private theorem frame2494 : portion store 2494 1 := (portion.one (i:=2494) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2494_0_0
(rest.prepend (a:=141) (n:=142) piece2494_0_141
(rest.prepend (a:=283) (n:=141) piece2494_0_283
piece2494_0_424)))) (by decide +kernel))
private theorem piece2495_0_0 : part store 2495 0 0 113 = true := by decide +kernel
private theorem piece2495_0_113 : rest store 2495 0 113 = true := by decide +kernel
private theorem frame2495 : portion store 2495 1 := (portion.one (i:=2495) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=113) piece2495_0_0
piece2495_0_113)) (by decide +kernel))
private theorem piece2496_0_0 : part store 2496 0 0 123 = true := by decide +kernel
private theorem piece2496_0_123 : rest store 2496 0 123 = true := by decide +kernel
private theorem frame2496 : portion store 2496 1 := (portion.one (i:=2496) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=123) piece2496_0_0
piece2496_0_123)) (by decide +kernel))
private theorem piece2497_0_0 : part store 2497 0 0 138 = true := by decide +kernel
private theorem piece2497_0_138 : part store 2497 0 138 139 = true := by decide +kernel
private theorem piece2497_0_277 : part store 2497 0 277 138 = true := by decide +kernel
private theorem piece2497_0_415 : rest store 2497 0 415 = true := by decide +kernel
private theorem frame2497 : portion store 2497 1 := (portion.one (i:=2497) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=138) piece2497_0_0
(rest.prepend (a:=138) (n:=139) piece2497_0_138
(rest.prepend (a:=277) (n:=138) piece2497_0_277
piece2497_0_415)))) (by decide +kernel))
private theorem frame2498 : portion store 2498 1 := (portion.one (i:=2498) (n:=1) (tailChecks.one (show rest store 2498 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2499 : portion store 2499 1 := (portion.one (i:=2499) (n:=1) (tailChecks.one (show rest store 2499 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2500 : portion store 2500 1 := (portion.one (i:=2500) (n:=1) (tailChecks.one (show rest store 2500 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2501_0_0 : part store 2501 0 0 144 = true := by decide +kernel
private theorem piece2501_0_144 : part store 2501 0 144 144 = true := by decide +kernel
private theorem piece2501_0_288 : rest store 2501 0 288 = true := by decide +kernel
private theorem frame2501 : portion store 2501 1 := (portion.one (i:=2501) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2501_0_0
(rest.prepend (a:=144) (n:=144) piece2501_0_144
piece2501_0_288))) (by decide +kernel))
private theorem piece2502_0_0 : part store 2502 0 0 141 = true := by decide +kernel
private theorem piece2502_0_141 : part store 2502 0 141 142 = true := by decide +kernel
private theorem piece2502_0_283 : part store 2502 0 283 141 = true := by decide +kernel
private theorem piece2502_0_424 : rest store 2502 0 424 = true := by decide +kernel
private theorem frame2502 : portion store 2502 1 := (portion.one (i:=2502) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2502_0_0
(rest.prepend (a:=141) (n:=142) piece2502_0_141
(rest.prepend (a:=283) (n:=141) piece2502_0_283
piece2502_0_424)))) (by decide +kernel))
private theorem piece2503_0_0 : part store 2503 0 0 131 = true := by decide +kernel
private theorem piece2503_0_131 : rest store 2503 0 131 = true := by decide +kernel
private theorem frame2503 : portion store 2503 1 := (portion.one (i:=2503) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=131) piece2503_0_0
piece2503_0_131)) (by decide +kernel))
private theorem frame2504 : portion store 2504 1 := (portion.one (i:=2504) (n:=1) (tailChecks.one (show rest store 2504 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2505_0_0 : part store 2505 0 0 144 = true := by decide +kernel
private theorem piece2505_0_144 : part store 2505 0 144 144 = true := by decide +kernel
private theorem piece2505_0_288 : rest store 2505 0 288 = true := by decide +kernel
private theorem frame2505 : portion store 2505 1 := (portion.one (i:=2505) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2505_0_0
(rest.prepend (a:=144) (n:=144) piece2505_0_144
piece2505_0_288))) (by decide +kernel))
private theorem piece2506_0_0 : part store 2506 0 0 141 = true := by decide +kernel
private theorem piece2506_0_141 : part store 2506 0 141 142 = true := by decide +kernel
private theorem piece2506_0_283 : part store 2506 0 283 141 = true := by decide +kernel
private theorem piece2506_0_424 : rest store 2506 0 424 = true := by decide +kernel
private theorem frame2506 : portion store 2506 1 := (portion.one (i:=2506) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2506_0_0
(rest.prepend (a:=141) (n:=142) piece2506_0_141
(rest.prepend (a:=283) (n:=141) piece2506_0_283
piece2506_0_424)))) (by decide +kernel))
private theorem piece2507_0_0 : part store 2507 0 0 131 = true := by decide +kernel
private theorem piece2507_0_131 : rest store 2507 0 131 = true := by decide +kernel
private theorem frame2507 : portion store 2507 1 := (portion.one (i:=2507) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=131) piece2507_0_0
piece2507_0_131)) (by decide +kernel))
private theorem frame2508 : portion store 2508 1 := (portion.one (i:=2508) (n:=1) (tailChecks.one (show rest store 2508 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2509 : portion store 2509 1 := (portion.one (i:=2509) (n:=1) (tailChecks.one (show rest store 2509 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2510 : portion store 2510 1 := (portion.one (i:=2510) (n:=1) (tailChecks.one (show rest store 2510 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2511 : portion store 2511 1 := (portion.one (i:=2511) (n:=1) (tailChecks.one (show rest store 2511 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2512 : portion store 2512 1 := (portion.one (i:=2512) (n:=1) (tailChecks.one (show rest store 2512 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2513 : portion store 2513 1 := (portion.one (i:=2513) (n:=1) (tailChecks.one (show rest store 2513 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2514 : portion store 2514 1 := (portion.one (i:=2514) (n:=1) (tailChecks.one (show rest store 2514 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2515 : portion store 2515 1 := (portion.one (i:=2515) (n:=1) (tailChecks.one (show rest store 2515 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2516 : portion store 2516 1 := (portion.one (i:=2516) (n:=1) (tailChecks.one (show rest store 2516 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2517 : portion store 2517 1 := (portion.one (i:=2517) (n:=1) (tailChecks.one (show rest store 2517 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2518 : portion store 2518 1 := (portion.one (i:=2518) (n:=1) (tailChecks.one (show rest store 2518 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2519 : portion store 2519 1 := (portion.one (i:=2519) (n:=1) (tailChecks.one (show rest store 2519 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2520 : portion store 2520 1 := (portion.one (i:=2520) (n:=1) (tailChecks.one (show rest store 2520 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2521 : portion store 2521 1 := (portion.one (i:=2521) (n:=1) (tailChecks.one (show rest store 2521 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2522 : portion store 2522 1 := (portion.one (i:=2522) (n:=1) (tailChecks.one (show rest store 2522 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2523 : portion store 2523 1 := (portion.one (i:=2523) (n:=1) (tailChecks.one (show rest store 2523 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2524 : portion store 2524 1 := (portion.one (i:=2524) (n:=1) (tailChecks.one (show rest store 2524 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2525_0_0 : part store 2525 0 0 85 = true := by decide +kernel
private theorem piece2525_0_85 : rest store 2525 0 85 = true := by decide +kernel
private theorem frame2525 : portion store 2525 1 := (portion.one (i:=2525) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece2525_0_0
piece2525_0_85)) (by decide +kernel))
private theorem frame2526 : portion store 2526 1 := (portion.one (i:=2526) (n:=1) (tailChecks.one (show rest store 2526 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2527 : portion store 2527 1 := (portion.one (i:=2527) (n:=1) (tailChecks.one (show rest store 2527 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2528_0_0 : part store 2528 0 0 140 = true := by decide +kernel
private theorem piece2528_0_140 : part store 2528 0 140 141 = true := by decide +kernel
private theorem piece2528_0_281 : rest store 2528 0 281 = true := by decide +kernel
private theorem frame2528 : portion store 2528 1 := (portion.one (i:=2528) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece2528_0_0
(rest.prepend (a:=140) (n:=141) piece2528_0_140
piece2528_0_281))) (by decide +kernel))
private theorem piece2529_0_0 : part store 2529 0 0 141 = true := by decide +kernel
private theorem piece2529_0_141 : part store 2529 0 141 142 = true := by decide +kernel
private theorem piece2529_0_283 : part store 2529 0 283 141 = true := by decide +kernel
private theorem piece2529_0_424 : rest store 2529 0 424 = true := by decide +kernel
private theorem frame2529 : portion store 2529 1 := (portion.one (i:=2529) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2529_0_0
(rest.prepend (a:=141) (n:=142) piece2529_0_141
(rest.prepend (a:=283) (n:=141) piece2529_0_283
piece2529_0_424)))) (by decide +kernel))
private theorem piece2530_0_0 : part store 2530 0 0 145 = true := by decide +kernel
private theorem piece2530_0_145 : rest store 2530 0 145 = true := by decide +kernel
private theorem frame2530 : portion store 2530 1 := (portion.one (i:=2530) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece2530_0_0
piece2530_0_145)) (by decide +kernel))
private theorem frame2531 : portion store 2531 1 := (portion.one (i:=2531) (n:=1) (tailChecks.one (show rest store 2531 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2532 : portion store 2532 1 := (portion.one (i:=2532) (n:=1) (tailChecks.one (show rest store 2532 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2533 : portion store 2533 1 := (portion.one (i:=2533) (n:=1) (tailChecks.one (show rest store 2533 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2534 : portion store 2534 1 := (portion.one (i:=2534) (n:=1) (tailChecks.one (show rest store 2534 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2535 : portion store 2535 1 := (portion.one (i:=2535) (n:=1) (tailChecks.one (show rest store 2535 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2536 : portion store 2536 1 := (portion.one (i:=2536) (n:=1) (tailChecks.one (show rest store 2536 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2537 : portion store 2537 1 := (portion.one (i:=2537) (n:=1) (tailChecks.one (show rest store 2537 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2538_0_0 : part store 2538 0 0 151 = true := by decide +kernel
private theorem piece2538_0_151 : rest store 2538 0 151 = true := by decide +kernel
private theorem frame2538 : portion store 2538 1 := (portion.one (i:=2538) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece2538_0_0
piece2538_0_151)) (by decide +kernel))
private theorem frame2539 : portion store 2539 1 := (portion.one (i:=2539) (n:=1) (tailChecks.one (show rest store 2539 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2540 : portion store 2540 1 := (portion.one (i:=2540) (n:=1) (tailChecks.one (show rest store 2540 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2541 : portion store 2541 1 := (portion.one (i:=2541) (n:=1) (tailChecks.one (show rest store 2541 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2542 : portion store 2542 1 := (portion.one (i:=2542) (n:=1) (tailChecks.one (show rest store 2542 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2543_0_0 : part store 2543 0 0 132 = true := by decide +kernel
private theorem piece2543_0_132 : part store 2543 0 132 132 = true := by decide +kernel
private theorem piece2543_0_264 : rest store 2543 0 264 = true := by decide +kernel
private theorem frame2543 : portion store 2543 1 := (portion.one (i:=2543) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece2543_0_0
(rest.prepend (a:=132) (n:=132) piece2543_0_132
piece2543_0_264))) (by decide +kernel))
private theorem frame2544 : portion store 2544 1 := (portion.one (i:=2544) (n:=1) (tailChecks.one (show rest store 2544 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2545 : portion store 2545 1 := (portion.one (i:=2545) (n:=1) (tailChecks.one (show rest store 2545 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2546 : portion store 2546 1 := (portion.one (i:=2546) (n:=1) (tailChecks.one (show rest store 2546 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2547_0_0 : part store 2547 0 0 140 = true := by decide +kernel
private theorem piece2547_0_140 : part store 2547 0 140 141 = true := by decide +kernel
private theorem piece2547_0_281 : rest store 2547 0 281 = true := by decide +kernel
private theorem frame2547 : portion store 2547 1 := (portion.one (i:=2547) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece2547_0_0
(rest.prepend (a:=140) (n:=141) piece2547_0_140
piece2547_0_281))) (by decide +kernel))
private theorem piece2548_0_0 : part store 2548 0 0 141 = true := by decide +kernel
private theorem piece2548_0_141 : part store 2548 0 141 142 = true := by decide +kernel
private theorem piece2548_0_283 : part store 2548 0 283 141 = true := by decide +kernel
private theorem piece2548_0_424 : rest store 2548 0 424 = true := by decide +kernel
private theorem frame2548 : portion store 2548 1 := (portion.one (i:=2548) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2548_0_0
(rest.prepend (a:=141) (n:=142) piece2548_0_141
(rest.prepend (a:=283) (n:=141) piece2548_0_283
piece2548_0_424)))) (by decide +kernel))
private theorem frame2549 : portion store 2549 1 := (portion.one (i:=2549) (n:=1) (tailChecks.one (show rest store 2549 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2550 : portion store 2550 1 := (portion.one (i:=2550) (n:=1) (tailChecks.one (show rest store 2550 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2551 : portion store 2551 1 := (portion.one (i:=2551) (n:=1) (tailChecks.one (show rest store 2551 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2552 : portion store 2552 1 := (portion.one (i:=2552) (n:=1) (tailChecks.one (show rest store 2552 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2553 : portion store 2553 1 := (portion.one (i:=2553) (n:=1) (tailChecks.one (show rest store 2553 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2554 : portion store 2554 1 := (portion.one (i:=2554) (n:=1) (tailChecks.one (show rest store 2554 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2555 : portion store 2555 1 := (portion.one (i:=2555) (n:=1) (tailChecks.one (show rest store 2555 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2556 : portion store 2556 1 := (portion.one (i:=2556) (n:=1) (tailChecks.one (show rest store 2556 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2557 : portion store 2557 1 := (portion.one (i:=2557) (n:=1) (tailChecks.one (show rest store 2557 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2558 : portion store 2558 1 := (portion.one (i:=2558) (n:=1) (tailChecks.one (show rest store 2558 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2559 : portion store 2559 1 := (portion.one (i:=2559) (n:=1) (tailChecks.one (show rest store 2559 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2560 : portion store 2560 1 := (portion.one (i:=2560) (n:=1) (tailChecks.one (show rest store 2560 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2561 : portion store 2561 1 := (portion.one (i:=2561) (n:=1) (tailChecks.one (show rest store 2561 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2562 : portion store 2562 1 := (portion.one (i:=2562) (n:=1) (tailChecks.one (show rest store 2562 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2563 : portion store 2563 1 := (portion.one (i:=2563) (n:=1) (tailChecks.one (show rest store 2563 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2564 : portion store 2564 1 := (portion.one (i:=2564) (n:=1) (tailChecks.one (show rest store 2564 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2565 : portion store 2565 1 := (portion.one (i:=2565) (n:=1) (tailChecks.one (show rest store 2565 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2566 : portion store 2566 1 := (portion.one (i:=2566) (n:=1) (tailChecks.one (show rest store 2566 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2567 : portion store 2567 1 := (portion.one (i:=2567) (n:=1) (tailChecks.one (show rest store 2567 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2568 : portion store 2568 1 := (portion.one (i:=2568) (n:=1) (tailChecks.one (show rest store 2568 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2569 : portion store 2569 1 := (portion.one (i:=2569) (n:=1) (tailChecks.one (show rest store 2569 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2570 : portion store 2570 1 := (portion.one (i:=2570) (n:=1) (tailChecks.one (show rest store 2570 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2571 : portion store 2571 1 := (portion.one (i:=2571) (n:=1) (tailChecks.one (show rest store 2571 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2572 : portion store 2572 1 := (portion.one (i:=2572) (n:=1) (tailChecks.one (show rest store 2572 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2573 : portion store 2573 1 := (portion.one (i:=2573) (n:=1) (tailChecks.one (show rest store 2573 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2574_0_0 : part store 2574 0 0 140 = true := by decide +kernel
private theorem piece2574_0_140 : part store 2574 0 140 140 = true := by decide +kernel
private theorem piece2574_0_280 : rest store 2574 0 280 = true := by decide +kernel
private theorem frame2574 : portion store 2574 1 := (portion.one (i:=2574) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece2574_0_0
(rest.prepend (a:=140) (n:=140) piece2574_0_140
piece2574_0_280))) (by decide +kernel))
private theorem piece2575_0_0 : part store 2575 0 0 138 = true := by decide +kernel
private theorem piece2575_0_138 : part store 2575 0 138 139 = true := by decide +kernel
private theorem piece2575_0_277 : part store 2575 0 277 138 = true := by decide +kernel
private theorem piece2575_0_415 : rest store 2575 0 415 = true := by decide +kernel
private theorem frame2575 : portion store 2575 1 := (portion.one (i:=2575) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=138) piece2575_0_0
(rest.prepend (a:=138) (n:=139) piece2575_0_138
(rest.prepend (a:=277) (n:=138) piece2575_0_277
piece2575_0_415)))) (by decide +kernel))
private theorem frame2576 : portion store 2576 1 := (portion.one (i:=2576) (n:=1) (tailChecks.one (show rest store 2576 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2577 : portion store 2577 1 := (portion.one (i:=2577) (n:=1) (tailChecks.one (show rest store 2577 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2578 : portion store 2578 1 := (portion.one (i:=2578) (n:=1) (tailChecks.one (show rest store 2578 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2579 : portion store 2579 1 := (portion.one (i:=2579) (n:=1) (tailChecks.one (show rest store 2579 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2580 : portion store 2580 1 := (portion.one (i:=2580) (n:=1) (tailChecks.one (show rest store 2580 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2581 : portion store 2581 1 := (portion.one (i:=2581) (n:=1) (tailChecks.one (show rest store 2581 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2582 : portion store 2582 1 := (portion.one (i:=2582) (n:=1) (tailChecks.one (show rest store 2582 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2583 : portion store 2583 1 := (portion.one (i:=2583) (n:=1) (tailChecks.one (show rest store 2583 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2584_0_0 : part store 2584 0 0 138 = true := by decide +kernel
private theorem piece2584_0_138 : part store 2584 0 138 139 = true := by decide +kernel
private theorem piece2584_0_277 : part store 2584 0 277 138 = true := by decide +kernel
private theorem piece2584_0_415 : rest store 2584 0 415 = true := by decide +kernel
private theorem frame2584 : portion store 2584 1 := (portion.one (i:=2584) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=138) piece2584_0_0
(rest.prepend (a:=138) (n:=139) piece2584_0_138
(rest.prepend (a:=277) (n:=138) piece2584_0_277
piece2584_0_415)))) (by decide +kernel))
private theorem piece2585_0_0 : part store 2585 0 0 145 = true := by decide +kernel
private theorem piece2585_0_145 : rest store 2585 0 145 = true := by decide +kernel
private theorem frame2585 : portion store 2585 1 := (portion.one (i:=2585) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece2585_0_0
piece2585_0_145)) (by decide +kernel))
private theorem piece2586_0_0 : part store 2586 0 0 151 = true := by decide +kernel
private theorem piece2586_0_151 : rest store 2586 0 151 = true := by decide +kernel
private theorem frame2586 : portion store 2586 1 := (portion.one (i:=2586) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece2586_0_0
piece2586_0_151)) (by decide +kernel))
private theorem frame2587 : portion store 2587 1 := (portion.one (i:=2587) (n:=1) (tailChecks.one (show rest store 2587 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2588 : portion store 2588 1 := (portion.one (i:=2588) (n:=1) (tailChecks.one (show rest store 2588 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2589 : portion store 2589 1 := (portion.one (i:=2589) (n:=1) (tailChecks.one (show rest store 2589 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2590 : portion store 2590 1 := (portion.one (i:=2590) (n:=1) (tailChecks.one (show rest store 2590 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2591_0_0 : part store 2591 0 0 148 = true := by decide +kernel
private theorem piece2591_0_148 : rest store 2591 0 148 = true := by decide +kernel
private theorem frame2591 : portion store 2591 1 := (portion.one (i:=2591) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=148) piece2591_0_0
piece2591_0_148)) (by decide +kernel))
private theorem piece2592_0_0 : part store 2592 0 0 134 = true := by decide +kernel
private theorem piece2592_0_134 : part store 2592 0 134 134 = true := by decide +kernel
private theorem piece2592_0_268 : part store 2592 0 268 134 = true := by decide +kernel
private theorem piece2592_0_402 : rest store 2592 0 402 = true := by decide +kernel
private theorem frame2592 : portion store 2592 1 := (portion.one (i:=2592) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=134) piece2592_0_0
(rest.prepend (a:=134) (n:=134) piece2592_0_134
(rest.prepend (a:=268) (n:=134) piece2592_0_268
piece2592_0_402)))) (by decide +kernel))
private theorem piece2593_0_0 : part store 2593 0 0 106 = true := by decide +kernel
private theorem piece2593_0_106 : rest store 2593 0 106 = true := by decide +kernel
private theorem frame2593 : portion store 2593 1 := (portion.one (i:=2593) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=106) piece2593_0_0
piece2593_0_106)) (by decide +kernel))
private theorem piece2594_0_0 : part store 2594 0 0 132 = true := by decide +kernel
private theorem piece2594_0_132 : part store 2594 0 132 132 = true := by decide +kernel
private theorem piece2594_0_264 : rest store 2594 0 264 = true := by decide +kernel
private theorem frame2594 : portion store 2594 1 := (portion.one (i:=2594) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece2594_0_0
(rest.prepend (a:=132) (n:=132) piece2594_0_132
piece2594_0_264))) (by decide +kernel))
private theorem piece2595_0_0 : part store 2595 0 0 141 = true := by decide +kernel
private theorem piece2595_0_141 : part store 2595 0 141 142 = true := by decide +kernel
private theorem piece2595_0_283 : part store 2595 0 283 141 = true := by decide +kernel
private theorem piece2595_0_424 : rest store 2595 0 424 = true := by decide +kernel
private theorem frame2595 : portion store 2595 1 := (portion.one (i:=2595) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2595_0_0
(rest.prepend (a:=141) (n:=142) piece2595_0_141
(rest.prepend (a:=283) (n:=141) piece2595_0_283
piece2595_0_424)))) (by decide +kernel))
private theorem piece2596_0_0 : part store 2596 0 0 151 = true := by decide +kernel
private theorem piece2596_0_151 : rest store 2596 0 151 = true := by decide +kernel
private theorem frame2596 : portion store 2596 1 := (portion.one (i:=2596) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece2596_0_0
piece2596_0_151)) (by decide +kernel))
private theorem frame2597 : portion store 2597 1 := (portion.one (i:=2597) (n:=1) (tailChecks.one (show rest store 2597 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2598 : portion store 2598 1 := (portion.one (i:=2598) (n:=1) (tailChecks.one (show rest store 2598 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2599 : portion store 2599 1 := (portion.one (i:=2599) (n:=1) (tailChecks.one (show rest store 2599 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2600 : portion store 2600 1 := (portion.one (i:=2600) (n:=1) (tailChecks.one (show rest store 2600 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2601 : portion store 2601 1 := (portion.one (i:=2601) (n:=1) (tailChecks.one (show rest store 2601 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2602 : portion store 2602 1 := (portion.one (i:=2602) (n:=1) (tailChecks.one (show rest store 2602 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2603_0_0 : part store 2603 0 0 132 = true := by decide +kernel
private theorem piece2603_0_132 : part store 2603 0 132 132 = true := by decide +kernel
private theorem piece2603_0_264 : rest store 2603 0 264 = true := by decide +kernel
private theorem frame2603 : portion store 2603 1 := (portion.one (i:=2603) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece2603_0_0
(rest.prepend (a:=132) (n:=132) piece2603_0_132
piece2603_0_264))) (by decide +kernel))
private theorem piece2604_0_0 : part store 2604 0 0 141 = true := by decide +kernel
private theorem piece2604_0_141 : part store 2604 0 141 142 = true := by decide +kernel
private theorem piece2604_0_283 : part store 2604 0 283 141 = true := by decide +kernel
private theorem piece2604_0_424 : rest store 2604 0 424 = true := by decide +kernel
private theorem frame2604 : portion store 2604 1 := (portion.one (i:=2604) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2604_0_0
(rest.prepend (a:=141) (n:=142) piece2604_0_141
(rest.prepend (a:=283) (n:=141) piece2604_0_283
piece2604_0_424)))) (by decide +kernel))
private theorem frame2605 : portion store 2605 1 := (portion.one (i:=2605) (n:=1) (tailChecks.one (show rest store 2605 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2606 : portion store 2606 1 := (portion.one (i:=2606) (n:=1) (tailChecks.one (show rest store 2606 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2607 : portion store 2607 1 := (portion.one (i:=2607) (n:=1) (tailChecks.one (show rest store 2607 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2608 : portion store 2608 1 := (portion.one (i:=2608) (n:=1) (tailChecks.one (show rest store 2608 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2609 : portion store 2609 1 := (portion.one (i:=2609) (n:=1) (tailChecks.one (show rest store 2609 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2610 : portion store 2610 1 := (portion.one (i:=2610) (n:=1) (tailChecks.one (show rest store 2610 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2611 : portion store 2611 1 := (portion.one (i:=2611) (n:=1) (tailChecks.one (show rest store 2611 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2612_0_0 : part store 2612 0 0 149 = true := by decide +kernel
private theorem piece2612_0_149 : rest store 2612 0 149 = true := by decide +kernel
private theorem frame2612 : portion store 2612 1 := (portion.one (i:=2612) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=149) piece2612_0_0
piece2612_0_149)) (by decide +kernel))
private theorem piece2613_0_0 : part store 2613 0 0 138 = true := by decide +kernel
private theorem piece2613_0_138 : part store 2613 0 138 139 = true := by decide +kernel
private theorem piece2613_0_277 : part store 2613 0 277 138 = true := by decide +kernel
private theorem piece2613_0_415 : rest store 2613 0 415 = true := by decide +kernel
private theorem frame2613 : portion store 2613 1 := (portion.one (i:=2613) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=138) piece2613_0_0
(rest.prepend (a:=138) (n:=139) piece2613_0_138
(rest.prepend (a:=277) (n:=138) piece2613_0_277
piece2613_0_415)))) (by decide +kernel))
private theorem frame2614 : portion store 2614 1 := (portion.one (i:=2614) (n:=1) (tailChecks.one (show rest store 2614 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2615 : portion store 2615 1 := (portion.one (i:=2615) (n:=1) (tailChecks.one (show rest store 2615 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2616 : portion store 2616 1 := (portion.one (i:=2616) (n:=1) (tailChecks.one (show rest store 2616 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2617 : portion store 2617 1 := (portion.one (i:=2617) (n:=1) (tailChecks.one (show rest store 2617 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2618 : portion store 2618 1 := (portion.one (i:=2618) (n:=1) (tailChecks.one (show rest store 2618 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2619 : portion store 2619 1 := (portion.one (i:=2619) (n:=1) (tailChecks.one (show rest store 2619 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2620 : portion store 2620 1 := (portion.one (i:=2620) (n:=1) (tailChecks.one (show rest store 2620 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2621 : portion store 2621 1 := (portion.one (i:=2621) (n:=1) (tailChecks.one (show rest store 2621 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2622 : portion store 2622 1 := (portion.one (i:=2622) (n:=1) (tailChecks.one (show rest store 2622 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2623_0_0 : part store 2623 0 0 144 = true := by decide +kernel
private theorem piece2623_0_144 : part store 2623 0 144 144 = true := by decide +kernel
private theorem piece2623_0_288 : rest store 2623 0 288 = true := by decide +kernel
private theorem frame2623 : portion store 2623 1 := (portion.one (i:=2623) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2623_0_0
(rest.prepend (a:=144) (n:=144) piece2623_0_144
piece2623_0_288))) (by decide +kernel))
private theorem piece2624_0_0 : part store 2624 0 0 141 = true := by decide +kernel
private theorem piece2624_0_141 : part store 2624 0 141 142 = true := by decide +kernel
private theorem piece2624_0_283 : part store 2624 0 283 141 = true := by decide +kernel
private theorem piece2624_0_424 : rest store 2624 0 424 = true := by decide +kernel
private theorem frame2624 : portion store 2624 1 := (portion.one (i:=2624) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2624_0_0
(rest.prepend (a:=141) (n:=142) piece2624_0_141
(rest.prepend (a:=283) (n:=141) piece2624_0_283
piece2624_0_424)))) (by decide +kernel))
private theorem piece2625_0_0 : part store 2625 0 0 131 = true := by decide +kernel
private theorem piece2625_0_131 : rest store 2625 0 131 = true := by decide +kernel
private theorem frame2625 : portion store 2625 1 := (portion.one (i:=2625) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=131) piece2625_0_0
piece2625_0_131)) (by decide +kernel))
private theorem frame2626 : portion store 2626 1 := (portion.one (i:=2626) (n:=1) (tailChecks.one (show rest store 2626 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2627_0_0 : part store 2627 0 0 144 = true := by decide +kernel
private theorem piece2627_0_144 : part store 2627 0 144 144 = true := by decide +kernel
private theorem piece2627_0_288 : rest store 2627 0 288 = true := by decide +kernel
private theorem frame2627 : portion store 2627 1 := (portion.one (i:=2627) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=144) piece2627_0_0
(rest.prepend (a:=144) (n:=144) piece2627_0_144
piece2627_0_288))) (by decide +kernel))
private theorem piece2628_0_0 : part store 2628 0 0 151 = true := by decide +kernel
private theorem piece2628_0_151 : rest store 2628 0 151 = true := by decide +kernel
private theorem frame2628 : portion store 2628 1 := (portion.one (i:=2628) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=151) piece2628_0_0
piece2628_0_151)) (by decide +kernel))
private theorem frame2629 : portion store 2629 1 := (portion.one (i:=2629) (n:=1) (tailChecks.one (show rest store 2629 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2630 : portion store 2630 1 := (portion.one (i:=2630) (n:=1) (tailChecks.one (show rest store 2630 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2631 : portion store 2631 1 := (portion.one (i:=2631) (n:=1) (tailChecks.one (show rest store 2631 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2632 : portion store 2632 1 := (portion.one (i:=2632) (n:=1) (tailChecks.one (show rest store 2632 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2633 : portion store 2633 1 := (portion.one (i:=2633) (n:=1) (tailChecks.one (show rest store 2633 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2634 : portion store 2634 1 := (portion.one (i:=2634) (n:=1) (tailChecks.one (show rest store 2634 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2635 : portion store 2635 1 := (portion.one (i:=2635) (n:=1) (tailChecks.one (show rest store 2635 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2636_0_0 : part store 2636 0 0 154 = true := by decide +kernel
private theorem piece2636_0_154 : part store 2636 0 154 154 = true := by decide +kernel
private theorem piece2636_0_308 : part store 2636 0 308 154 = true := by decide +kernel
private theorem piece2636_0_462 : part store 2636 0 462 154 = true := by decide +kernel
private theorem piece2636_0_616 : part store 2636 0 616 154 = true := by decide +kernel
private theorem piece2636_0_770 : rest store 2636 0 770 = true := by decide +kernel
private theorem frame2636 : portion store 2636 1 := (portion.one (i:=2636) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece2636_0_0
(rest.prepend (a:=154) (n:=154) piece2636_0_154
(rest.prepend (a:=308) (n:=154) piece2636_0_308
(rest.prepend (a:=462) (n:=154) piece2636_0_462
(rest.prepend (a:=616) (n:=154) piece2636_0_616
piece2636_0_770)))))) (by decide +kernel))
theorem part27 : portion store 2439 198 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2439
(portion.join
frame2440
frame2441))
(portion.join
frame2442
(portion.join
frame2443
frame2444)))
(portion.join
(portion.join
frame2445
(portion.join
frame2446
frame2447))
(portion.join
frame2448
(portion.join
frame2449
frame2450))))
(portion.join
(portion.join
(portion.join
frame2451
(portion.join
frame2452
frame2453))
(portion.join
frame2454
(portion.join
frame2455
frame2456)))
(portion.join
(portion.join
frame2457
(portion.join
frame2458
frame2459))
(portion.join
frame2460
(portion.join
frame2461
frame2462)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2463
(portion.join
frame2464
frame2465))
(portion.join
frame2466
(portion.join
frame2467
frame2468)))
(portion.join
(portion.join
frame2469
(portion.join
frame2470
frame2471))
(portion.join
frame2472
(portion.join
frame2473
frame2474))))
(portion.join
(portion.join
(portion.join
frame2475
(portion.join
frame2476
frame2477))
(portion.join
frame2478
(portion.join
frame2479
frame2480)))
(portion.join
(portion.join
frame2481
(portion.join
frame2482
frame2483))
(portion.join
(portion.join
frame2484
frame2485)
(portion.join
frame2486
frame2487))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2488
(portion.join
frame2489
frame2490))
(portion.join
frame2491
(portion.join
frame2492
frame2493)))
(portion.join
(portion.join
frame2494
(portion.join
frame2495
frame2496))
(portion.join
frame2497
(portion.join
frame2498
frame2499))))
(portion.join
(portion.join
(portion.join
frame2500
(portion.join
frame2501
frame2502))
(portion.join
frame2503
(portion.join
frame2504
frame2505)))
(portion.join
(portion.join
frame2506
(portion.join
frame2507
frame2508))
(portion.join
(portion.join
frame2509
frame2510)
(portion.join
frame2511
frame2512)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2513
(portion.join
frame2514
frame2515))
(portion.join
frame2516
(portion.join
frame2517
frame2518)))
(portion.join
(portion.join
frame2519
(portion.join
frame2520
frame2521))
(portion.join
frame2522
(portion.join
frame2523
frame2524))))
(portion.join
(portion.join
(portion.join
frame2525
(portion.join
frame2526
frame2527))
(portion.join
frame2528
(portion.join
frame2529
frame2530)))
(portion.join
(portion.join
frame2531
(portion.join
frame2532
frame2533))
(portion.join
(portion.join
frame2534
frame2535)
(portion.join
frame2536
frame2537)))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2538
(portion.join
frame2539
frame2540))
(portion.join
frame2541
(portion.join
frame2542
frame2543)))
(portion.join
(portion.join
frame2544
(portion.join
frame2545
frame2546))
(portion.join
frame2547
(portion.join
frame2548
frame2549))))
(portion.join
(portion.join
(portion.join
frame2550
(portion.join
frame2551
frame2552))
(portion.join
frame2553
(portion.join
frame2554
frame2555)))
(portion.join
(portion.join
frame2556
(portion.join
frame2557
frame2558))
(portion.join
frame2559
(portion.join
frame2560
frame2561)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2562
(portion.join
frame2563
frame2564))
(portion.join
frame2565
(portion.join
frame2566
frame2567)))
(portion.join
(portion.join
frame2568
(portion.join
frame2569
frame2570))
(portion.join
frame2571
(portion.join
frame2572
frame2573))))
(portion.join
(portion.join
(portion.join
frame2574
(portion.join
frame2575
frame2576))
(portion.join
frame2577
(portion.join
frame2578
frame2579)))
(portion.join
(portion.join
frame2580
(portion.join
frame2581
frame2582))
(portion.join
(portion.join
frame2583
frame2584)
(portion.join
frame2585
frame2586))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2587
(portion.join
frame2588
frame2589))
(portion.join
frame2590
(portion.join
frame2591
frame2592)))
(portion.join
(portion.join
frame2593
(portion.join
frame2594
frame2595))
(portion.join
frame2596
(portion.join
frame2597
frame2598))))
(portion.join
(portion.join
(portion.join
frame2599
(portion.join
frame2600
frame2601))
(portion.join
frame2602
(portion.join
frame2603
frame2604)))
(portion.join
(portion.join
frame2605
(portion.join
frame2606
frame2607))
(portion.join
(portion.join
frame2608
frame2609)
(portion.join
frame2610
frame2611)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2612
(portion.join
frame2613
frame2614))
(portion.join
frame2615
(portion.join
frame2616
frame2617)))
(portion.join
(portion.join
frame2618
(portion.join
frame2619
frame2620))
(portion.join
frame2621
(portion.join
frame2622
frame2623))))
(portion.join
(portion.join
(portion.join
frame2624
(portion.join
frame2625
frame2626))
(portion.join
frame2627
(portion.join
frame2628
frame2629)))
(portion.join
(portion.join
frame2630
(portion.join
frame2631
frame2632))
(portion.join
(portion.join
frame2633
frame2634)
(portion.join
frame2635
frame2636))))))))
end SquareFreeLists.QueryBatch
