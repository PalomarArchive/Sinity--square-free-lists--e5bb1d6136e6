module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece393_0_0 : rest store 393 0 0 = true := by decide +kernel
private theorem piece393_1_0 : rest store 393 1 0 = true := by decide +kernel
private theorem piece393_2_0 : rest store 393 2 0 = true := by decide +kernel
private theorem frame393 : portion store 393 1 := (portion.one (i:=393) (n:=3) (tailChecks.join
(tailChecks.one piece393_0_0)
(tailChecks.join
(tailChecks.one piece393_1_0)
(tailChecks.one piece393_2_0))) (by decide +kernel))
private theorem piece394_0_0 : rest store 394 0 0 = true := by decide +kernel
private theorem piece394_1_0 : rest store 394 1 0 = true := by decide +kernel
private theorem piece394_2_0 : rest store 394 2 0 = true := by decide +kernel
private theorem frame394 : portion store 394 1 := (portion.one (i:=394) (n:=3) (tailChecks.join
(tailChecks.one piece394_0_0)
(tailChecks.join
(tailChecks.one piece394_1_0)
(tailChecks.one piece394_2_0))) (by decide +kernel))
private theorem piece395_0_0 : rest store 395 0 0 = true := by decide +kernel
private theorem piece395_1_0 : rest store 395 1 0 = true := by decide +kernel
private theorem piece395_2_0 : rest store 395 2 0 = true := by decide +kernel
private theorem frame395 : portion store 395 1 := (portion.one (i:=395) (n:=3) (tailChecks.join
(tailChecks.one piece395_0_0)
(tailChecks.join
(tailChecks.one piece395_1_0)
(tailChecks.one piece395_2_0))) (by decide +kernel))
private theorem piece396_0_0 : rest store 396 0 0 = true := by decide +kernel
private theorem piece396_1_0 : rest store 396 1 0 = true := by decide +kernel
private theorem frame396 : portion store 396 1 := (portion.one (i:=396) (n:=2) (tailChecks.join
(tailChecks.one piece396_0_0)
(tailChecks.one piece396_1_0)) (by decide +kernel))
private theorem piece397_0_0 : rest store 397 0 0 = true := by decide +kernel
private theorem piece397_1_0 : rest store 397 1 0 = true := by decide +kernel
private theorem frame397 : portion store 397 1 := (portion.one (i:=397) (n:=2) (tailChecks.join
(tailChecks.one piece397_0_0)
(tailChecks.one piece397_1_0)) (by decide +kernel))
private theorem piece398_0_0 : rest store 398 0 0 = true := by decide +kernel
private theorem piece398_1_0 : rest store 398 1 0 = true := by decide +kernel
private theorem frame398 : portion store 398 1 := (portion.one (i:=398) (n:=2) (tailChecks.join
(tailChecks.one piece398_0_0)
(tailChecks.one piece398_1_0)) (by decide +kernel))
private theorem frame399 : portion store 399 1 := (portion.one (i:=399) (n:=1) (tailChecks.one (show rest store 399 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame400 : portion store 400 1 := (portion.one (i:=400) (n:=1) (tailChecks.one (show rest store 400 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame401 : portion store 401 1 := (portion.one (i:=401) (n:=1) (tailChecks.one (show rest store 401 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame402 : portion store 402 1 := (portion.one (i:=402) (n:=1) (tailChecks.one (show rest store 402 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame403 : portion store 403 1 := (portion.one (i:=403) (n:=1) (tailChecks.one (show rest store 403 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece404_0_0 : rest store 404 0 0 = true := by decide +kernel
private theorem piece404_1_0 : rest store 404 1 0 = true := by decide +kernel
private theorem frame404 : portion store 404 1 := (portion.one (i:=404) (n:=2) (tailChecks.join
(tailChecks.one piece404_0_0)
(tailChecks.one piece404_1_0)) (by decide +kernel))
private theorem piece405_0_0 : rest store 405 0 0 = true := by decide +kernel
private theorem piece405_1_0 : rest store 405 1 0 = true := by decide +kernel
private theorem frame405 : portion store 405 1 := (portion.one (i:=405) (n:=2) (tailChecks.join
(tailChecks.one piece405_0_0)
(tailChecks.one piece405_1_0)) (by decide +kernel))
private theorem piece406_0_0 : rest store 406 0 0 = true := by decide +kernel
private theorem piece406_1_0 : rest store 406 1 0 = true := by decide +kernel
private theorem frame406 : portion store 406 1 := (portion.one (i:=406) (n:=2) (tailChecks.join
(tailChecks.one piece406_0_0)
(tailChecks.one piece406_1_0)) (by decide +kernel))
private theorem piece407_0_0 : rest store 407 0 0 = true := by decide +kernel
private theorem piece407_1_0 : rest store 407 1 0 = true := by decide +kernel
private theorem frame407 : portion store 407 1 := (portion.one (i:=407) (n:=2) (tailChecks.join
(tailChecks.one piece407_0_0)
(tailChecks.one piece407_1_0)) (by decide +kernel))
private theorem piece408_0_0 : rest store 408 0 0 = true := by decide +kernel
private theorem piece408_1_0 : rest store 408 1 0 = true := by decide +kernel
private theorem frame408 : portion store 408 1 := (portion.one (i:=408) (n:=2) (tailChecks.join
(tailChecks.one piece408_0_0)
(tailChecks.one piece408_1_0)) (by decide +kernel))
private theorem piece409_0_0 : rest store 409 0 0 = true := by decide +kernel
private theorem piece409_1_0 : rest store 409 1 0 = true := by decide +kernel
private theorem frame409 : portion store 409 1 := (portion.one (i:=409) (n:=2) (tailChecks.join
(tailChecks.one piece409_0_0)
(tailChecks.one piece409_1_0)) (by decide +kernel))
private theorem piece410_0_0 : rest store 410 0 0 = true := by decide +kernel
private theorem piece410_1_0 : rest store 410 1 0 = true := by decide +kernel
private theorem frame410 : portion store 410 1 := (portion.one (i:=410) (n:=2) (tailChecks.join
(tailChecks.one piece410_0_0)
(tailChecks.one piece410_1_0)) (by decide +kernel))
private theorem frame411 : portion store 411 1 := (portion.one (i:=411) (n:=1) (tailChecks.one (show rest store 411 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame412 : portion store 412 1 := (portion.one (i:=412) (n:=1) (tailChecks.one (show rest store 412 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame413 : portion store 413 1 := (portion.one (i:=413) (n:=1) (tailChecks.one (show rest store 413 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame414 : portion store 414 1 := (portion.one (i:=414) (n:=1) (tailChecks.one (show rest store 414 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame415 : portion store 415 1 := (portion.one (i:=415) (n:=1) (tailChecks.one (show rest store 415 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame416 : portion store 416 1 := (portion.one (i:=416) (n:=1) (tailChecks.one (show rest store 416 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame417 : portion store 417 1 := (portion.one (i:=417) (n:=1) (tailChecks.one (show rest store 417 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame418 : portion store 418 1 := (portion.one (i:=418) (n:=1) (tailChecks.one (show rest store 418 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame419 : portion store 419 1 := (portion.one (i:=419) (n:=1) (tailChecks.one (show rest store 419 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame420 : portion store 420 1 := (portion.one (i:=420) (n:=1) (tailChecks.one (show rest store 420 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame421 : portion store 421 1 := (portion.one (i:=421) (n:=1) (tailChecks.one (show rest store 421 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame422 : portion store 422 1 := (portion.one (i:=422) (n:=1) (tailChecks.one (show rest store 422 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame423 : portion store 423 1 := (portion.one (i:=423) (n:=1) (tailChecks.one (show rest store 423 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame424 : portion store 424 1 := (portion.one (i:=424) (n:=1) (tailChecks.one (show rest store 424 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame425 : portion store 425 1 := (portion.one (i:=425) (n:=1) (tailChecks.one (show rest store 425 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame426 : portion store 426 1 := (portion.one (i:=426) (n:=1) (tailChecks.one (show rest store 426 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame427 : portion store 427 1 := (portion.one (i:=427) (n:=1) (tailChecks.one (show rest store 427 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame428 : portion store 428 1 := (portion.one (i:=428) (n:=1) (tailChecks.one (show rest store 428 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame429 : portion store 429 1 := (portion.one (i:=429) (n:=1) (tailChecks.one (show rest store 429 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame430 : portion store 430 1 := (portion.one (i:=430) (n:=1) (tailChecks.one (show rest store 430 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame431 : portion store 431 1 := (portion.one (i:=431) (n:=1) (tailChecks.one (show rest store 431 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame432 : portion store 432 1 := (portion.one (i:=432) (n:=1) (tailChecks.one (show rest store 432 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame433 : portion store 433 1 := (portion.one (i:=433) (n:=1) (tailChecks.one (show rest store 433 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame434 : portion store 434 1 := (portion.one (i:=434) (n:=1) (tailChecks.one (show rest store 434 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame435 : portion store 435 1 := (portion.one (i:=435) (n:=1) (tailChecks.one (show rest store 435 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame436 : portion store 436 1 := (portion.one (i:=436) (n:=1) (tailChecks.one (show rest store 436 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame437 : portion store 437 1 := (portion.one (i:=437) (n:=1) (tailChecks.one (show rest store 437 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame438 : portion store 438 1 := (portion.one (i:=438) (n:=1) (tailChecks.one (show rest store 438 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame439 : portion store 439 1 := (portion.one (i:=439) (n:=1) (tailChecks.one (show rest store 439 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame440 : portion store 440 1 := (portion.one (i:=440) (n:=1) (tailChecks.one (show rest store 440 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame441 : portion store 441 1 := (portion.one (i:=441) (n:=1) (tailChecks.one (show rest store 441 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame442 : portion store 442 1 := (portion.one (i:=442) (n:=1) (tailChecks.one (show rest store 442 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame443 : portion store 443 1 := (portion.one (i:=443) (n:=1) (tailChecks.one (show rest store 443 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame444 : portion store 444 1 := (portion.one (i:=444) (n:=1) (tailChecks.one (show rest store 444 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame445 : portion store 445 1 := (portion.one (i:=445) (n:=1) (tailChecks.one (show rest store 445 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame446 : portion store 446 1 := (portion.one (i:=446) (n:=1) (tailChecks.one (show rest store 446 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame447 : portion store 447 1 := (portion.one (i:=447) (n:=1) (tailChecks.one (show rest store 447 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame448 : portion store 448 1 := (portion.one (i:=448) (n:=1) (tailChecks.one (show rest store 448 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame449 : portion store 449 1 := (portion.one (i:=449) (n:=1) (tailChecks.one (show rest store 449 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame450 : portion store 450 1 := (portion.one (i:=450) (n:=1) (tailChecks.one (show rest store 450 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame451 : portion store 451 1 := (portion.one (i:=451) (n:=1) (tailChecks.one (show rest store 451 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame452 : portion store 452 1 := (portion.one (i:=452) (n:=1) (tailChecks.one (show rest store 452 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame453 : portion store 453 1 := (portion.one (i:=453) (n:=1) (tailChecks.one (show rest store 453 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame454 : portion store 454 1 := (portion.one (i:=454) (n:=1) (tailChecks.one (show rest store 454 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame455 : portion store 455 1 := (portion.one (i:=455) (n:=1) (tailChecks.one (show rest store 455 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame456 : portion store 456 1 := (portion.one (i:=456) (n:=1) (tailChecks.one (show rest store 456 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame457 : portion store 457 1 := (portion.one (i:=457) (n:=1) (tailChecks.one (show rest store 457 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame458 : portion store 458 1 := (portion.one (i:=458) (n:=1) (tailChecks.one (show rest store 458 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame459 : portion store 459 1 := (portion.one (i:=459) (n:=1) (tailChecks.one (show rest store 459 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame460 : portion store 460 1 := (portion.one (i:=460) (n:=1) (tailChecks.one (show rest store 460 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame461 : portion store 461 1 := (portion.one (i:=461) (n:=1) (tailChecks.one (show rest store 461 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame462 : portion store 462 1 := (portion.one (i:=462) (n:=1) (tailChecks.one (show rest store 462 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame463 : portion store 463 1 := (portion.one (i:=463) (n:=1) (tailChecks.one (show rest store 463 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame464 : portion store 464 1 := (portion.one (i:=464) (n:=1) (tailChecks.one (show rest store 464 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame465 : portion store 465 1 := (portion.one (i:=465) (n:=1) (tailChecks.one (show rest store 465 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame466 : portion store 466 1 := (portion.one (i:=466) (n:=1) (tailChecks.one (show rest store 466 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame467 : portion store 467 1 := (portion.one (i:=467) (n:=1) (tailChecks.one (show rest store 467 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame468 : portion store 468 1 := (portion.one (i:=468) (n:=1) (tailChecks.one (show rest store 468 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame469 : portion store 469 1 := (portion.one (i:=469) (n:=1) (tailChecks.one (show rest store 469 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame470 : portion store 470 1 := (portion.one (i:=470) (n:=1) (tailChecks.one (show rest store 470 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame471 : portion store 471 1 := (portion.one (i:=471) (n:=1) (tailChecks.one (show rest store 471 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame472 : portion store 472 1 := (portion.one (i:=472) (n:=1) (tailChecks.one (show rest store 472 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame473 : portion store 473 1 := (portion.one (i:=473) (n:=1) (tailChecks.one (show rest store 473 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame474 : portion store 474 1 := (portion.one (i:=474) (n:=1) (tailChecks.one (show rest store 474 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame475 : portion store 475 1 := (portion.one (i:=475) (n:=1) (tailChecks.one (show rest store 475 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame476 : portion store 476 1 := (portion.one (i:=476) (n:=1) (tailChecks.one (show rest store 476 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame477 : portion store 477 1 := (portion.one (i:=477) (n:=1) (tailChecks.one (show rest store 477 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame478 : portion store 478 1 := (portion.one (i:=478) (n:=1) (tailChecks.one (show rest store 478 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame479 : portion store 479 1 := (portion.one (i:=479) (n:=1) (tailChecks.one (show rest store 479 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame480 : portion store 480 1 := (portion.one (i:=480) (n:=1) (tailChecks.one (show rest store 480 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame481 : portion store 481 1 := (portion.one (i:=481) (n:=1) (tailChecks.one (show rest store 481 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame482 : portion store 482 1 := (portion.one (i:=482) (n:=1) (tailChecks.one (show rest store 482 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame483 : portion store 483 1 := (portion.one (i:=483) (n:=1) (tailChecks.one (show rest store 483 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame484 : portion store 484 1 := (portion.one (i:=484) (n:=1) (tailChecks.one (show rest store 484 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame485 : portion store 485 1 := (portion.one (i:=485) (n:=1) (tailChecks.one (show rest store 485 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame486 : portion store 486 1 := (portion.one (i:=486) (n:=1) (tailChecks.one (show rest store 486 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame487 : portion store 487 1 := (portion.one (i:=487) (n:=1) (tailChecks.one (show rest store 487 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame488 : portion store 488 1 := (portion.one (i:=488) (n:=1) (tailChecks.one (show rest store 488 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame489 : portion store 489 1 := (portion.one (i:=489) (n:=1) (tailChecks.one (show rest store 489 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame490 : portion store 490 1 := (portion.one (i:=490) (n:=1) (tailChecks.one (show rest store 490 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece491_0_0 : rest store 491 0 0 = true := by decide +kernel
private theorem piece491_1_0 : rest store 491 1 0 = true := by decide +kernel
private theorem piece491_2_0 : rest store 491 2 0 = true := by decide +kernel
private theorem frame491 : portion store 491 1 := (portion.one (i:=491) (n:=3) (tailChecks.join
(tailChecks.one piece491_0_0)
(tailChecks.join
(tailChecks.one piece491_1_0)
(tailChecks.one piece491_2_0))) (by decide +kernel))
private theorem piece492_0_0 : rest store 492 0 0 = true := by decide +kernel
private theorem piece492_1_0 : rest store 492 1 0 = true := by decide +kernel
private theorem piece492_2_0 : rest store 492 2 0 = true := by decide +kernel
private theorem frame492 : portion store 492 1 := (portion.one (i:=492) (n:=3) (tailChecks.join
(tailChecks.one piece492_0_0)
(tailChecks.join
(tailChecks.one piece492_1_0)
(tailChecks.one piece492_2_0))) (by decide +kernel))
private theorem frame493 : portion store 493 1 := (portion.one (i:=493) (n:=1) (tailChecks.one (show rest store 493 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame494 : portion store 494 1 := (portion.one (i:=494) (n:=1) (tailChecks.one (show rest store 494 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame495 : portion store 495 1 := (portion.one (i:=495) (n:=1) (tailChecks.one (show rest store 495 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece496_0_0 : rest store 496 0 0 = true := by decide +kernel
private theorem piece496_1_0 : rest store 496 1 0 = true := by decide +kernel
private theorem frame496 : portion store 496 1 := (portion.one (i:=496) (n:=2) (tailChecks.join
(tailChecks.one piece496_0_0)
(tailChecks.one piece496_1_0)) (by decide +kernel))
private theorem piece497_0_0 : rest store 497 0 0 = true := by decide +kernel
private theorem piece497_1_0 : rest store 497 1 0 = true := by decide +kernel
private theorem frame497 : portion store 497 1 := (portion.one (i:=497) (n:=2) (tailChecks.join
(tailChecks.one piece497_0_0)
(tailChecks.one piece497_1_0)) (by decide +kernel))
private theorem frame498 : portion store 498 1 := (portion.one (i:=498) (n:=1) (tailChecks.one (show rest store 498 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame499 : portion store 499 1 := (portion.one (i:=499) (n:=1) (tailChecks.one (show rest store 499 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame500 : portion store 500 1 := (portion.one (i:=500) (n:=1) (tailChecks.one (show rest store 500 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame501 : portion store 501 1 := (portion.one (i:=501) (n:=1) (tailChecks.one (show rest store 501 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame502 : portion store 502 1 := (portion.one (i:=502) (n:=1) (tailChecks.one (show rest store 502 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece503_0_0 : rest store 503 0 0 = true := by decide +kernel
private theorem piece503_1_0 : rest store 503 1 0 = true := by decide +kernel
private theorem frame503 : portion store 503 1 := (portion.one (i:=503) (n:=2) (tailChecks.join
(tailChecks.one piece503_0_0)
(tailChecks.one piece503_1_0)) (by decide +kernel))
private theorem frame504 : portion store 504 1 := (portion.one (i:=504) (n:=1) (tailChecks.one (show rest store 504 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame505 : portion store 505 1 := (portion.one (i:=505) (n:=1) (tailChecks.one (show rest store 505 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame506 : portion store 506 1 := (portion.one (i:=506) (n:=1) (tailChecks.one (show rest store 506 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame507 : portion store 507 1 := (portion.one (i:=507) (n:=1) (tailChecks.one (show rest store 507 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame508 : portion store 508 1 := (portion.one (i:=508) (n:=1) (tailChecks.one (show rest store 508 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame509 : portion store 509 1 := (portion.one (i:=509) (n:=1) (tailChecks.one (show rest store 509 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame510 : portion store 510 1 := (portion.one (i:=510) (n:=1) (tailChecks.one (show rest store 510 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame511 : portion store 511 1 := (portion.one (i:=511) (n:=1) (tailChecks.one (show rest store 511 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame512 : portion store 512 1 := (portion.one (i:=512) (n:=1) (tailChecks.one (show rest store 512 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame513 : portion store 513 1 := (portion.one (i:=513) (n:=1) (tailChecks.one (show rest store 513 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame514 : portion store 514 1 := (portion.one (i:=514) (n:=1) (tailChecks.one (show rest store 514 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame515 : portion store 515 1 := (portion.one (i:=515) (n:=1) (tailChecks.one (show rest store 515 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame516 : portion store 516 1 := (portion.one (i:=516) (n:=1) (tailChecks.one (show rest store 516 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame517 : portion store 517 1 := (portion.one (i:=517) (n:=1) (tailChecks.one (show rest store 517 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame518 : portion store 518 1 := (portion.one (i:=518) (n:=1) (tailChecks.one (show rest store 518 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame519 : portion store 519 1 := (portion.one (i:=519) (n:=1) (tailChecks.one (show rest store 519 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame520 : portion store 520 1 := (portion.one (i:=520) (n:=1) (tailChecks.one (show rest store 520 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame521 : portion store 521 1 := (portion.one (i:=521) (n:=1) (tailChecks.one (show rest store 521 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame522 : portion store 522 1 := (portion.one (i:=522) (n:=1) (tailChecks.one (show rest store 522 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame523 : portion store 523 1 := (portion.one (i:=523) (n:=1) (tailChecks.one (show rest store 523 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame524 : portion store 524 1 := (portion.one (i:=524) (n:=1) (tailChecks.one (show rest store 524 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame525 : portion store 525 1 := (portion.one (i:=525) (n:=1) (tailChecks.one (show rest store 525 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame526 : portion store 526 1 := (portion.one (i:=526) (n:=1) (tailChecks.one (show rest store 526 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame527 : portion store 527 1 := (portion.one (i:=527) (n:=1) (tailChecks.one (show rest store 527 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame528 : portion store 528 1 := (portion.one (i:=528) (n:=1) (tailChecks.one (show rest store 528 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame529 : portion store 529 1 := (portion.one (i:=529) (n:=1) (tailChecks.one (show rest store 529 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame530 : portion store 530 1 := (portion.one (i:=530) (n:=1) (tailChecks.one (show rest store 530 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame531 : portion store 531 1 := (portion.one (i:=531) (n:=1) (tailChecks.one (show rest store 531 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame532 : portion store 532 1 := (portion.one (i:=532) (n:=1) (tailChecks.one (show rest store 532 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame533 : portion store 533 1 := (portion.one (i:=533) (n:=1) (tailChecks.one (show rest store 533 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame534 : portion store 534 1 := (portion.one (i:=534) (n:=1) (tailChecks.one (show rest store 534 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame535 : portion store 535 1 := (portion.one (i:=535) (n:=1) (tailChecks.one (show rest store 535 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame536 : portion store 536 1 := (portion.one (i:=536) (n:=1) (tailChecks.one (show rest store 536 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame537 : portion store 537 1 := (portion.one (i:=537) (n:=1) (tailChecks.one (show rest store 537 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame538 : portion store 538 1 := (portion.one (i:=538) (n:=1) (tailChecks.one (show rest store 538 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame539 : portion store 539 1 := (portion.one (i:=539) (n:=1) (tailChecks.one (show rest store 539 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame540 : portion store 540 1 := (portion.one (i:=540) (n:=1) (tailChecks.one (show rest store 540 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame541 : portion store 541 1 := (portion.one (i:=541) (n:=1) (tailChecks.one (show rest store 541 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame542 : portion store 542 1 := (portion.one (i:=542) (n:=1) (tailChecks.one (show rest store 542 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame543 : portion store 543 1 := (portion.one (i:=543) (n:=1) (tailChecks.one (show rest store 543 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame544 : portion store 544 1 := (portion.one (i:=544) (n:=1) (tailChecks.one (show rest store 544 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame545 : portion store 545 1 := (portion.one (i:=545) (n:=1) (tailChecks.one (show rest store 545 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame546 : portion store 546 1 := (portion.one (i:=546) (n:=1) (tailChecks.one (show rest store 546 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame547 : portion store 547 1 := (portion.one (i:=547) (n:=1) (tailChecks.one (show rest store 547 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame548 : portion store 548 1 := (portion.one (i:=548) (n:=1) (tailChecks.one (show rest store 548 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame549 : portion store 549 1 := (portion.one (i:=549) (n:=1) (tailChecks.one (show rest store 549 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame550 : portion store 550 1 := (portion.one (i:=550) (n:=1) (tailChecks.one (show rest store 550 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame551 : portion store 551 1 := (portion.one (i:=551) (n:=1) (tailChecks.one (show rest store 551 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame552 : portion store 552 1 := (portion.one (i:=552) (n:=1) (tailChecks.one (show rest store 552 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame553 : portion store 553 1 := (portion.one (i:=553) (n:=1) (tailChecks.one (show rest store 553 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame554 : portion store 554 1 := (portion.one (i:=554) (n:=1) (tailChecks.one (show rest store 554 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame555 : portion store 555 1 := (portion.one (i:=555) (n:=1) (tailChecks.one (show rest store 555 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame556 : portion store 556 1 := (portion.one (i:=556) (n:=1) (tailChecks.one (show rest store 556 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame557 : portion store 557 1 := (portion.one (i:=557) (n:=1) (tailChecks.one (show rest store 557 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame558 : portion store 558 1 := (portion.one (i:=558) (n:=1) (tailChecks.one (show rest store 558 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame559 : portion store 559 1 := (portion.one (i:=559) (n:=1) (tailChecks.one (show rest store 559 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame560 : portion store 560 1 := (portion.one (i:=560) (n:=1) (tailChecks.one (show rest store 560 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame561 : portion store 561 1 := (portion.one (i:=561) (n:=1) (tailChecks.one (show rest store 561 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame562 : portion store 562 1 := (portion.one (i:=562) (n:=1) (tailChecks.one (show rest store 562 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame563 : portion store 563 1 := (portion.one (i:=563) (n:=1) (tailChecks.one (show rest store 563 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame564 : portion store 564 1 := (portion.one (i:=564) (n:=1) (tailChecks.one (show rest store 564 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame565 : portion store 565 1 := (portion.one (i:=565) (n:=1) (tailChecks.one (show rest store 565 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame566 : portion store 566 1 := (portion.one (i:=566) (n:=1) (tailChecks.one (show rest store 566 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame567 : portion store 567 1 := (portion.one (i:=567) (n:=1) (tailChecks.one (show rest store 567 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame568 : portion store 568 1 := (portion.one (i:=568) (n:=1) (tailChecks.one (show rest store 568 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame569 : portion store 569 1 := (portion.one (i:=569) (n:=1) (tailChecks.one (show rest store 569 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame570 : portion store 570 1 := (portion.one (i:=570) (n:=1) (tailChecks.one (show rest store 570 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame571 : portion store 571 1 := (portion.one (i:=571) (n:=1) (tailChecks.one (show rest store 571 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame572 : portion store 572 1 := (portion.one (i:=572) (n:=1) (tailChecks.one (show rest store 572 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame573 : portion store 573 1 := (portion.one (i:=573) (n:=1) (tailChecks.one (show rest store 573 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame574 : portion store 574 1 := (portion.one (i:=574) (n:=1) (tailChecks.one (show rest store 574 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame575 : portion store 575 1 := (portion.one (i:=575) (n:=1) (tailChecks.one (show rest store 575 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame576 : portion store 576 1 := (portion.one (i:=576) (n:=1) (tailChecks.one (show rest store 576 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame577 : portion store 577 1 := (portion.one (i:=577) (n:=1) (tailChecks.one (show rest store 577 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame578 : portion store 578 1 := (portion.one (i:=578) (n:=1) (tailChecks.one (show rest store 578 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame579 : portion store 579 1 := (portion.one (i:=579) (n:=1) (tailChecks.one (show rest store 579 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame580 : portion store 580 1 := (portion.one (i:=580) (n:=1) (tailChecks.one (show rest store 580 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame581 : portion store 581 1 := (portion.one (i:=581) (n:=1) (tailChecks.one (show rest store 581 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame582 : portion store 582 1 := (portion.one (i:=582) (n:=1) (tailChecks.one (show rest store 582 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame583 : portion store 583 1 := (portion.one (i:=583) (n:=1) (tailChecks.one (show rest store 583 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame584 : portion store 584 1 := (portion.one (i:=584) (n:=1) (tailChecks.one (show rest store 584 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame585 : portion store 585 1 := (portion.one (i:=585) (n:=1) (tailChecks.one (show rest store 585 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame586 : portion store 586 1 := (portion.one (i:=586) (n:=1) (tailChecks.one (show rest store 586 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame587 : portion store 587 1 := (portion.one (i:=587) (n:=1) (tailChecks.one (show rest store 587 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame588 : portion store 588 1 := (portion.one (i:=588) (n:=1) (tailChecks.one (show rest store 588 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame589 : portion store 589 1 := (portion.one (i:=589) (n:=1) (tailChecks.one (show rest store 589 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame590 : portion store 590 1 := (portion.one (i:=590) (n:=1) (tailChecks.one (show rest store 590 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame591 : portion store 591 1 := (portion.one (i:=591) (n:=1) (tailChecks.one (show rest store 591 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame592 : portion store 592 1 := (portion.one (i:=592) (n:=1) (tailChecks.one (show rest store 592 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame593 : portion store 593 1 := (portion.one (i:=593) (n:=1) (tailChecks.one (show rest store 593 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame594 : portion store 594 1 := (portion.one (i:=594) (n:=1) (tailChecks.one (show rest store 594 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame595 : portion store 595 1 := (portion.one (i:=595) (n:=1) (tailChecks.one (show rest store 595 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame596 : portion store 596 1 := (portion.one (i:=596) (n:=1) (tailChecks.one (show rest store 596 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame597 : portion store 597 1 := (portion.one (i:=597) (n:=1) (tailChecks.one (show rest store 597 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame598 : portion store 598 1 := (portion.one (i:=598) (n:=1) (tailChecks.one (show rest store 598 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame599 : portion store 599 1 := (portion.one (i:=599) (n:=1) (tailChecks.one (show rest store 599 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame600 : portion store 600 1 := (portion.one (i:=600) (n:=1) (tailChecks.one (show rest store 600 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame601 : portion store 601 1 := (portion.one (i:=601) (n:=1) (tailChecks.one (show rest store 601 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame602 : portion store 602 1 := (portion.one (i:=602) (n:=1) (tailChecks.one (show rest store 602 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece603_0_0 : rest store 603 0 0 = true := by decide +kernel
private theorem piece603_1_0 : rest store 603 1 0 = true := by decide +kernel
private theorem frame603 : portion store 603 1 := (portion.one (i:=603) (n:=2) (tailChecks.join
(tailChecks.one piece603_0_0)
(tailChecks.one piece603_1_0)) (by decide +kernel))
private theorem piece604_0_0 : rest store 604 0 0 = true := by decide +kernel
private theorem piece604_1_0 : rest store 604 1 0 = true := by decide +kernel
private theorem frame604 : portion store 604 1 := (portion.one (i:=604) (n:=2) (tailChecks.join
(tailChecks.one piece604_0_0)
(tailChecks.one piece604_1_0)) (by decide +kernel))
private theorem frame605 : portion store 605 1 := (portion.one (i:=605) (n:=1) (tailChecks.one (show rest store 605 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame606 : portion store 606 1 := (portion.one (i:=606) (n:=1) (tailChecks.one (show rest store 606 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame607 : portion store 607 1 := (portion.one (i:=607) (n:=1) (tailChecks.one (show rest store 607 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame608 : portion store 608 1 := (portion.one (i:=608) (n:=1) (tailChecks.one (show rest store 608 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame609 : portion store 609 1 := (portion.one (i:=609) (n:=1) (tailChecks.one (show rest store 609 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame610 : portion store 610 1 := (portion.one (i:=610) (n:=1) (tailChecks.one (show rest store 610 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame611 : portion store 611 1 := (portion.one (i:=611) (n:=1) (tailChecks.one (show rest store 611 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame612 : portion store 612 1 := (portion.one (i:=612) (n:=1) (tailChecks.one (show rest store 612 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame613 : portion store 613 1 := (portion.one (i:=613) (n:=1) (tailChecks.one (show rest store 613 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame614 : portion store 614 1 := (portion.one (i:=614) (n:=1) (tailChecks.one (show rest store 614 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame615 : portion store 615 1 := (portion.one (i:=615) (n:=1) (tailChecks.one (show rest store 615 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame616 : portion store 616 1 := (portion.one (i:=616) (n:=1) (tailChecks.one (show rest store 616 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame617 : portion store 617 1 := (portion.one (i:=617) (n:=1) (tailChecks.one (show rest store 617 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame618 : portion store 618 1 := (portion.one (i:=618) (n:=1) (tailChecks.one (show rest store 618 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame619 : portion store 619 1 := (portion.one (i:=619) (n:=1) (tailChecks.one (show rest store 619 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame620 : portion store 620 1 := (portion.one (i:=620) (n:=1) (tailChecks.one (show rest store 620 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame621 : portion store 621 1 := (portion.one (i:=621) (n:=1) (tailChecks.one (show rest store 621 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame622 : portion store 622 1 := (portion.one (i:=622) (n:=1) (tailChecks.one (show rest store 622 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame623 : portion store 623 1 := (portion.one (i:=623) (n:=1) (tailChecks.one (show rest store 623 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame624 : portion store 624 1 := (portion.one (i:=624) (n:=1) (tailChecks.one (show rest store 624 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame625 : portion store 625 1 := (portion.one (i:=625) (n:=1) (tailChecks.one (show rest store 625 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame626 : portion store 626 1 := (portion.one (i:=626) (n:=1) (tailChecks.one (show rest store 626 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame627 : portion store 627 1 := (portion.one (i:=627) (n:=1) (tailChecks.one (show rest store 627 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame628 : portion store 628 1 := (portion.one (i:=628) (n:=1) (tailChecks.one (show rest store 628 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame629 : portion store 629 1 := (portion.one (i:=629) (n:=1) (tailChecks.one (show rest store 629 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame630 : portion store 630 1 := (portion.one (i:=630) (n:=1) (tailChecks.one (show rest store 630 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame631 : portion store 631 1 := (portion.one (i:=631) (n:=1) (tailChecks.one (show rest store 631 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame632 : portion store 632 1 := (portion.one (i:=632) (n:=1) (tailChecks.one (show rest store 632 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame633 : portion store 633 1 := (portion.one (i:=633) (n:=1) (tailChecks.one (show rest store 633 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame634 : portion store 634 1 := (portion.one (i:=634) (n:=1) (tailChecks.one (show rest store 634 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame635 : portion store 635 1 := (portion.one (i:=635) (n:=1) (tailChecks.one (show rest store 635 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame636 : portion store 636 1 := (portion.one (i:=636) (n:=1) (tailChecks.one (show rest store 636 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece637_0_0 : rest store 637 0 0 = true := by decide +kernel
private theorem piece637_1_0 : rest store 637 1 0 = true := by decide +kernel
private theorem frame637 : portion store 637 1 := (portion.one (i:=637) (n:=2) (tailChecks.join
(tailChecks.one piece637_0_0)
(tailChecks.one piece637_1_0)) (by decide +kernel))
private theorem piece638_0_0 : rest store 638 0 0 = true := by decide +kernel
private theorem piece638_1_0 : rest store 638 1 0 = true := by decide +kernel
private theorem frame638 : portion store 638 1 := (portion.one (i:=638) (n:=2) (tailChecks.join
(tailChecks.one piece638_0_0)
(tailChecks.one piece638_1_0)) (by decide +kernel))
private theorem piece639_0_0 : rest store 639 0 0 = true := by decide +kernel
private theorem piece639_1_0 : rest store 639 1 0 = true := by decide +kernel
private theorem frame639 : portion store 639 1 := (portion.one (i:=639) (n:=2) (tailChecks.join
(tailChecks.one piece639_0_0)
(tailChecks.one piece639_1_0)) (by decide +kernel))
private theorem piece640_0_0 : rest store 640 0 0 = true := by decide +kernel
private theorem piece640_1_0 : rest store 640 1 0 = true := by decide +kernel
private theorem frame640 : portion store 640 1 := (portion.one (i:=640) (n:=2) (tailChecks.join
(tailChecks.one piece640_0_0)
(tailChecks.one piece640_1_0)) (by decide +kernel))
private theorem piece641_0_0 : rest store 641 0 0 = true := by decide +kernel
private theorem piece641_1_0 : rest store 641 1 0 = true := by decide +kernel
private theorem frame641 : portion store 641 1 := (portion.one (i:=641) (n:=2) (tailChecks.join
(tailChecks.one piece641_0_0)
(tailChecks.one piece641_1_0)) (by decide +kernel))
private theorem piece642_0_0 : rest store 642 0 0 = true := by decide +kernel
private theorem piece642_1_0 : rest store 642 1 0 = true := by decide +kernel
private theorem frame642 : portion store 642 1 := (portion.one (i:=642) (n:=2) (tailChecks.join
(tailChecks.one piece642_0_0)
(tailChecks.one piece642_1_0)) (by decide +kernel))
private theorem piece643_0_0 : rest store 643 0 0 = true := by decide +kernel
private theorem piece643_1_0 : rest store 643 1 0 = true := by decide +kernel
private theorem frame643 : portion store 643 1 := (portion.one (i:=643) (n:=2) (tailChecks.join
(tailChecks.one piece643_0_0)
(tailChecks.one piece643_1_0)) (by decide +kernel))
private theorem piece644_0_0 : rest store 644 0 0 = true := by decide +kernel
private theorem piece644_1_0 : rest store 644 1 0 = true := by decide +kernel
private theorem frame644 : portion store 644 1 := (portion.one (i:=644) (n:=2) (tailChecks.join
(tailChecks.one piece644_0_0)
(tailChecks.one piece644_1_0)) (by decide +kernel))
private theorem piece645_0_0 : rest store 645 0 0 = true := by decide +kernel
private theorem piece645_1_0 : rest store 645 1 0 = true := by decide +kernel
private theorem frame645 : portion store 645 1 := (portion.one (i:=645) (n:=2) (tailChecks.join
(tailChecks.one piece645_0_0)
(tailChecks.one piece645_1_0)) (by decide +kernel))
private theorem frame646 : portion store 646 1 := (portion.one (i:=646) (n:=1) (tailChecks.one (show rest store 646 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame647 : portion store 647 1 := (portion.one (i:=647) (n:=1) (tailChecks.one (show rest store 647 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame648 : portion store 648 1 := (portion.one (i:=648) (n:=1) (tailChecks.one (show rest store 648 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame649 : portion store 649 1 := (portion.one (i:=649) (n:=1) (tailChecks.one (show rest store 649 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame650 : portion store 650 1 := (portion.one (i:=650) (n:=1) (tailChecks.one (show rest store 650 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame651 : portion store 651 1 := (portion.one (i:=651) (n:=1) (tailChecks.one (show rest store 651 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame652 : portion store 652 1 := (portion.one (i:=652) (n:=1) (tailChecks.one (show rest store 652 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame653 : portion store 653 1 := (portion.one (i:=653) (n:=1) (tailChecks.one (show rest store 653 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame654 : portion store 654 1 := (portion.one (i:=654) (n:=1) (tailChecks.one (show rest store 654 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame655 : portion store 655 1 := (portion.one (i:=655) (n:=1) (tailChecks.one (show rest store 655 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame656 : portion store 656 1 := (portion.one (i:=656) (n:=1) (tailChecks.one (show rest store 656 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame657 : portion store 657 1 := (portion.one (i:=657) (n:=1) (tailChecks.one (show rest store 657 0 0 = true from by decide +kernel)) (by decide +kernel))
theorem part10 : portion store 393 265 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame393
frame394)
(portion.join
frame395
frame396))
(portion.join
(portion.join
frame397
frame398)
(portion.join
frame399
frame400)))
(portion.join
(portion.join
(portion.join
frame401
frame402)
(portion.join
frame403
frame404))
(portion.join
(portion.join
frame405
frame406)
(portion.join
frame407
frame408))))
(portion.join
(portion.join
(portion.join
(portion.join
frame409
frame410)
(portion.join
frame411
frame412))
(portion.join
(portion.join
frame413
frame414)
(portion.join
frame415
frame416)))
(portion.join
(portion.join
(portion.join
frame417
frame418)
(portion.join
frame419
frame420))
(portion.join
(portion.join
frame421
frame422)
(portion.join
frame423
(portion.join
frame424
frame425))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame426
frame427)
(portion.join
frame428
frame429))
(portion.join
(portion.join
frame430
frame431)
(portion.join
frame432
frame433)))
(portion.join
(portion.join
(portion.join
frame434
frame435)
(portion.join
frame436
frame437))
(portion.join
(portion.join
frame438
frame439)
(portion.join
frame440
frame441))))
(portion.join
(portion.join
(portion.join
(portion.join
frame442
frame443)
(portion.join
frame444
frame445))
(portion.join
(portion.join
frame446
frame447)
(portion.join
frame448
frame449)))
(portion.join
(portion.join
(portion.join
frame450
frame451)
(portion.join
frame452
frame453))
(portion.join
(portion.join
frame454
frame455)
(portion.join
frame456
(portion.join
frame457
frame458)))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame459
frame460)
(portion.join
frame461
frame462))
(portion.join
(portion.join
frame463
frame464)
(portion.join
frame465
frame466)))
(portion.join
(portion.join
(portion.join
frame467
frame468)
(portion.join
frame469
frame470))
(portion.join
(portion.join
frame471
frame472)
(portion.join
frame473
frame474))))
(portion.join
(portion.join
(portion.join
(portion.join
frame475
frame476)
(portion.join
frame477
frame478))
(portion.join
(portion.join
frame479
frame480)
(portion.join
frame481
frame482)))
(portion.join
(portion.join
(portion.join
frame483
frame484)
(portion.join
frame485
frame486))
(portion.join
(portion.join
frame487
frame488)
(portion.join
frame489
(portion.join
frame490
frame491))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame492
frame493)
(portion.join
frame494
frame495))
(portion.join
(portion.join
frame496
frame497)
(portion.join
frame498
frame499)))
(portion.join
(portion.join
(portion.join
frame500
frame501)
(portion.join
frame502
frame503))
(portion.join
(portion.join
frame504
frame505)
(portion.join
frame506
frame507))))
(portion.join
(portion.join
(portion.join
(portion.join
frame508
frame509)
(portion.join
frame510
frame511))
(portion.join
(portion.join
frame512
frame513)
(portion.join
frame514
frame515)))
(portion.join
(portion.join
(portion.join
frame516
frame517)
(portion.join
frame518
frame519))
(portion.join
(portion.join
frame520
frame521)
(portion.join
frame522
(portion.join
frame523
frame524))))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame525
frame526)
(portion.join
frame527
frame528))
(portion.join
(portion.join
frame529
frame530)
(portion.join
frame531
frame532)))
(portion.join
(portion.join
(portion.join
frame533
frame534)
(portion.join
frame535
frame536))
(portion.join
(portion.join
frame537
frame538)
(portion.join
frame539
frame540))))
(portion.join
(portion.join
(portion.join
(portion.join
frame541
frame542)
(portion.join
frame543
frame544))
(portion.join
(portion.join
frame545
frame546)
(portion.join
frame547
frame548)))
(portion.join
(portion.join
(portion.join
frame549
frame550)
(portion.join
frame551
frame552))
(portion.join
(portion.join
frame553
frame554)
(portion.join
frame555
(portion.join
frame556
frame557))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame558
frame559)
(portion.join
frame560
frame561))
(portion.join
(portion.join
frame562
frame563)
(portion.join
frame564
frame565)))
(portion.join
(portion.join
(portion.join
frame566
frame567)
(portion.join
frame568
frame569))
(portion.join
(portion.join
frame570
frame571)
(portion.join
frame572
frame573))))
(portion.join
(portion.join
(portion.join
(portion.join
frame574
frame575)
(portion.join
frame576
frame577))
(portion.join
(portion.join
frame578
frame579)
(portion.join
frame580
frame581)))
(portion.join
(portion.join
(portion.join
frame582
frame583)
(portion.join
frame584
frame585))
(portion.join
(portion.join
frame586
frame587)
(portion.join
frame588
(portion.join
frame589
frame590)))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame591
frame592)
(portion.join
frame593
frame594))
(portion.join
(portion.join
frame595
frame596)
(portion.join
frame597
frame598)))
(portion.join
(portion.join
(portion.join
frame599
frame600)
(portion.join
frame601
frame602))
(portion.join
(portion.join
frame603
frame604)
(portion.join
frame605
frame606))))
(portion.join
(portion.join
(portion.join
(portion.join
frame607
frame608)
(portion.join
frame609
frame610))
(portion.join
(portion.join
frame611
frame612)
(portion.join
frame613
frame614)))
(portion.join
(portion.join
(portion.join
frame615
frame616)
(portion.join
frame617
frame618))
(portion.join
(portion.join
frame619
frame620)
(portion.join
frame621
(portion.join
frame622
frame623))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame624
frame625)
(portion.join
frame626
frame627))
(portion.join
(portion.join
frame628
frame629)
(portion.join
frame630
frame631)))
(portion.join
(portion.join
(portion.join
frame632
frame633)
(portion.join
frame634
frame635))
(portion.join
(portion.join
frame636
frame637)
(portion.join
frame638
(portion.join
frame639
frame640)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame641
frame642)
(portion.join
frame643
frame644))
(portion.join
(portion.join
frame645
frame646)
(portion.join
frame647
frame648)))
(portion.join
(portion.join
(portion.join
frame649
frame650)
(portion.join
frame651
frame652))
(portion.join
(portion.join
frame653
frame654)
(portion.join
frame655
(portion.join
frame656
frame657)))))))))
end SquareFreeLists.QueryBatch
