module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece280_0_0 : rest store 280 0 0 = true := by decide +kernel
private theorem piece280_1_0 : rest store 280 1 0 = true := by decide +kernel
private theorem piece280_2_0 : rest store 280 2 0 = true := by decide +kernel
private theorem piece280_3_0 : rest store 280 3 0 = true := by decide +kernel
private theorem piece280_4_0 : rest store 280 4 0 = true := by decide +kernel
private theorem piece280_5_0 : rest store 280 5 0 = true := by decide +kernel
private theorem piece280_6_0 : rest store 280 6 0 = true := by decide +kernel
private theorem piece280_7_0 : rest store 280 7 0 = true := by decide +kernel
private theorem frame280 : portion store 280 1 := (portion.one (i:=280) (n:=8) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece280_0_0)
(tailChecks.one piece280_1_0))
(tailChecks.join
(tailChecks.one piece280_2_0)
(tailChecks.one piece280_3_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece280_4_0)
(tailChecks.one piece280_5_0))
(tailChecks.join
(tailChecks.one piece280_6_0)
(tailChecks.one piece280_7_0)))) (by decide +kernel))
private theorem piece281_0_0 : rest store 281 0 0 = true := by decide +kernel
private theorem piece281_1_0 : rest store 281 1 0 = true := by decide +kernel
private theorem piece281_2_0 : rest store 281 2 0 = true := by decide +kernel
private theorem piece281_3_0 : rest store 281 3 0 = true := by decide +kernel
private theorem piece281_4_0 : rest store 281 4 0 = true := by decide +kernel
private theorem piece281_5_0 : rest store 281 5 0 = true := by decide +kernel
private theorem piece281_6_0 : rest store 281 6 0 = true := by decide +kernel
private theorem piece281_7_0 : rest store 281 7 0 = true := by decide +kernel
private theorem piece281_8_0 : rest store 281 8 0 = true := by decide +kernel
private theorem frame281 : portion store 281 1 := (portion.one (i:=281) (n:=9) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece281_0_0)
(tailChecks.one piece281_1_0))
(tailChecks.join
(tailChecks.one piece281_2_0)
(tailChecks.one piece281_3_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece281_4_0)
(tailChecks.one piece281_5_0))
(tailChecks.join
(tailChecks.one piece281_6_0)
(tailChecks.join
(tailChecks.one piece281_7_0)
(tailChecks.one piece281_8_0))))) (by decide +kernel))
private theorem piece282_0_0 : rest store 282 0 0 = true := by decide +kernel
private theorem piece282_1_0 : rest store 282 1 0 = true := by decide +kernel
private theorem piece282_2_0 : rest store 282 2 0 = true := by decide +kernel
private theorem piece282_3_0 : rest store 282 3 0 = true := by decide +kernel
private theorem piece282_4_0 : rest store 282 4 0 = true := by decide +kernel
private theorem piece282_5_0 : rest store 282 5 0 = true := by decide +kernel
private theorem piece282_6_0 : rest store 282 6 0 = true := by decide +kernel
private theorem piece282_7_0 : rest store 282 7 0 = true := by decide +kernel
private theorem piece282_8_0 : rest store 282 8 0 = true := by decide +kernel
private theorem frame282 : portion store 282 1 := (portion.one (i:=282) (n:=9) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece282_0_0)
(tailChecks.one piece282_1_0))
(tailChecks.join
(tailChecks.one piece282_2_0)
(tailChecks.one piece282_3_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece282_4_0)
(tailChecks.one piece282_5_0))
(tailChecks.join
(tailChecks.one piece282_6_0)
(tailChecks.join
(tailChecks.one piece282_7_0)
(tailChecks.one piece282_8_0))))) (by decide +kernel))
private theorem piece283_0_0 : rest store 283 0 0 = true := by decide +kernel
private theorem piece283_1_0 : rest store 283 1 0 = true := by decide +kernel
private theorem piece283_2_0 : rest store 283 2 0 = true := by decide +kernel
private theorem piece283_3_0 : rest store 283 3 0 = true := by decide +kernel
private theorem piece283_4_0 : rest store 283 4 0 = true := by decide +kernel
private theorem piece283_5_0 : rest store 283 5 0 = true := by decide +kernel
private theorem piece283_6_0 : rest store 283 6 0 = true := by decide +kernel
private theorem piece283_7_0 : rest store 283 7 0 = true := by decide +kernel
private theorem piece283_8_0 : rest store 283 8 0 = true := by decide +kernel
private theorem frame283 : portion store 283 1 := (portion.one (i:=283) (n:=9) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece283_0_0)
(tailChecks.one piece283_1_0))
(tailChecks.join
(tailChecks.one piece283_2_0)
(tailChecks.one piece283_3_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece283_4_0)
(tailChecks.one piece283_5_0))
(tailChecks.join
(tailChecks.one piece283_6_0)
(tailChecks.join
(tailChecks.one piece283_7_0)
(tailChecks.one piece283_8_0))))) (by decide +kernel))
private theorem piece284_0_0 : rest store 284 0 0 = true := by decide +kernel
private theorem piece284_1_0 : rest store 284 1 0 = true := by decide +kernel
private theorem piece284_2_0 : rest store 284 2 0 = true := by decide +kernel
private theorem piece284_3_0 : rest store 284 3 0 = true := by decide +kernel
private theorem piece284_4_0 : rest store 284 4 0 = true := by decide +kernel
private theorem piece284_5_0 : rest store 284 5 0 = true := by decide +kernel
private theorem piece284_6_0 : rest store 284 6 0 = true := by decide +kernel
private theorem piece284_7_0 : rest store 284 7 0 = true := by decide +kernel
private theorem piece284_8_0 : rest store 284 8 0 = true := by decide +kernel
private theorem frame284 : portion store 284 1 := (portion.one (i:=284) (n:=9) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece284_0_0)
(tailChecks.one piece284_1_0))
(tailChecks.join
(tailChecks.one piece284_2_0)
(tailChecks.one piece284_3_0)))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece284_4_0)
(tailChecks.one piece284_5_0))
(tailChecks.join
(tailChecks.one piece284_6_0)
(tailChecks.join
(tailChecks.one piece284_7_0)
(tailChecks.one piece284_8_0))))) (by decide +kernel))
private theorem piece285_0_0 : rest store 285 0 0 = true := by decide +kernel
private theorem piece285_1_0 : rest store 285 1 0 = true := by decide +kernel
private theorem piece285_2_0 : rest store 285 2 0 = true := by decide +kernel
private theorem frame285 : portion store 285 1 := (portion.one (i:=285) (n:=3) (tailChecks.join
(tailChecks.one piece285_0_0)
(tailChecks.join
(tailChecks.one piece285_1_0)
(tailChecks.one piece285_2_0))) (by decide +kernel))
private theorem piece286_0_0 : rest store 286 0 0 = true := by decide +kernel
private theorem piece286_1_0 : rest store 286 1 0 = true := by decide +kernel
private theorem piece286_2_0 : rest store 286 2 0 = true := by decide +kernel
private theorem frame286 : portion store 286 1 := (portion.one (i:=286) (n:=3) (tailChecks.join
(tailChecks.one piece286_0_0)
(tailChecks.join
(tailChecks.one piece286_1_0)
(tailChecks.one piece286_2_0))) (by decide +kernel))
private theorem piece287_0_0 : rest store 287 0 0 = true := by decide +kernel
private theorem piece287_1_0 : rest store 287 1 0 = true := by decide +kernel
private theorem piece287_2_0 : rest store 287 2 0 = true := by decide +kernel
private theorem frame287 : portion store 287 1 := (portion.one (i:=287) (n:=3) (tailChecks.join
(tailChecks.one piece287_0_0)
(tailChecks.join
(tailChecks.one piece287_1_0)
(tailChecks.one piece287_2_0))) (by decide +kernel))
private theorem piece288_0_0 : rest store 288 0 0 = true := by decide +kernel
private theorem piece288_1_0 : rest store 288 1 0 = true := by decide +kernel
private theorem frame288 : portion store 288 1 := (portion.one (i:=288) (n:=2) (tailChecks.join
(tailChecks.one piece288_0_0)
(tailChecks.one piece288_1_0)) (by decide +kernel))
private theorem piece289_0_0 : rest store 289 0 0 = true := by decide +kernel
private theorem piece289_1_0 : rest store 289 1 0 = true := by decide +kernel
private theorem frame289 : portion store 289 1 := (portion.one (i:=289) (n:=2) (tailChecks.join
(tailChecks.one piece289_0_0)
(tailChecks.one piece289_1_0)) (by decide +kernel))
private theorem frame290 : portion store 290 1 := (portion.one (i:=290) (n:=1) (tailChecks.one (show rest store 290 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame291 : portion store 291 1 := (portion.one (i:=291) (n:=1) (tailChecks.one (show rest store 291 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame292 : portion store 292 1 := (portion.one (i:=292) (n:=1) (tailChecks.one (show rest store 292 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame293 : portion store 293 1 := (portion.one (i:=293) (n:=1) (tailChecks.one (show rest store 293 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame294 : portion store 294 1 := (portion.one (i:=294) (n:=1) (tailChecks.one (show rest store 294 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame295 : portion store 295 1 := (portion.one (i:=295) (n:=1) (tailChecks.one (show rest store 295 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame296 : portion store 296 1 := (portion.one (i:=296) (n:=1) (tailChecks.one (show rest store 296 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame297 : portion store 297 1 := (portion.one (i:=297) (n:=1) (tailChecks.one (show rest store 297 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame298 : portion store 298 1 := (portion.one (i:=298) (n:=1) (tailChecks.one (show rest store 298 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame299 : portion store 299 1 := (portion.one (i:=299) (n:=1) (tailChecks.one (show rest store 299 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame300 : portion store 300 1 := (portion.one (i:=300) (n:=1) (tailChecks.one (show rest store 300 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame301 : portion store 301 1 := (portion.one (i:=301) (n:=1) (tailChecks.one (show rest store 301 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame302 : portion store 302 1 := (portion.one (i:=302) (n:=1) (tailChecks.one (show rest store 302 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame303 : portion store 303 1 := (portion.one (i:=303) (n:=1) (tailChecks.one (show rest store 303 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame304 : portion store 304 1 := (portion.one (i:=304) (n:=1) (tailChecks.one (show rest store 304 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame305 : portion store 305 1 := (portion.one (i:=305) (n:=1) (tailChecks.one (show rest store 305 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame306 : portion store 306 1 := (portion.one (i:=306) (n:=1) (tailChecks.one (show rest store 306 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame307 : portion store 307 1 := (portion.one (i:=307) (n:=1) (tailChecks.one (show rest store 307 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame308 : portion store 308 1 := (portion.one (i:=308) (n:=1) (tailChecks.one (show rest store 308 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame309 : portion store 309 1 := (portion.one (i:=309) (n:=1) (tailChecks.one (show rest store 309 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame310 : portion store 310 1 := (portion.one (i:=310) (n:=1) (tailChecks.one (show rest store 310 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame311 : portion store 311 1 := (portion.one (i:=311) (n:=1) (tailChecks.one (show rest store 311 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame312 : portion store 312 1 := (portion.one (i:=312) (n:=1) (tailChecks.one (show rest store 312 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame313 : portion store 313 1 := (portion.one (i:=313) (n:=1) (tailChecks.one (show rest store 313 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame314 : portion store 314 1 := (portion.one (i:=314) (n:=1) (tailChecks.one (show rest store 314 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame315 : portion store 315 1 := (portion.one (i:=315) (n:=1) (tailChecks.one (show rest store 315 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame316 : portion store 316 1 := (portion.one (i:=316) (n:=1) (tailChecks.one (show rest store 316 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame317 : portion store 317 1 := (portion.one (i:=317) (n:=1) (tailChecks.one (show rest store 317 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame318 : portion store 318 1 := (portion.one (i:=318) (n:=1) (tailChecks.one (show rest store 318 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame319 : portion store 319 1 := (portion.one (i:=319) (n:=1) (tailChecks.one (show rest store 319 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame320 : portion store 320 1 := (portion.one (i:=320) (n:=1) (tailChecks.one (show rest store 320 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame321 : portion store 321 1 := (portion.one (i:=321) (n:=1) (tailChecks.one (show rest store 321 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame322 : portion store 322 1 := (portion.one (i:=322) (n:=1) (tailChecks.one (show rest store 322 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame323 : portion store 323 1 := (portion.one (i:=323) (n:=1) (tailChecks.one (show rest store 323 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame324 : portion store 324 1 := (portion.one (i:=324) (n:=1) (tailChecks.one (show rest store 324 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame325 : portion store 325 1 := (portion.one (i:=325) (n:=1) (tailChecks.one (show rest store 325 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame326 : portion store 326 1 := (portion.one (i:=326) (n:=1) (tailChecks.one (show rest store 326 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame327 : portion store 327 1 := (portion.one (i:=327) (n:=1) (tailChecks.one (show rest store 327 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame328 : portion store 328 1 := (portion.one (i:=328) (n:=1) (tailChecks.one (show rest store 328 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame329 : portion store 329 1 := (portion.one (i:=329) (n:=1) (tailChecks.one (show rest store 329 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame330 : portion store 330 1 := (portion.one (i:=330) (n:=1) (tailChecks.one (show rest store 330 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame331 : portion store 331 1 := (portion.one (i:=331) (n:=1) (tailChecks.one (show rest store 331 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame332 : portion store 332 1 := (portion.one (i:=332) (n:=1) (tailChecks.one (show rest store 332 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame333 : portion store 333 1 := (portion.one (i:=333) (n:=1) (tailChecks.one (show rest store 333 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame334 : portion store 334 1 := (portion.one (i:=334) (n:=1) (tailChecks.one (show rest store 334 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame335 : portion store 335 1 := (portion.one (i:=335) (n:=1) (tailChecks.one (show rest store 335 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame336 : portion store 336 1 := (portion.one (i:=336) (n:=1) (tailChecks.one (show rest store 336 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame337 : portion store 337 1 := (portion.one (i:=337) (n:=1) (tailChecks.one (show rest store 337 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame338 : portion store 338 1 := (portion.one (i:=338) (n:=1) (tailChecks.one (show rest store 338 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame339 : portion store 339 1 := (portion.one (i:=339) (n:=1) (tailChecks.one (show rest store 339 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame340 : portion store 340 1 := (portion.one (i:=340) (n:=1) (tailChecks.one (show rest store 340 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame341 : portion store 341 1 := (portion.one (i:=341) (n:=1) (tailChecks.one (show rest store 341 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame342 : portion store 342 1 := (portion.one (i:=342) (n:=1) (tailChecks.one (show rest store 342 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame343 : portion store 343 1 := (portion.one (i:=343) (n:=1) (tailChecks.one (show rest store 343 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame344 : portion store 344 1 := (portion.one (i:=344) (n:=1) (tailChecks.one (show rest store 344 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame345 : portion store 345 1 := (portion.one (i:=345) (n:=1) (tailChecks.one (show rest store 345 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame346 : portion store 346 1 := (portion.one (i:=346) (n:=1) (tailChecks.one (show rest store 346 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame347 : portion store 347 1 := (portion.one (i:=347) (n:=1) (tailChecks.one (show rest store 347 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame348 : portion store 348 1 := (portion.one (i:=348) (n:=1) (tailChecks.one (show rest store 348 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame349 : portion store 349 1 := (portion.one (i:=349) (n:=1) (tailChecks.one (show rest store 349 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame350 : portion store 350 1 := (portion.one (i:=350) (n:=1) (tailChecks.one (show rest store 350 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame351 : portion store 351 1 := (portion.one (i:=351) (n:=1) (tailChecks.one (show rest store 351 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame352 : portion store 352 1 := (portion.one (i:=352) (n:=1) (tailChecks.one (show rest store 352 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame353 : portion store 353 1 := (portion.one (i:=353) (n:=1) (tailChecks.one (show rest store 353 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame354 : portion store 354 1 := (portion.one (i:=354) (n:=1) (tailChecks.one (show rest store 354 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame355 : portion store 355 1 := (portion.one (i:=355) (n:=1) (tailChecks.one (show rest store 355 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece356_0_0 : rest store 356 0 0 = true := by decide +kernel
private theorem piece356_1_0 : rest store 356 1 0 = true := by decide +kernel
private theorem frame356 : portion store 356 1 := (portion.one (i:=356) (n:=2) (tailChecks.join
(tailChecks.one piece356_0_0)
(tailChecks.one piece356_1_0)) (by decide +kernel))
private theorem piece357_0_0 : rest store 357 0 0 = true := by decide +kernel
private theorem piece357_1_0 : rest store 357 1 0 = true := by decide +kernel
private theorem frame357 : portion store 357 1 := (portion.one (i:=357) (n:=2) (tailChecks.join
(tailChecks.one piece357_0_0)
(tailChecks.one piece357_1_0)) (by decide +kernel))
private theorem frame358 : portion store 358 1 := (portion.one (i:=358) (n:=1) (tailChecks.one (show rest store 358 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame359 : portion store 359 1 := (portion.one (i:=359) (n:=1) (tailChecks.one (show rest store 359 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame360 : portion store 360 1 := (portion.one (i:=360) (n:=1) (tailChecks.one (show rest store 360 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame361 : portion store 361 1 := (portion.one (i:=361) (n:=1) (tailChecks.one (show rest store 361 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame362 : portion store 362 1 := (portion.one (i:=362) (n:=1) (tailChecks.one (show rest store 362 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame363 : portion store 363 1 := (portion.one (i:=363) (n:=1) (tailChecks.one (show rest store 363 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame364 : portion store 364 1 := (portion.one (i:=364) (n:=1) (tailChecks.one (show rest store 364 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame365 : portion store 365 1 := (portion.one (i:=365) (n:=1) (tailChecks.one (show rest store 365 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame366 : portion store 366 1 := (portion.one (i:=366) (n:=1) (tailChecks.one (show rest store 366 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame367 : portion store 367 1 := (portion.one (i:=367) (n:=1) (tailChecks.one (show rest store 367 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame368 : portion store 368 1 := (portion.one (i:=368) (n:=1) (tailChecks.one (show rest store 368 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame369 : portion store 369 1 := (portion.one (i:=369) (n:=1) (tailChecks.one (show rest store 369 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame370 : portion store 370 1 := (portion.one (i:=370) (n:=1) (tailChecks.one (show rest store 370 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame371 : portion store 371 1 := (portion.one (i:=371) (n:=1) (tailChecks.one (show rest store 371 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame372 : portion store 372 1 := (portion.one (i:=372) (n:=1) (tailChecks.one (show rest store 372 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame373 : portion store 373 1 := (portion.one (i:=373) (n:=1) (tailChecks.one (show rest store 373 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame374 : portion store 374 1 := (portion.one (i:=374) (n:=1) (tailChecks.one (show rest store 374 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame375 : portion store 375 1 := (portion.one (i:=375) (n:=1) (tailChecks.one (show rest store 375 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame376 : portion store 376 1 := (portion.one (i:=376) (n:=1) (tailChecks.one (show rest store 376 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame377 : portion store 377 1 := (portion.one (i:=377) (n:=1) (tailChecks.one (show rest store 377 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame378 : portion store 378 1 := (portion.one (i:=378) (n:=1) (tailChecks.one (show rest store 378 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame379 : portion store 379 1 := (portion.one (i:=379) (n:=1) (tailChecks.one (show rest store 379 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame380 : portion store 380 1 := (portion.one (i:=380) (n:=1) (tailChecks.one (show rest store 380 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame381 : portion store 381 1 := (portion.one (i:=381) (n:=1) (tailChecks.one (show rest store 381 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece382_0_0 : rest store 382 0 0 = true := by decide +kernel
private theorem piece382_1_0 : rest store 382 1 0 = true := by decide +kernel
private theorem frame382 : portion store 382 1 := (portion.one (i:=382) (n:=2) (tailChecks.join
(tailChecks.one piece382_0_0)
(tailChecks.one piece382_1_0)) (by decide +kernel))
private theorem piece383_0_0 : rest store 383 0 0 = true := by decide +kernel
private theorem piece383_1_0 : rest store 383 1 0 = true := by decide +kernel
private theorem frame383 : portion store 383 1 := (portion.one (i:=383) (n:=2) (tailChecks.join
(tailChecks.one piece383_0_0)
(tailChecks.one piece383_1_0)) (by decide +kernel))
private theorem frame384 : portion store 384 1 := (portion.one (i:=384) (n:=1) (tailChecks.one (show rest store 384 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame385 : portion store 385 1 := (portion.one (i:=385) (n:=1) (tailChecks.one (show rest store 385 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame386 : portion store 386 1 := (portion.one (i:=386) (n:=1) (tailChecks.one (show rest store 386 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame387 : portion store 387 1 := (portion.one (i:=387) (n:=1) (tailChecks.one (show rest store 387 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame388 : portion store 388 1 := (portion.one (i:=388) (n:=1) (tailChecks.one (show rest store 388 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame389 : portion store 389 1 := (portion.one (i:=389) (n:=1) (tailChecks.one (show rest store 389 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece390_0_0 : rest store 390 0 0 = true := by decide +kernel
private theorem piece390_1_0 : rest store 390 1 0 = true := by decide +kernel
private theorem piece390_2_0 : rest store 390 2 0 = true := by decide +kernel
private theorem frame390 : portion store 390 1 := (portion.one (i:=390) (n:=3) (tailChecks.join
(tailChecks.one piece390_0_0)
(tailChecks.join
(tailChecks.one piece390_1_0)
(tailChecks.one piece390_2_0))) (by decide +kernel))
private theorem piece391_0_0 : rest store 391 0 0 = true := by decide +kernel
private theorem piece391_1_0 : rest store 391 1 0 = true := by decide +kernel
private theorem piece391_2_0 : rest store 391 2 0 = true := by decide +kernel
private theorem frame391 : portion store 391 1 := (portion.one (i:=391) (n:=3) (tailChecks.join
(tailChecks.one piece391_0_0)
(tailChecks.join
(tailChecks.one piece391_1_0)
(tailChecks.one piece391_2_0))) (by decide +kernel))
private theorem piece392_0_0 : rest store 392 0 0 = true := by decide +kernel
private theorem piece392_1_0 : rest store 392 1 0 = true := by decide +kernel
private theorem piece392_2_0 : rest store 392 2 0 = true := by decide +kernel
private theorem frame392 : portion store 392 1 := (portion.one (i:=392) (n:=3) (tailChecks.join
(tailChecks.one piece392_0_0)
(tailChecks.join
(tailChecks.one piece392_1_0)
(tailChecks.one piece392_2_0))) (by decide +kernel))
theorem part9 : portion store 280 113 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame280
(portion.join
frame281
frame282))
(portion.join
(portion.join
frame283
frame284)
(portion.join
frame285
frame286)))
(portion.join
(portion.join
frame287
(portion.join
frame288
frame289))
(portion.join
(portion.join
frame290
frame291)
(portion.join
frame292
frame293))))
(portion.join
(portion.join
(portion.join
frame294
(portion.join
frame295
frame296))
(portion.join
(portion.join
frame297
frame298)
(portion.join
frame299
frame300)))
(portion.join
(portion.join
frame301
(portion.join
frame302
frame303))
(portion.join
(portion.join
frame304
frame305)
(portion.join
frame306
frame307)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame308
(portion.join
frame309
frame310))
(portion.join
(portion.join
frame311
frame312)
(portion.join
frame313
frame314)))
(portion.join
(portion.join
frame315
(portion.join
frame316
frame317))
(portion.join
(portion.join
frame318
frame319)
(portion.join
frame320
frame321))))
(portion.join
(portion.join
(portion.join
frame322
(portion.join
frame323
frame324))
(portion.join
(portion.join
frame325
frame326)
(portion.join
frame327
frame328)))
(portion.join
(portion.join
frame329
(portion.join
frame330
frame331))
(portion.join
(portion.join
frame332
frame333)
(portion.join
frame334
frame335))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame336
(portion.join
frame337
frame338))
(portion.join
(portion.join
frame339
frame340)
(portion.join
frame341
frame342)))
(portion.join
(portion.join
frame343
(portion.join
frame344
frame345))
(portion.join
(portion.join
frame346
frame347)
(portion.join
frame348
frame349))))
(portion.join
(portion.join
(portion.join
frame350
(portion.join
frame351
frame352))
(portion.join
(portion.join
frame353
frame354)
(portion.join
frame355
frame356)))
(portion.join
(portion.join
frame357
(portion.join
frame358
frame359))
(portion.join
(portion.join
frame360
frame361)
(portion.join
frame362
frame363)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame364
(portion.join
frame365
frame366))
(portion.join
(portion.join
frame367
frame368)
(portion.join
frame369
frame370)))
(portion.join
(portion.join
frame371
(portion.join
frame372
frame373))
(portion.join
(portion.join
frame374
frame375)
(portion.join
frame376
frame377))))
(portion.join
(portion.join
(portion.join
frame378
(portion.join
frame379
frame380))
(portion.join
(portion.join
frame381
frame382)
(portion.join
frame383
frame384)))
(portion.join
(portion.join
(portion.join
frame385
frame386)
(portion.join
frame387
frame388))
(portion.join
(portion.join
frame389
frame390)
(portion.join
frame391
frame392)))))))
end SquareFreeLists.QueryBatch
