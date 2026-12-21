module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece1275_0_0 : part store 1275 0 0 145 = true := by decide +kernel
private theorem piece1275_0_145 : part store 1275 0 145 145 = true := by decide +kernel
private theorem piece1275_0_290 : rest store 1275 0 290 = true := by decide +kernel
private theorem piece1275_1_0 : part store 1275 1 0 145 = true := by decide +kernel
private theorem piece1275_1_145 : part store 1275 1 145 145 = true := by decide +kernel
private theorem piece1275_1_290 : rest store 1275 1 290 = true := by decide +kernel
private theorem frame1275 : portion store 1275 1 := (portion.one (i:=1275) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece1275_0_0
(rest.prepend (a:=145) (n:=145) piece1275_0_145
piece1275_0_290)))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece1275_1_0
(rest.prepend (a:=145) (n:=145) piece1275_1_145
piece1275_1_290)))) (by decide +kernel))
private theorem piece1276_0_0 : part store 1276 0 0 142 = true := by decide +kernel
private theorem piece1276_0_142 : part store 1276 0 142 142 = true := by decide +kernel
private theorem piece1276_0_284 : part store 1276 0 284 142 = true := by decide +kernel
private theorem piece1276_0_426 : rest store 1276 0 426 = true := by decide +kernel
private theorem piece1276_1_0 : part store 1276 1 0 142 = true := by decide +kernel
private theorem piece1276_1_142 : part store 1276 1 142 142 = true := by decide +kernel
private theorem piece1276_1_284 : part store 1276 1 284 142 = true := by decide +kernel
private theorem piece1276_1_426 : rest store 1276 1 426 = true := by decide +kernel
private theorem frame1276 : portion store 1276 1 := (portion.one (i:=1276) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=142) piece1276_0_0
(rest.prepend (a:=142) (n:=142) piece1276_0_142
(rest.prepend (a:=284) (n:=142) piece1276_0_284
piece1276_0_426))))
(tailChecks.one (rest.prepend (a:=0) (n:=142) piece1276_1_0
(rest.prepend (a:=142) (n:=142) piece1276_1_142
(rest.prepend (a:=284) (n:=142) piece1276_1_284
piece1276_1_426))))) (by decide +kernel))
private theorem piece1277_0_0 : part store 1277 0 0 152 = true := by decide +kernel
private theorem piece1277_0_152 : rest store 1277 0 152 = true := by decide +kernel
private theorem piece1277_1_0 : part store 1277 1 0 152 = true := by decide +kernel
private theorem piece1277_1_152 : rest store 1277 1 152 = true := by decide +kernel
private theorem frame1277 : portion store 1277 1 := (portion.one (i:=1277) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=152) piece1277_0_0
piece1277_0_152))
(tailChecks.one (rest.prepend (a:=0) (n:=152) piece1277_1_0
piece1277_1_152))) (by decide +kernel))
private theorem piece1278_0_0 : rest store 1278 0 0 = true := by decide +kernel
private theorem piece1278_1_0 : rest store 1278 1 0 = true := by decide +kernel
private theorem frame1278 : portion store 1278 1 := (portion.one (i:=1278) (n:=2) (tailChecks.join
(tailChecks.one piece1278_0_0)
(tailChecks.one piece1278_1_0)) (by decide +kernel))
private theorem frame1279 : portion store 1279 1 := (portion.one (i:=1279) (n:=1) (tailChecks.one (show rest store 1279 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1280 : portion store 1280 1 := (portion.one (i:=1280) (n:=1) (tailChecks.one (show rest store 1280 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1281 : portion store 1281 1 := (portion.one (i:=1281) (n:=1) (tailChecks.one (show rest store 1281 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1282_0_0 : part store 1282 0 0 145 = true := by decide +kernel
private theorem piece1282_0_145 : part store 1282 0 145 145 = true := by decide +kernel
private theorem piece1282_0_290 : rest store 1282 0 290 = true := by decide +kernel
private theorem piece1282_1_0 : part store 1282 1 0 145 = true := by decide +kernel
private theorem piece1282_1_145 : part store 1282 1 145 145 = true := by decide +kernel
private theorem piece1282_1_290 : rest store 1282 1 290 = true := by decide +kernel
private theorem frame1282 : portion store 1282 1 := (portion.one (i:=1282) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece1282_0_0
(rest.prepend (a:=145) (n:=145) piece1282_0_145
piece1282_0_290)))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece1282_1_0
(rest.prepend (a:=145) (n:=145) piece1282_1_145
piece1282_1_290)))) (by decide +kernel))
private theorem piece1283_0_0 : part store 1283 0 0 142 = true := by decide +kernel
private theorem piece1283_0_142 : part store 1283 0 142 142 = true := by decide +kernel
private theorem piece1283_0_284 : part store 1283 0 284 142 = true := by decide +kernel
private theorem piece1283_0_426 : rest store 1283 0 426 = true := by decide +kernel
private theorem piece1283_1_0 : part store 1283 1 0 142 = true := by decide +kernel
private theorem piece1283_1_142 : part store 1283 1 142 142 = true := by decide +kernel
private theorem piece1283_1_284 : part store 1283 1 284 142 = true := by decide +kernel
private theorem piece1283_1_426 : rest store 1283 1 426 = true := by decide +kernel
private theorem frame1283 : portion store 1283 1 := (portion.one (i:=1283) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=142) piece1283_0_0
(rest.prepend (a:=142) (n:=142) piece1283_0_142
(rest.prepend (a:=284) (n:=142) piece1283_0_284
piece1283_0_426))))
(tailChecks.one (rest.prepend (a:=0) (n:=142) piece1283_1_0
(rest.prepend (a:=142) (n:=142) piece1283_1_142
(rest.prepend (a:=284) (n:=142) piece1283_1_284
piece1283_1_426))))) (by decide +kernel))
private theorem frame1284 : portion store 1284 1 := (portion.one (i:=1284) (n:=1) (tailChecks.one (show rest store 1284 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1285_0_0 : part store 1285 0 0 150 = true := by decide +kernel
private theorem piece1285_0_150 : rest store 1285 0 150 = true := by decide +kernel
private theorem frame1285 : portion store 1285 1 := (portion.one (i:=1285) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1285_0_0
piece1285_0_150)) (by decide +kernel))
private theorem frame1286 : portion store 1286 1 := (portion.one (i:=1286) (n:=1) (tailChecks.one (show rest store 1286 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1287 : portion store 1287 1 := (portion.one (i:=1287) (n:=1) (tailChecks.one (show rest store 1287 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1288 : portion store 1288 1 := (portion.one (i:=1288) (n:=1) (tailChecks.one (show rest store 1288 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1289_0_0 : part store 1289 0 0 142 = true := by decide +kernel
private theorem piece1289_0_142 : part store 1289 0 142 142 = true := by decide +kernel
private theorem piece1289_0_284 : part store 1289 0 284 142 = true := by decide +kernel
private theorem piece1289_0_426 : rest store 1289 0 426 = true := by decide +kernel
private theorem frame1289 : portion store 1289 1 := (portion.one (i:=1289) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1289_0_0
(rest.prepend (a:=142) (n:=142) piece1289_0_142
(rest.prepend (a:=284) (n:=142) piece1289_0_284
piece1289_0_426)))) (by decide +kernel))
private theorem piece1290_0_0 : part store 1290 0 0 152 = true := by decide +kernel
private theorem piece1290_0_152 : rest store 1290 0 152 = true := by decide +kernel
private theorem frame1290 : portion store 1290 1 := (portion.one (i:=1290) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece1290_0_0
piece1290_0_152)) (by decide +kernel))
private theorem frame1291 : portion store 1291 1 := (portion.one (i:=1291) (n:=1) (tailChecks.one (show rest store 1291 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1292 : portion store 1292 1 := (portion.one (i:=1292) (n:=1) (tailChecks.one (show rest store 1292 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1293 : portion store 1293 1 := (portion.one (i:=1293) (n:=1) (tailChecks.one (show rest store 1293 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1294 : portion store 1294 1 := (portion.one (i:=1294) (n:=1) (tailChecks.one (show rest store 1294 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1295_0_0 : part store 1295 0 0 145 = true := by decide +kernel
private theorem piece1295_0_145 : part store 1295 0 145 145 = true := by decide +kernel
private theorem piece1295_0_290 : rest store 1295 0 290 = true := by decide +kernel
private theorem frame1295 : portion store 1295 1 := (portion.one (i:=1295) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1295_0_0
(rest.prepend (a:=145) (n:=145) piece1295_0_145
piece1295_0_290))) (by decide +kernel))
private theorem frame1296 : portion store 1296 1 := (portion.one (i:=1296) (n:=1) (tailChecks.one (show rest store 1296 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1297_0_0 : part store 1297 0 0 140 = true := by decide +kernel
private theorem piece1297_0_140 : part store 1297 0 140 141 = true := by decide +kernel
private theorem piece1297_0_281 : rest store 1297 0 281 = true := by decide +kernel
private theorem frame1297 : portion store 1297 1 := (portion.one (i:=1297) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece1297_0_0
(rest.prepend (a:=140) (n:=141) piece1297_0_140
piece1297_0_281))) (by decide +kernel))
private theorem piece1298_0_0 : part store 1298 0 0 142 = true := by decide +kernel
private theorem piece1298_0_142 : part store 1298 0 142 142 = true := by decide +kernel
private theorem piece1298_0_284 : part store 1298 0 284 142 = true := by decide +kernel
private theorem piece1298_0_426 : rest store 1298 0 426 = true := by decide +kernel
private theorem frame1298 : portion store 1298 1 := (portion.one (i:=1298) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1298_0_0
(rest.prepend (a:=142) (n:=142) piece1298_0_142
(rest.prepend (a:=284) (n:=142) piece1298_0_284
piece1298_0_426)))) (by decide +kernel))
private theorem piece1299_0_0 : part store 1299 0 0 150 = true := by decide +kernel
private theorem piece1299_0_150 : rest store 1299 0 150 = true := by decide +kernel
private theorem frame1299 : portion store 1299 1 := (portion.one (i:=1299) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1299_0_0
piece1299_0_150)) (by decide +kernel))
private theorem frame1300 : portion store 1300 1 := (portion.one (i:=1300) (n:=1) (tailChecks.one (show rest store 1300 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1301 : portion store 1301 1 := (portion.one (i:=1301) (n:=1) (tailChecks.one (show rest store 1301 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1302 : portion store 1302 1 := (portion.one (i:=1302) (n:=1) (tailChecks.one (show rest store 1302 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1303 : portion store 1303 1 := (portion.one (i:=1303) (n:=1) (tailChecks.one (show rest store 1303 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1304_0_0 : part store 1304 0 0 142 = true := by decide +kernel
private theorem piece1304_0_142 : part store 1304 0 142 142 = true := by decide +kernel
private theorem piece1304_0_284 : part store 1304 0 284 142 = true := by decide +kernel
private theorem piece1304_0_426 : rest store 1304 0 426 = true := by decide +kernel
private theorem frame1304 : portion store 1304 1 := (portion.one (i:=1304) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1304_0_0
(rest.prepend (a:=142) (n:=142) piece1304_0_142
(rest.prepend (a:=284) (n:=142) piece1304_0_284
piece1304_0_426)))) (by decide +kernel))
private theorem piece1305_0_0 : part store 1305 0 0 150 = true := by decide +kernel
private theorem piece1305_0_150 : rest store 1305 0 150 = true := by decide +kernel
private theorem frame1305 : portion store 1305 1 := (portion.one (i:=1305) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1305_0_0
piece1305_0_150)) (by decide +kernel))
private theorem frame1306 : portion store 1306 1 := (portion.one (i:=1306) (n:=1) (tailChecks.one (show rest store 1306 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1307 : portion store 1307 1 := (portion.one (i:=1307) (n:=1) (tailChecks.one (show rest store 1307 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1308 : portion store 1308 1 := (portion.one (i:=1308) (n:=1) (tailChecks.one (show rest store 1308 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1309 : portion store 1309 1 := (portion.one (i:=1309) (n:=1) (tailChecks.one (show rest store 1309 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1310 : portion store 1310 1 := (portion.one (i:=1310) (n:=1) (tailChecks.one (show rest store 1310 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1311 : portion store 1311 1 := (portion.one (i:=1311) (n:=1) (tailChecks.one (show rest store 1311 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1312 : portion store 1312 1 := (portion.one (i:=1312) (n:=1) (tailChecks.one (show rest store 1312 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1313 : portion store 1313 1 := (portion.one (i:=1313) (n:=1) (tailChecks.one (show rest store 1313 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1314 : portion store 1314 1 := (portion.one (i:=1314) (n:=1) (tailChecks.one (show rest store 1314 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1315 : portion store 1315 1 := (portion.one (i:=1315) (n:=1) (tailChecks.one (show rest store 1315 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1316 : portion store 1316 1 := (portion.one (i:=1316) (n:=1) (tailChecks.one (show rest store 1316 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1317 : portion store 1317 1 := (portion.one (i:=1317) (n:=1) (tailChecks.one (show rest store 1317 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1318 : portion store 1318 1 := (portion.one (i:=1318) (n:=1) (tailChecks.one (show rest store 1318 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1319 : portion store 1319 1 := (portion.one (i:=1319) (n:=1) (tailChecks.one (show rest store 1319 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1320_0_0 : part store 1320 0 0 85 = true := by decide +kernel
private theorem piece1320_0_85 : rest store 1320 0 85 = true := by decide +kernel
private theorem frame1320 : portion store 1320 1 := (portion.one (i:=1320) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece1320_0_0
piece1320_0_85)) (by decide +kernel))
private theorem frame1321 : portion store 1321 1 := (portion.one (i:=1321) (n:=1) (tailChecks.one (show rest store 1321 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1322 : portion store 1322 1 := (portion.one (i:=1322) (n:=1) (tailChecks.one (show rest store 1322 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1323_0_0 : part store 1323 0 0 117 = true := by decide +kernel
private theorem piece1323_0_117 : rest store 1323 0 117 = true := by decide +kernel
private theorem frame1323 : portion store 1323 1 := (portion.one (i:=1323) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=117) piece1323_0_0
piece1323_0_117)) (by decide +kernel))
private theorem piece1324_0_0 : part store 1324 0 0 139 = true := by decide +kernel
private theorem piece1324_0_139 : part store 1324 0 139 139 = true := by decide +kernel
private theorem piece1324_0_278 : part store 1324 0 278 139 = true := by decide +kernel
private theorem piece1324_0_417 : rest store 1324 0 417 = true := by decide +kernel
private theorem frame1324 : portion store 1324 1 := (portion.one (i:=1324) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=139) piece1324_0_0
(rest.prepend (a:=139) (n:=139) piece1324_0_139
(rest.prepend (a:=278) (n:=139) piece1324_0_278
piece1324_0_417)))) (by decide +kernel))
private theorem piece1325_0_0 : part store 1325 0 0 111 = true := by decide +kernel
private theorem piece1325_0_111 : rest store 1325 0 111 = true := by decide +kernel
private theorem frame1325 : portion store 1325 1 := (portion.one (i:=1325) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=111) piece1325_0_0
piece1325_0_111)) (by decide +kernel))
private theorem frame1326 : portion store 1326 1 := (portion.one (i:=1326) (n:=1) (tailChecks.one (show rest store 1326 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1327 : portion store 1327 1 := (portion.one (i:=1327) (n:=1) (tailChecks.one (show rest store 1327 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1328 : portion store 1328 1 := (portion.one (i:=1328) (n:=1) (tailChecks.one (show rest store 1328 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1329 : portion store 1329 1 := (portion.one (i:=1329) (n:=1) (tailChecks.one (show rest store 1329 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1330 : portion store 1330 1 := (portion.one (i:=1330) (n:=1) (tailChecks.one (show rest store 1330 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1331 : portion store 1331 1 := (portion.one (i:=1331) (n:=1) (tailChecks.one (show rest store 1331 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1332 : portion store 1332 1 := (portion.one (i:=1332) (n:=1) (tailChecks.one (show rest store 1332 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1333 : portion store 1333 1 := (portion.one (i:=1333) (n:=1) (tailChecks.one (show rest store 1333 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1334 : portion store 1334 1 := (portion.one (i:=1334) (n:=1) (tailChecks.one (show rest store 1334 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1335 : portion store 1335 1 := (portion.one (i:=1335) (n:=1) (tailChecks.one (show rest store 1335 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1336 : portion store 1336 1 := (portion.one (i:=1336) (n:=1) (tailChecks.one (show rest store 1336 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1337 : portion store 1337 1 := (portion.one (i:=1337) (n:=1) (tailChecks.one (show rest store 1337 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1338 : portion store 1338 1 := (portion.one (i:=1338) (n:=1) (tailChecks.one (show rest store 1338 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1339 : portion store 1339 1 := (portion.one (i:=1339) (n:=1) (tailChecks.one (show rest store 1339 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1340 : portion store 1340 1 := (portion.one (i:=1340) (n:=1) (tailChecks.one (show rest store 1340 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1341 : portion store 1341 1 := (portion.one (i:=1341) (n:=1) (tailChecks.one (show rest store 1341 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1342 : portion store 1342 1 := (portion.one (i:=1342) (n:=1) (tailChecks.one (show rest store 1342 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1343 : portion store 1343 1 := (portion.one (i:=1343) (n:=1) (tailChecks.one (show rest store 1343 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1344_0_0 : part store 1344 0 0 152 = true := by decide +kernel
private theorem piece1344_0_152 : rest store 1344 0 152 = true := by decide +kernel
private theorem frame1344 : portion store 1344 1 := (portion.one (i:=1344) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece1344_0_0
piece1344_0_152)) (by decide +kernel))
private theorem piece1345_0_0 : part store 1345 0 0 139 = true := by decide +kernel
private theorem piece1345_0_139 : part store 1345 0 139 139 = true := by decide +kernel
private theorem piece1345_0_278 : part store 1345 0 278 139 = true := by decide +kernel
private theorem piece1345_0_417 : rest store 1345 0 417 = true := by decide +kernel
private theorem frame1345 : portion store 1345 1 := (portion.one (i:=1345) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=139) piece1345_0_0
(rest.prepend (a:=139) (n:=139) piece1345_0_139
(rest.prepend (a:=278) (n:=139) piece1345_0_278
piece1345_0_417)))) (by decide +kernel))
private theorem piece1346_0_0 : part store 1346 0 0 150 = true := by decide +kernel
private theorem piece1346_0_150 : rest store 1346 0 150 = true := by decide +kernel
private theorem frame1346 : portion store 1346 1 := (portion.one (i:=1346) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1346_0_0
piece1346_0_150)) (by decide +kernel))
private theorem frame1347 : portion store 1347 1 := (portion.one (i:=1347) (n:=1) (tailChecks.one (show rest store 1347 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1348 : portion store 1348 1 := (portion.one (i:=1348) (n:=1) (tailChecks.one (show rest store 1348 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1349 : portion store 1349 1 := (portion.one (i:=1349) (n:=1) (tailChecks.one (show rest store 1349 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1350 : portion store 1350 1 := (portion.one (i:=1350) (n:=1) (tailChecks.one (show rest store 1350 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1351_0_0 : part store 1351 0 0 141 = true := by decide +kernel
private theorem piece1351_0_141 : part store 1351 0 141 141 = true := by decide +kernel
private theorem piece1351_0_282 : rest store 1351 0 282 = true := by decide +kernel
private theorem frame1351 : portion store 1351 1 := (portion.one (i:=1351) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1351_0_0
(rest.prepend (a:=141) (n:=141) piece1351_0_141
piece1351_0_282))) (by decide +kernel))
private theorem piece1352_0_0 : part store 1352 0 0 139 = true := by decide +kernel
private theorem piece1352_0_139 : part store 1352 0 139 139 = true := by decide +kernel
private theorem piece1352_0_278 : part store 1352 0 278 139 = true := by decide +kernel
private theorem piece1352_0_417 : rest store 1352 0 417 = true := by decide +kernel
private theorem frame1352 : portion store 1352 1 := (portion.one (i:=1352) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=139) piece1352_0_0
(rest.prepend (a:=139) (n:=139) piece1352_0_139
(rest.prepend (a:=278) (n:=139) piece1352_0_278
piece1352_0_417)))) (by decide +kernel))
private theorem piece1353_0_0 : part store 1353 0 0 85 = true := by decide +kernel
private theorem piece1353_0_85 : rest store 1353 0 85 = true := by decide +kernel
private theorem frame1353 : portion store 1353 1 := (portion.one (i:=1353) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece1353_0_0
piece1353_0_85)) (by decide +kernel))
private theorem frame1354 : portion store 1354 1 := (portion.one (i:=1354) (n:=1) (tailChecks.one (show rest store 1354 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1355 : portion store 1355 1 := (portion.one (i:=1355) (n:=1) (tailChecks.one (show rest store 1355 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1356 : portion store 1356 1 := (portion.one (i:=1356) (n:=1) (tailChecks.one (show rest store 1356 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1357 : portion store 1357 1 := (portion.one (i:=1357) (n:=1) (tailChecks.one (show rest store 1357 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1358 : portion store 1358 1 := (portion.one (i:=1358) (n:=1) (tailChecks.one (show rest store 1358 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1359 : portion store 1359 1 := (portion.one (i:=1359) (n:=1) (tailChecks.one (show rest store 1359 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1360 : portion store 1360 1 := (portion.one (i:=1360) (n:=1) (tailChecks.one (show rest store 1360 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1361 : portion store 1361 1 := (portion.one (i:=1361) (n:=1) (tailChecks.one (show rest store 1361 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1362_0_0 : part store 1362 0 0 145 = true := by decide +kernel
private theorem piece1362_0_145 : part store 1362 0 145 145 = true := by decide +kernel
private theorem piece1362_0_290 : rest store 1362 0 290 = true := by decide +kernel
private theorem frame1362 : portion store 1362 1 := (portion.one (i:=1362) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1362_0_0
(rest.prepend (a:=145) (n:=145) piece1362_0_145
piece1362_0_290))) (by decide +kernel))
private theorem piece1363_0_0 : part store 1363 0 0 142 = true := by decide +kernel
private theorem piece1363_0_142 : part store 1363 0 142 142 = true := by decide +kernel
private theorem piece1363_0_284 : part store 1363 0 284 142 = true := by decide +kernel
private theorem piece1363_0_426 : rest store 1363 0 426 = true := by decide +kernel
private theorem frame1363 : portion store 1363 1 := (portion.one (i:=1363) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1363_0_0
(rest.prepend (a:=142) (n:=142) piece1363_0_142
(rest.prepend (a:=284) (n:=142) piece1363_0_284
piece1363_0_426)))) (by decide +kernel))
private theorem piece1364_0_0 : part store 1364 0 0 129 = true := by decide +kernel
private theorem piece1364_0_129 : rest store 1364 0 129 = true := by decide +kernel
private theorem frame1364 : portion store 1364 1 := (portion.one (i:=1364) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=129) piece1364_0_0
piece1364_0_129)) (by decide +kernel))
private theorem frame1365 : portion store 1365 1 := (portion.one (i:=1365) (n:=1) (tailChecks.one (show rest store 1365 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1366 : portion store 1366 1 := (portion.one (i:=1366) (n:=1) (tailChecks.one (show rest store 1366 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1367 : portion store 1367 1 := (portion.one (i:=1367) (n:=1) (tailChecks.one (show rest store 1367 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1368 : portion store 1368 1 := (portion.one (i:=1368) (n:=1) (tailChecks.one (show rest store 1368 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1369 : portion store 1369 1 := (portion.one (i:=1369) (n:=1) (tailChecks.one (show rest store 1369 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1370_0_0 : part store 1370 0 0 132 = true := by decide +kernel
private theorem piece1370_0_132 : part store 1370 0 132 133 = true := by decide +kernel
private theorem piece1370_0_265 : rest store 1370 0 265 = true := by decide +kernel
private theorem frame1370 : portion store 1370 1 := (portion.one (i:=1370) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece1370_0_0
(rest.prepend (a:=132) (n:=133) piece1370_0_132
piece1370_0_265))) (by decide +kernel))
private theorem piece1371_0_0 : part store 1371 0 0 142 = true := by decide +kernel
private theorem piece1371_0_142 : part store 1371 0 142 142 = true := by decide +kernel
private theorem piece1371_0_284 : part store 1371 0 284 142 = true := by decide +kernel
private theorem piece1371_0_426 : rest store 1371 0 426 = true := by decide +kernel
private theorem frame1371 : portion store 1371 1 := (portion.one (i:=1371) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1371_0_0
(rest.prepend (a:=142) (n:=142) piece1371_0_142
(rest.prepend (a:=284) (n:=142) piece1371_0_284
piece1371_0_426)))) (by decide +kernel))
private theorem piece1372_0_0 : part store 1372 0 0 150 = true := by decide +kernel
private theorem piece1372_0_150 : rest store 1372 0 150 = true := by decide +kernel
private theorem frame1372 : portion store 1372 1 := (portion.one (i:=1372) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1372_0_0
piece1372_0_150)) (by decide +kernel))
private theorem frame1373 : portion store 1373 1 := (portion.one (i:=1373) (n:=1) (tailChecks.one (show rest store 1373 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1374 : portion store 1374 1 := (portion.one (i:=1374) (n:=1) (tailChecks.one (show rest store 1374 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1375 : portion store 1375 1 := (portion.one (i:=1375) (n:=1) (tailChecks.one (show rest store 1375 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1376 : portion store 1376 1 := (portion.one (i:=1376) (n:=1) (tailChecks.one (show rest store 1376 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1377_0_0 : part store 1377 0 0 141 = true := by decide +kernel
private theorem piece1377_0_141 : part store 1377 0 141 141 = true := by decide +kernel
private theorem piece1377_0_282 : rest store 1377 0 282 = true := by decide +kernel
private theorem frame1377 : portion store 1377 1 := (portion.one (i:=1377) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1377_0_0
(rest.prepend (a:=141) (n:=141) piece1377_0_141
piece1377_0_282))) (by decide +kernel))
private theorem piece1378_0_0 : part store 1378 0 0 145 = true := by decide +kernel
private theorem piece1378_0_145 : part store 1378 0 145 145 = true := by decide +kernel
private theorem piece1378_0_290 : rest store 1378 0 290 = true := by decide +kernel
private theorem frame1378 : portion store 1378 1 := (portion.one (i:=1378) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1378_0_0
(rest.prepend (a:=145) (n:=145) piece1378_0_145
piece1378_0_290))) (by decide +kernel))
private theorem piece1379_0_0 : part store 1379 0 0 142 = true := by decide +kernel
private theorem piece1379_0_142 : part store 1379 0 142 142 = true := by decide +kernel
private theorem piece1379_0_284 : part store 1379 0 284 142 = true := by decide +kernel
private theorem piece1379_0_426 : rest store 1379 0 426 = true := by decide +kernel
private theorem frame1379 : portion store 1379 1 := (portion.one (i:=1379) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1379_0_0
(rest.prepend (a:=142) (n:=142) piece1379_0_142
(rest.prepend (a:=284) (n:=142) piece1379_0_284
piece1379_0_426)))) (by decide +kernel))
private theorem piece1380_0_0 : part store 1380 0 0 152 = true := by decide +kernel
private theorem piece1380_0_152 : rest store 1380 0 152 = true := by decide +kernel
private theorem frame1380 : portion store 1380 1 := (portion.one (i:=1380) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece1380_0_0
piece1380_0_152)) (by decide +kernel))
private theorem frame1381 : portion store 1381 1 := (portion.one (i:=1381) (n:=1) (tailChecks.one (show rest store 1381 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1382 : portion store 1382 1 := (portion.one (i:=1382) (n:=1) (tailChecks.one (show rest store 1382 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1383 : portion store 1383 1 := (portion.one (i:=1383) (n:=1) (tailChecks.one (show rest store 1383 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1384 : portion store 1384 1 := (portion.one (i:=1384) (n:=1) (tailChecks.one (show rest store 1384 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1385 : portion store 1385 1 := (portion.one (i:=1385) (n:=1) (tailChecks.one (show rest store 1385 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1386_0_0 : part store 1386 0 0 123 = true := by decide +kernel
private theorem piece1386_0_123 : rest store 1386 0 123 = true := by decide +kernel
private theorem frame1386 : portion store 1386 1 := (portion.one (i:=1386) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=123) piece1386_0_0
piece1386_0_123)) (by decide +kernel))
private theorem piece1387_0_0 : part store 1387 0 0 136 = true := by decide +kernel
private theorem piece1387_0_136 : part store 1387 0 136 137 = true := by decide +kernel
private theorem piece1387_0_273 : part store 1387 0 273 137 = true := by decide +kernel
private theorem piece1387_0_410 : rest store 1387 0 410 = true := by decide +kernel
private theorem frame1387 : portion store 1387 1 := (portion.one (i:=1387) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=136) piece1387_0_0
(rest.prepend (a:=136) (n:=137) piece1387_0_136
(rest.prepend (a:=273) (n:=137) piece1387_0_273
piece1387_0_410)))) (by decide +kernel))
theorem part17 : portion store 1275 113 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1275
(portion.join
frame1276
frame1277))
(portion.join
(portion.join
frame1278
frame1279)
(portion.join
frame1280
frame1281)))
(portion.join
(portion.join
frame1282
(portion.join
frame1283
frame1284))
(portion.join
(portion.join
frame1285
frame1286)
(portion.join
frame1287
frame1288))))
(portion.join
(portion.join
(portion.join
frame1289
(portion.join
frame1290
frame1291))
(portion.join
(portion.join
frame1292
frame1293)
(portion.join
frame1294
frame1295)))
(portion.join
(portion.join
frame1296
(portion.join
frame1297
frame1298))
(portion.join
(portion.join
frame1299
frame1300)
(portion.join
frame1301
frame1302)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1303
(portion.join
frame1304
frame1305))
(portion.join
(portion.join
frame1306
frame1307)
(portion.join
frame1308
frame1309)))
(portion.join
(portion.join
frame1310
(portion.join
frame1311
frame1312))
(portion.join
(portion.join
frame1313
frame1314)
(portion.join
frame1315
frame1316))))
(portion.join
(portion.join
(portion.join
frame1317
(portion.join
frame1318
frame1319))
(portion.join
(portion.join
frame1320
frame1321)
(portion.join
frame1322
frame1323)))
(portion.join
(portion.join
frame1324
(portion.join
frame1325
frame1326))
(portion.join
(portion.join
frame1327
frame1328)
(portion.join
frame1329
frame1330))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1331
(portion.join
frame1332
frame1333))
(portion.join
(portion.join
frame1334
frame1335)
(portion.join
frame1336
frame1337)))
(portion.join
(portion.join
frame1338
(portion.join
frame1339
frame1340))
(portion.join
(portion.join
frame1341
frame1342)
(portion.join
frame1343
frame1344))))
(portion.join
(portion.join
(portion.join
frame1345
(portion.join
frame1346
frame1347))
(portion.join
(portion.join
frame1348
frame1349)
(portion.join
frame1350
frame1351)))
(portion.join
(portion.join
frame1352
(portion.join
frame1353
frame1354))
(portion.join
(portion.join
frame1355
frame1356)
(portion.join
frame1357
frame1358)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1359
(portion.join
frame1360
frame1361))
(portion.join
(portion.join
frame1362
frame1363)
(portion.join
frame1364
frame1365)))
(portion.join
(portion.join
frame1366
(portion.join
frame1367
frame1368))
(portion.join
(portion.join
frame1369
frame1370)
(portion.join
frame1371
frame1372))))
(portion.join
(portion.join
(portion.join
frame1373
(portion.join
frame1374
frame1375))
(portion.join
(portion.join
frame1376
frame1377)
(portion.join
frame1378
frame1379)))
(portion.join
(portion.join
(portion.join
frame1380
frame1381)
(portion.join
frame1382
frame1383))
(portion.join
(portion.join
frame1384
frame1385)
(portion.join
frame1386
frame1387)))))))
end SquareFreeLists.QueryBatch
