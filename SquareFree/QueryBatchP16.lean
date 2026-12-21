module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece1235_0_0 : part store 1235 0 0 142 = true := by decide +kernel
private theorem piece1235_0_142 : part store 1235 0 142 142 = true := by decide +kernel
private theorem piece1235_0_284 : part store 1235 0 284 142 = true := by decide +kernel
private theorem piece1235_0_426 : rest store 1235 0 426 = true := by decide +kernel
private theorem frame1235 : portion store 1235 1 := (portion.one (i:=1235) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1235_0_0
(rest.prepend (a:=142) (n:=142) piece1235_0_142
(rest.prepend (a:=284) (n:=142) piece1235_0_284
piece1235_0_426)))) (by decide +kernel))
private theorem piece1236_0_0 : part store 1236 0 0 150 = true := by decide +kernel
private theorem piece1236_0_150 : rest store 1236 0 150 = true := by decide +kernel
private theorem frame1236 : portion store 1236 1 := (portion.one (i:=1236) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1236_0_0
piece1236_0_150)) (by decide +kernel))
private theorem frame1237 : portion store 1237 1 := (portion.one (i:=1237) (n:=1) (tailChecks.one (show rest store 1237 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1238 : portion store 1238 1 := (portion.one (i:=1238) (n:=1) (tailChecks.one (show rest store 1238 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1239 : portion store 1239 1 := (portion.one (i:=1239) (n:=1) (tailChecks.one (show rest store 1239 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1240 : portion store 1240 1 := (portion.one (i:=1240) (n:=1) (tailChecks.one (show rest store 1240 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1241_0_0 : part store 1241 0 0 132 = true := by decide +kernel
private theorem piece1241_0_132 : part store 1241 0 132 133 = true := by decide +kernel
private theorem piece1241_0_265 : rest store 1241 0 265 = true := by decide +kernel
private theorem frame1241 : portion store 1241 1 := (portion.one (i:=1241) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece1241_0_0
(rest.prepend (a:=132) (n:=133) piece1241_0_132
piece1241_0_265))) (by decide +kernel))
private theorem piece1242_0_0 : part store 1242 0 0 142 = true := by decide +kernel
private theorem piece1242_0_142 : part store 1242 0 142 142 = true := by decide +kernel
private theorem piece1242_0_284 : part store 1242 0 284 142 = true := by decide +kernel
private theorem piece1242_0_426 : rest store 1242 0 426 = true := by decide +kernel
private theorem frame1242 : portion store 1242 1 := (portion.one (i:=1242) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1242_0_0
(rest.prepend (a:=142) (n:=142) piece1242_0_142
(rest.prepend (a:=284) (n:=142) piece1242_0_284
piece1242_0_426)))) (by decide +kernel))
private theorem piece1243_0_0 : part store 1243 0 0 152 = true := by decide +kernel
private theorem piece1243_0_152 : rest store 1243 0 152 = true := by decide +kernel
private theorem piece1243_1_0 : part store 1243 1 0 152 = true := by decide +kernel
private theorem piece1243_1_152 : rest store 1243 1 152 = true := by decide +kernel
private theorem frame1243 : portion store 1243 1 := (portion.one (i:=1243) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=152) piece1243_0_0
piece1243_0_152))
(tailChecks.one (rest.prepend (a:=0) (n:=152) piece1243_1_0
piece1243_1_152))) (by decide +kernel))
private theorem piece1244_0_0 : rest store 1244 0 0 = true := by decide +kernel
private theorem piece1244_1_0 : rest store 1244 1 0 = true := by decide +kernel
private theorem frame1244 : portion store 1244 1 := (portion.one (i:=1244) (n:=2) (tailChecks.join
(tailChecks.one piece1244_0_0)
(tailChecks.one piece1244_1_0)) (by decide +kernel))
private theorem frame1245 : portion store 1245 1 := (portion.one (i:=1245) (n:=1) (tailChecks.one (show rest store 1245 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1246 : portion store 1246 1 := (portion.one (i:=1246) (n:=1) (tailChecks.one (show rest store 1246 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1247 : portion store 1247 1 := (portion.one (i:=1247) (n:=1) (tailChecks.one (show rest store 1247 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1248 : portion store 1248 1 := (portion.one (i:=1248) (n:=1) (tailChecks.one (show rest store 1248 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1249_0_0 : part store 1249 0 0 132 = true := by decide +kernel
private theorem piece1249_0_132 : part store 1249 0 132 133 = true := by decide +kernel
private theorem piece1249_0_265 : rest store 1249 0 265 = true := by decide +kernel
private theorem frame1249 : portion store 1249 1 := (portion.one (i:=1249) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece1249_0_0
(rest.prepend (a:=132) (n:=133) piece1249_0_132
piece1249_0_265))) (by decide +kernel))
private theorem piece1250_0_0 : part store 1250 0 0 142 = true := by decide +kernel
private theorem piece1250_0_142 : part store 1250 0 142 142 = true := by decide +kernel
private theorem piece1250_0_284 : part store 1250 0 284 142 = true := by decide +kernel
private theorem piece1250_0_426 : rest store 1250 0 426 = true := by decide +kernel
private theorem frame1250 : portion store 1250 1 := (portion.one (i:=1250) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1250_0_0
(rest.prepend (a:=142) (n:=142) piece1250_0_142
(rest.prepend (a:=284) (n:=142) piece1250_0_284
piece1250_0_426)))) (by decide +kernel))
private theorem piece1251_0_0 : part store 1251 0 0 152 = true := by decide +kernel
private theorem piece1251_0_152 : rest store 1251 0 152 = true := by decide +kernel
private theorem frame1251 : portion store 1251 1 := (portion.one (i:=1251) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece1251_0_0
piece1251_0_152)) (by decide +kernel))
private theorem frame1252 : portion store 1252 1 := (portion.one (i:=1252) (n:=1) (tailChecks.one (show rest store 1252 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1253 : portion store 1253 1 := (portion.one (i:=1253) (n:=1) (tailChecks.one (show rest store 1253 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1254 : portion store 1254 1 := (portion.one (i:=1254) (n:=1) (tailChecks.one (show rest store 1254 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1255 : portion store 1255 1 := (portion.one (i:=1255) (n:=1) (tailChecks.one (show rest store 1255 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1256_0_0 : part store 1256 0 0 145 = true := by decide +kernel
private theorem piece1256_0_145 : part store 1256 0 145 145 = true := by decide +kernel
private theorem piece1256_0_290 : rest store 1256 0 290 = true := by decide +kernel
private theorem piece1256_1_0 : part store 1256 1 0 145 = true := by decide +kernel
private theorem piece1256_1_145 : part store 1256 1 145 145 = true := by decide +kernel
private theorem piece1256_1_290 : rest store 1256 1 290 = true := by decide +kernel
private theorem frame1256 : portion store 1256 1 := (portion.one (i:=1256) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece1256_0_0
(rest.prepend (a:=145) (n:=145) piece1256_0_145
piece1256_0_290)))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece1256_1_0
(rest.prepend (a:=145) (n:=145) piece1256_1_145
piece1256_1_290)))) (by decide +kernel))
private theorem piece1257_0_0 : part store 1257 0 0 145 = true := by decide +kernel
private theorem piece1257_0_145 : part store 1257 0 145 145 = true := by decide +kernel
private theorem piece1257_0_290 : rest store 1257 0 290 = true := by decide +kernel
private theorem piece1257_1_0 : part store 1257 1 0 145 = true := by decide +kernel
private theorem piece1257_1_145 : part store 1257 1 145 145 = true := by decide +kernel
private theorem piece1257_1_290 : rest store 1257 1 290 = true := by decide +kernel
private theorem frame1257 : portion store 1257 1 := (portion.one (i:=1257) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece1257_0_0
(rest.prepend (a:=145) (n:=145) piece1257_0_145
piece1257_0_290)))
(tailChecks.one (rest.prepend (a:=0) (n:=145) piece1257_1_0
(rest.prepend (a:=145) (n:=145) piece1257_1_145
piece1257_1_290)))) (by decide +kernel))
private theorem piece1258_0_0 : part store 1258 0 0 142 = true := by decide +kernel
private theorem piece1258_0_142 : part store 1258 0 142 142 = true := by decide +kernel
private theorem piece1258_0_284 : part store 1258 0 284 142 = true := by decide +kernel
private theorem piece1258_0_426 : rest store 1258 0 426 = true := by decide +kernel
private theorem piece1258_1_0 : part store 1258 1 0 142 = true := by decide +kernel
private theorem piece1258_1_142 : part store 1258 1 142 142 = true := by decide +kernel
private theorem piece1258_1_284 : part store 1258 1 284 142 = true := by decide +kernel
private theorem piece1258_1_426 : rest store 1258 1 426 = true := by decide +kernel
private theorem frame1258 : portion store 1258 1 := (portion.one (i:=1258) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=142) piece1258_0_0
(rest.prepend (a:=142) (n:=142) piece1258_0_142
(rest.prepend (a:=284) (n:=142) piece1258_0_284
piece1258_0_426))))
(tailChecks.one (rest.prepend (a:=0) (n:=142) piece1258_1_0
(rest.prepend (a:=142) (n:=142) piece1258_1_142
(rest.prepend (a:=284) (n:=142) piece1258_1_284
piece1258_1_426))))) (by decide +kernel))
private theorem piece1259_0_0 : part store 1259 0 0 152 = true := by decide +kernel
private theorem piece1259_0_152 : rest store 1259 0 152 = true := by decide +kernel
private theorem piece1259_1_0 : part store 1259 1 0 152 = true := by decide +kernel
private theorem piece1259_1_152 : rest store 1259 1 152 = true := by decide +kernel
private theorem piece1259_2_0 : part store 1259 2 0 152 = true := by decide +kernel
private theorem piece1259_2_152 : rest store 1259 2 152 = true := by decide +kernel
private theorem frame1259 : portion store 1259 1 := (portion.one (i:=1259) (n:=3) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=152) piece1259_0_0
piece1259_0_152))
(tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=152) piece1259_1_0
piece1259_1_152))
(tailChecks.one (rest.prepend (a:=0) (n:=152) piece1259_2_0
piece1259_2_152)))) (by decide +kernel))
private theorem piece1260_0_0 : rest store 1260 0 0 = true := by decide +kernel
private theorem piece1260_1_0 : rest store 1260 1 0 = true := by decide +kernel
private theorem piece1260_2_0 : rest store 1260 2 0 = true := by decide +kernel
private theorem frame1260 : portion store 1260 1 := (portion.one (i:=1260) (n:=3) (tailChecks.join
(tailChecks.one piece1260_0_0)
(tailChecks.join
(tailChecks.one piece1260_1_0)
(tailChecks.one piece1260_2_0))) (by decide +kernel))
private theorem frame1261 : portion store 1261 1 := (portion.one (i:=1261) (n:=1) (tailChecks.one (show rest store 1261 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1262 : portion store 1262 1 := (portion.one (i:=1262) (n:=1) (tailChecks.one (show rest store 1262 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1263_0_0 : rest store 1263 0 0 = true := by decide +kernel
private theorem piece1263_1_0 : rest store 1263 1 0 = true := by decide +kernel
private theorem frame1263 : portion store 1263 1 := (portion.one (i:=1263) (n:=2) (tailChecks.join
(tailChecks.one piece1263_0_0)
(tailChecks.one piece1263_1_0)) (by decide +kernel))
private theorem piece1264_0_0 : part store 1264 0 0 145 = true := by decide +kernel
private theorem piece1264_0_145 : part store 1264 0 145 145 = true := by decide +kernel
private theorem piece1264_0_290 : rest store 1264 0 290 = true := by decide +kernel
private theorem frame1264 : portion store 1264 1 := (portion.one (i:=1264) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1264_0_0
(rest.prepend (a:=145) (n:=145) piece1264_0_145
piece1264_0_290))) (by decide +kernel))
private theorem piece1265_0_0 : part store 1265 0 0 142 = true := by decide +kernel
private theorem piece1265_0_142 : part store 1265 0 142 142 = true := by decide +kernel
private theorem piece1265_0_284 : part store 1265 0 284 142 = true := by decide +kernel
private theorem piece1265_0_426 : rest store 1265 0 426 = true := by decide +kernel
private theorem frame1265 : portion store 1265 1 := (portion.one (i:=1265) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1265_0_0
(rest.prepend (a:=142) (n:=142) piece1265_0_142
(rest.prepend (a:=284) (n:=142) piece1265_0_284
piece1265_0_426)))) (by decide +kernel))
private theorem piece1266_0_0 : part store 1266 0 0 150 = true := by decide +kernel
private theorem piece1266_0_150 : rest store 1266 0 150 = true := by decide +kernel
private theorem frame1266 : portion store 1266 1 := (portion.one (i:=1266) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1266_0_0
piece1266_0_150)) (by decide +kernel))
private theorem frame1267 : portion store 1267 1 := (portion.one (i:=1267) (n:=1) (tailChecks.one (show rest store 1267 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1268 : portion store 1268 1 := (portion.one (i:=1268) (n:=1) (tailChecks.one (show rest store 1268 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1269 : portion store 1269 1 := (portion.one (i:=1269) (n:=1) (tailChecks.one (show rest store 1269 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1270 : portion store 1270 1 := (portion.one (i:=1270) (n:=1) (tailChecks.one (show rest store 1270 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1271_0_0 : part store 1271 0 0 150 = true := by decide +kernel
private theorem piece1271_0_150 : rest store 1271 0 150 = true := by decide +kernel
private theorem frame1271 : portion store 1271 1 := (portion.one (i:=1271) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1271_0_0
piece1271_0_150)) (by decide +kernel))
private theorem frame1272 : portion store 1272 1 := (portion.one (i:=1272) (n:=1) (tailChecks.one (show rest store 1272 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1273 : portion store 1273 1 := (portion.one (i:=1273) (n:=1) (tailChecks.one (show rest store 1273 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1274 : portion store 1274 1 := (portion.one (i:=1274) (n:=1) (tailChecks.one (show rest store 1274 0 0 = true from by decide +kernel)) (by decide +kernel))
theorem part16 : portion store 1235 40 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1235
frame1236)
(portion.join
frame1237
(portion.join
frame1238
frame1239)))
(portion.join
(portion.join
frame1240
frame1241)
(portion.join
frame1242
(portion.join
frame1243
frame1244))))
(portion.join
(portion.join
(portion.join
frame1245
frame1246)
(portion.join
frame1247
(portion.join
frame1248
frame1249)))
(portion.join
(portion.join
frame1250
frame1251)
(portion.join
frame1252
(portion.join
frame1253
frame1254)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1255
frame1256)
(portion.join
frame1257
(portion.join
frame1258
frame1259)))
(portion.join
(portion.join
frame1260
frame1261)
(portion.join
frame1262
(portion.join
frame1263
frame1264))))
(portion.join
(portion.join
(portion.join
frame1265
frame1266)
(portion.join
frame1267
(portion.join
frame1268
frame1269)))
(portion.join
(portion.join
frame1270
frame1271)
(portion.join
frame1272
(portion.join
frame1273
frame1274))))))
end SquareFreeLists.QueryBatch
