module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece162_0_0 : rest store 162 0 0 = true := by decide +kernel
private theorem piece162_1_0 : rest store 162 1 0 = true := by decide +kernel
private theorem frame162 : portion store 162 1 := (portion.one (i:=162) (n:=2) (tailChecks.join
(tailChecks.one piece162_0_0)
(tailChecks.one piece162_1_0)) (by decide +kernel))
private theorem piece163_0_0 : rest store 163 0 0 = true := by decide +kernel
private theorem piece163_1_0 : rest store 163 1 0 = true := by decide +kernel
private theorem frame163 : portion store 163 1 := (portion.one (i:=163) (n:=2) (tailChecks.join
(tailChecks.one piece163_0_0)
(tailChecks.one piece163_1_0)) (by decide +kernel))
private theorem piece164_0_0 : rest store 164 0 0 = true := by decide +kernel
private theorem piece164_1_0 : rest store 164 1 0 = true := by decide +kernel
private theorem frame164 : portion store 164 1 := (portion.one (i:=164) (n:=2) (tailChecks.join
(tailChecks.one piece164_0_0)
(tailChecks.one piece164_1_0)) (by decide +kernel))
private theorem piece165_0_0 : rest store 165 0 0 = true := by decide +kernel
private theorem piece165_1_0 : rest store 165 1 0 = true := by decide +kernel
private theorem frame165 : portion store 165 1 := (portion.one (i:=165) (n:=2) (tailChecks.join
(tailChecks.one piece165_0_0)
(tailChecks.one piece165_1_0)) (by decide +kernel))
private theorem piece166_0_0 : rest store 166 0 0 = true := by decide +kernel
private theorem piece166_1_0 : rest store 166 1 0 = true := by decide +kernel
private theorem frame166 : portion store 166 1 := (portion.one (i:=166) (n:=2) (tailChecks.join
(tailChecks.one piece166_0_0)
(tailChecks.one piece166_1_0)) (by decide +kernel))
private theorem piece167_0_0 : rest store 167 0 0 = true := by decide +kernel
private theorem piece167_1_0 : rest store 167 1 0 = true := by decide +kernel
private theorem frame167 : portion store 167 1 := (portion.one (i:=167) (n:=2) (tailChecks.join
(tailChecks.one piece167_0_0)
(tailChecks.one piece167_1_0)) (by decide +kernel))
private theorem piece168_0_0 : rest store 168 0 0 = true := by decide +kernel
private theorem piece168_1_0 : rest store 168 1 0 = true := by decide +kernel
private theorem piece168_2_0 : rest store 168 2 0 = true := by decide +kernel
private theorem frame168 : portion store 168 1 := (portion.one (i:=168) (n:=3) (tailChecks.join
(tailChecks.one piece168_0_0)
(tailChecks.join
(tailChecks.one piece168_1_0)
(tailChecks.one piece168_2_0))) (by decide +kernel))
private theorem piece169_0_0 : rest store 169 0 0 = true := by decide +kernel
private theorem piece169_1_0 : rest store 169 1 0 = true := by decide +kernel
private theorem piece169_2_0 : rest store 169 2 0 = true := by decide +kernel
private theorem frame169 : portion store 169 1 := (portion.one (i:=169) (n:=3) (tailChecks.join
(tailChecks.one piece169_0_0)
(tailChecks.join
(tailChecks.one piece169_1_0)
(tailChecks.one piece169_2_0))) (by decide +kernel))
private theorem piece170_0_0 : rest store 170 0 0 = true := by decide +kernel
private theorem piece170_1_0 : rest store 170 1 0 = true := by decide +kernel
private theorem piece170_2_0 : rest store 170 2 0 = true := by decide +kernel
private theorem frame170 : portion store 170 1 := (portion.one (i:=170) (n:=3) (tailChecks.join
(tailChecks.one piece170_0_0)
(tailChecks.join
(tailChecks.one piece170_1_0)
(tailChecks.one piece170_2_0))) (by decide +kernel))
private theorem piece171_0_0 : rest store 171 0 0 = true := by decide +kernel
private theorem piece171_1_0 : rest store 171 1 0 = true := by decide +kernel
private theorem piece171_2_0 : rest store 171 2 0 = true := by decide +kernel
private theorem frame171 : portion store 171 1 := (portion.one (i:=171) (n:=3) (tailChecks.join
(tailChecks.one piece171_0_0)
(tailChecks.join
(tailChecks.one piece171_1_0)
(tailChecks.one piece171_2_0))) (by decide +kernel))
private theorem frame172 : portion store 172 1 := (portion.one (i:=172) (n:=1) (tailChecks.one (show rest store 172 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame173 : portion store 173 1 := (portion.one (i:=173) (n:=1) (tailChecks.one (show rest store 173 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame174 : portion store 174 1 := (portion.one (i:=174) (n:=1) (tailChecks.one (show rest store 174 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame175 : portion store 175 1 := (portion.one (i:=175) (n:=1) (tailChecks.one (show rest store 175 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame176 : portion store 176 1 := (portion.one (i:=176) (n:=1) (tailChecks.one (show rest store 176 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame177 : portion store 177 1 := (portion.one (i:=177) (n:=1) (tailChecks.one (show rest store 177 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame178 : portion store 178 1 := (portion.one (i:=178) (n:=1) (tailChecks.one (show rest store 178 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame179 : portion store 179 1 := (portion.one (i:=179) (n:=1) (tailChecks.one (show rest store 179 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame180 : portion store 180 1 := (portion.one (i:=180) (n:=1) (tailChecks.one (show rest store 180 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame181 : portion store 181 1 := (portion.one (i:=181) (n:=1) (tailChecks.one (show rest store 181 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame182 : portion store 182 1 := (portion.one (i:=182) (n:=1) (tailChecks.one (show rest store 182 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame183 : portion store 183 1 := (portion.one (i:=183) (n:=1) (tailChecks.one (show rest store 183 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame184 : portion store 184 1 := (portion.one (i:=184) (n:=1) (tailChecks.one (show rest store 184 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame185 : portion store 185 1 := (portion.one (i:=185) (n:=1) (tailChecks.one (show rest store 185 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame186 : portion store 186 1 := (portion.one (i:=186) (n:=1) (tailChecks.one (show rest store 186 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame187 : portion store 187 1 := (portion.one (i:=187) (n:=1) (tailChecks.one (show rest store 187 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame188 : portion store 188 1 := (portion.one (i:=188) (n:=1) (tailChecks.one (show rest store 188 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame189 : portion store 189 1 := (portion.one (i:=189) (n:=1) (tailChecks.one (show rest store 189 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame190 : portion store 190 1 := (portion.one (i:=190) (n:=1) (tailChecks.one (show rest store 190 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame191 : portion store 191 1 := (portion.one (i:=191) (n:=1) (tailChecks.one (show rest store 191 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame192 : portion store 192 1 := (portion.one (i:=192) (n:=1) (tailChecks.one (show rest store 192 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame193 : portion store 193 1 := (portion.one (i:=193) (n:=1) (tailChecks.one (show rest store 193 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame194 : portion store 194 1 := (portion.one (i:=194) (n:=1) (tailChecks.one (show rest store 194 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame195 : portion store 195 1 := (portion.one (i:=195) (n:=1) (tailChecks.one (show rest store 195 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame196 : portion store 196 1 := (portion.one (i:=196) (n:=1) (tailChecks.one (show rest store 196 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame197 : portion store 197 1 := (portion.one (i:=197) (n:=1) (tailChecks.one (show rest store 197 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame198 : portion store 198 1 := (portion.one (i:=198) (n:=1) (tailChecks.one (show rest store 198 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame199 : portion store 199 1 := (portion.one (i:=199) (n:=1) (tailChecks.one (show rest store 199 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame200 : portion store 200 1 := (portion.one (i:=200) (n:=1) (tailChecks.one (show rest store 200 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame201 : portion store 201 1 := (portion.one (i:=201) (n:=1) (tailChecks.one (show rest store 201 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame202 : portion store 202 1 := (portion.one (i:=202) (n:=1) (tailChecks.one (show rest store 202 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame203 : portion store 203 1 := (portion.one (i:=203) (n:=1) (tailChecks.one (show rest store 203 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame204 : portion store 204 1 := (portion.one (i:=204) (n:=1) (tailChecks.one (show rest store 204 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame205 : portion store 205 1 := (portion.one (i:=205) (n:=1) (tailChecks.one (show rest store 205 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame206 : portion store 206 1 := (portion.one (i:=206) (n:=1) (tailChecks.one (show rest store 206 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame207 : portion store 207 1 := (portion.one (i:=207) (n:=1) (tailChecks.one (show rest store 207 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame208 : portion store 208 1 := (portion.one (i:=208) (n:=1) (tailChecks.one (show rest store 208 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame209 : portion store 209 1 := (portion.one (i:=209) (n:=1) (tailChecks.one (show rest store 209 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame210 : portion store 210 1 := (portion.one (i:=210) (n:=1) (tailChecks.one (show rest store 210 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame211 : portion store 211 1 := (portion.one (i:=211) (n:=1) (tailChecks.one (show rest store 211 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame212 : portion store 212 1 := (portion.one (i:=212) (n:=1) (tailChecks.one (show rest store 212 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame213 : portion store 213 1 := (portion.one (i:=213) (n:=1) (tailChecks.one (show rest store 213 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame214 : portion store 214 1 := (portion.one (i:=214) (n:=1) (tailChecks.one (show rest store 214 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame215 : portion store 215 1 := (portion.one (i:=215) (n:=1) (tailChecks.one (show rest store 215 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame216 : portion store 216 1 := (portion.one (i:=216) (n:=1) (tailChecks.one (show rest store 216 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame217 : portion store 217 1 := (portion.one (i:=217) (n:=1) (tailChecks.one (show rest store 217 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame218 : portion store 218 1 := (portion.one (i:=218) (n:=1) (tailChecks.one (show rest store 218 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame219 : portion store 219 1 := (portion.one (i:=219) (n:=1) (tailChecks.one (show rest store 219 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame220 : portion store 220 1 := (portion.one (i:=220) (n:=1) (tailChecks.one (show rest store 220 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame221 : portion store 221 1 := (portion.one (i:=221) (n:=1) (tailChecks.one (show rest store 221 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame222 : portion store 222 1 := (portion.one (i:=222) (n:=1) (tailChecks.one (show rest store 222 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame223 : portion store 223 1 := (portion.one (i:=223) (n:=1) (tailChecks.one (show rest store 223 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame224 : portion store 224 1 := (portion.one (i:=224) (n:=1) (tailChecks.one (show rest store 224 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame225 : portion store 225 1 := (portion.one (i:=225) (n:=1) (tailChecks.one (show rest store 225 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame226 : portion store 226 1 := (portion.one (i:=226) (n:=1) (tailChecks.one (show rest store 226 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame227 : portion store 227 1 := (portion.one (i:=227) (n:=1) (tailChecks.one (show rest store 227 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame228 : portion store 228 1 := (portion.one (i:=228) (n:=1) (tailChecks.one (show rest store 228 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame229 : portion store 229 1 := (portion.one (i:=229) (n:=1) (tailChecks.one (show rest store 229 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame230 : portion store 230 1 := (portion.one (i:=230) (n:=1) (tailChecks.one (show rest store 230 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame231 : portion store 231 1 := (portion.one (i:=231) (n:=1) (tailChecks.one (show rest store 231 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame232 : portion store 232 1 := (portion.one (i:=232) (n:=1) (tailChecks.one (show rest store 232 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame233 : portion store 233 1 := (portion.one (i:=233) (n:=1) (tailChecks.one (show rest store 233 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame234 : portion store 234 1 := (portion.one (i:=234) (n:=1) (tailChecks.one (show rest store 234 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame235 : portion store 235 1 := (portion.one (i:=235) (n:=1) (tailChecks.one (show rest store 235 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame236 : portion store 236 1 := (portion.one (i:=236) (n:=1) (tailChecks.one (show rest store 236 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame237 : portion store 237 1 := (portion.one (i:=237) (n:=1) (tailChecks.one (show rest store 237 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame238 : portion store 238 1 := (portion.one (i:=238) (n:=1) (tailChecks.one (show rest store 238 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame239 : portion store 239 1 := (portion.one (i:=239) (n:=1) (tailChecks.one (show rest store 239 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame240 : portion store 240 1 := (portion.one (i:=240) (n:=1) (tailChecks.one (show rest store 240 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame241 : portion store 241 1 := (portion.one (i:=241) (n:=1) (tailChecks.one (show rest store 241 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame242 : portion store 242 1 := (portion.one (i:=242) (n:=1) (tailChecks.one (show rest store 242 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame243 : portion store 243 1 := (portion.one (i:=243) (n:=1) (tailChecks.one (show rest store 243 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame244 : portion store 244 1 := (portion.one (i:=244) (n:=1) (tailChecks.one (show rest store 244 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame245 : portion store 245 1 := (portion.one (i:=245) (n:=1) (tailChecks.one (show rest store 245 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame246 : portion store 246 1 := (portion.one (i:=246) (n:=1) (tailChecks.one (show rest store 246 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame247 : portion store 247 1 := (portion.one (i:=247) (n:=1) (tailChecks.one (show rest store 247 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame248 : portion store 248 1 := (portion.one (i:=248) (n:=1) (tailChecks.one (show rest store 248 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame249 : portion store 249 1 := (portion.one (i:=249) (n:=1) (tailChecks.one (show rest store 249 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame250 : portion store 250 1 := (portion.one (i:=250) (n:=1) (tailChecks.one (show rest store 250 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame251 : portion store 251 1 := (portion.one (i:=251) (n:=1) (tailChecks.one (show rest store 251 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame252 : portion store 252 1 := (portion.one (i:=252) (n:=1) (tailChecks.one (show rest store 252 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame253 : portion store 253 1 := (portion.one (i:=253) (n:=1) (tailChecks.one (show rest store 253 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame254 : portion store 254 1 := (portion.one (i:=254) (n:=1) (tailChecks.one (show rest store 254 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame255 : portion store 255 1 := (portion.one (i:=255) (n:=1) (tailChecks.one (show rest store 255 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame256 : portion store 256 1 := (portion.one (i:=256) (n:=1) (tailChecks.one (show rest store 256 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame257 : portion store 257 1 := (portion.one (i:=257) (n:=1) (tailChecks.one (show rest store 257 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame258 : portion store 258 1 := (portion.one (i:=258) (n:=1) (tailChecks.one (show rest store 258 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame259 : portion store 259 1 := (portion.one (i:=259) (n:=1) (tailChecks.one (show rest store 259 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame260 : portion store 260 1 := (portion.one (i:=260) (n:=1) (tailChecks.one (show rest store 260 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame261 : portion store 261 1 := (portion.one (i:=261) (n:=1) (tailChecks.one (show rest store 261 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame262 : portion store 262 1 := (portion.one (i:=262) (n:=1) (tailChecks.one (show rest store 262 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame263 : portion store 263 1 := (portion.one (i:=263) (n:=1) (tailChecks.one (show rest store 263 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece264_0_0 : rest store 264 0 0 = true := by decide +kernel
private theorem piece264_1_0 : rest store 264 1 0 = true := by decide +kernel
private theorem piece264_2_0 : rest store 264 2 0 = true := by decide +kernel
private theorem piece264_3_0 : rest store 264 3 0 = true := by decide +kernel
private theorem piece264_4_0 : rest store 264 4 0 = true := by decide +kernel
private theorem piece264_5_0 : rest store 264 5 0 = true := by decide +kernel
private theorem piece264_6_0 : rest store 264 6 0 = true := by decide +kernel
private theorem piece264_7_0 : rest store 264 7 0 = true := by decide +kernel
private theorem piece264_8_0 : rest store 264 8 0 = true := by decide +kernel
private theorem piece264_9_0 : rest store 264 9 0 = true := by decide +kernel
private theorem piece264_10_0 : rest store 264 10 0 = true := by decide +kernel
private theorem piece264_11_0 : rest store 264 11 0 = true := by decide +kernel
private theorem piece264_12_0 : rest store 264 12 0 = true := by decide +kernel
private theorem piece264_13_0 : rest store 264 13 0 = true := by decide +kernel
private theorem piece264_14_0 : rest store 264 14 0 = true := by decide +kernel
private theorem piece264_15_0 : rest store 264 15 0 = true := by decide +kernel
private theorem piece264_16_0 : rest store 264 16 0 = true := by decide +kernel
private theorem piece264_17_0 : rest store 264 17 0 = true := by decide +kernel
private theorem piece264_18_0 : rest store 264 18 0 = true := by decide +kernel
private theorem piece264_19_0 : rest store 264 19 0 = true := by decide +kernel
private theorem piece264_20_0 : rest store 264 20 0 = true := by decide +kernel
private theorem frame264 : portion store 264 1 := (portion.one (i:=264) (n:=21) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece264_0_0)
(tailChecks.one piece264_1_0))
(tailChecks.join
(tailChecks.one piece264_2_0)
(tailChecks.join
(tailChecks.one piece264_3_0)
(tailChecks.one piece264_4_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece264_5_0)
(tailChecks.one piece264_6_0))
(tailChecks.join
(tailChecks.one piece264_7_0)
(tailChecks.join
(tailChecks.one piece264_8_0)
(tailChecks.one piece264_9_0)))))
(tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece264_10_0)
(tailChecks.one piece264_11_0))
(tailChecks.join
(tailChecks.one piece264_12_0)
(tailChecks.join
(tailChecks.one piece264_13_0)
(tailChecks.one piece264_14_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece264_15_0)
(tailChecks.join
(tailChecks.one piece264_16_0)
(tailChecks.one piece264_17_0)))
(tailChecks.join
(tailChecks.one piece264_18_0)
(tailChecks.join
(tailChecks.one piece264_19_0)
(tailChecks.one piece264_20_0)))))) (by decide +kernel))
private theorem piece265_0_0 : rest store 265 0 0 = true := by decide +kernel
private theorem piece265_1_0 : rest store 265 1 0 = true := by decide +kernel
private theorem piece265_2_0 : rest store 265 2 0 = true := by decide +kernel
private theorem piece265_3_0 : rest store 265 3 0 = true := by decide +kernel
private theorem piece265_4_0 : rest store 265 4 0 = true := by decide +kernel
private theorem piece265_5_0 : rest store 265 5 0 = true := by decide +kernel
private theorem piece265_6_0 : rest store 265 6 0 = true := by decide +kernel
private theorem piece265_7_0 : rest store 265 7 0 = true := by decide +kernel
private theorem piece265_8_0 : rest store 265 8 0 = true := by decide +kernel
private theorem piece265_9_0 : rest store 265 9 0 = true := by decide +kernel
private theorem piece265_10_0 : rest store 265 10 0 = true := by decide +kernel
private theorem piece265_11_0 : rest store 265 11 0 = true := by decide +kernel
private theorem frame265 : portion store 265 1 := (portion.one (i:=265) (n:=12) (tailChecks.join
(tailChecks.join
(tailChecks.join
(tailChecks.one piece265_0_0)
(tailChecks.join
(tailChecks.one piece265_1_0)
(tailChecks.one piece265_2_0)))
(tailChecks.join
(tailChecks.one piece265_3_0)
(tailChecks.join
(tailChecks.one piece265_4_0)
(tailChecks.one piece265_5_0))))
(tailChecks.join
(tailChecks.join
(tailChecks.one piece265_6_0)
(tailChecks.join
(tailChecks.one piece265_7_0)
(tailChecks.one piece265_8_0)))
(tailChecks.join
(tailChecks.one piece265_9_0)
(tailChecks.join
(tailChecks.one piece265_10_0)
(tailChecks.one piece265_11_0))))) (by decide +kernel))
theorem part6 : portion store 162 104 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame162
(portion.join
frame163
frame164))
(portion.join
frame165
(portion.join
frame166
frame167)))
(portion.join
(portion.join
frame168
(portion.join
frame169
frame170))
(portion.join
(portion.join
frame171
frame172)
(portion.join
frame173
frame174))))
(portion.join
(portion.join
(portion.join
frame175
(portion.join
frame176
frame177))
(portion.join
frame178
(portion.join
frame179
frame180)))
(portion.join
(portion.join
frame181
(portion.join
frame182
frame183))
(portion.join
(portion.join
frame184
frame185)
(portion.join
frame186
frame187)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame188
(portion.join
frame189
frame190))
(portion.join
frame191
(portion.join
frame192
frame193)))
(portion.join
(portion.join
frame194
(portion.join
frame195
frame196))
(portion.join
(portion.join
frame197
frame198)
(portion.join
frame199
frame200))))
(portion.join
(portion.join
(portion.join
frame201
(portion.join
frame202
frame203))
(portion.join
frame204
(portion.join
frame205
frame206)))
(portion.join
(portion.join
frame207
(portion.join
frame208
frame209))
(portion.join
(portion.join
frame210
frame211)
(portion.join
frame212
frame213))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame214
(portion.join
frame215
frame216))
(portion.join
frame217
(portion.join
frame218
frame219)))
(portion.join
(portion.join
frame220
(portion.join
frame221
frame222))
(portion.join
(portion.join
frame223
frame224)
(portion.join
frame225
frame226))))
(portion.join
(portion.join
(portion.join
frame227
(portion.join
frame228
frame229))
(portion.join
frame230
(portion.join
frame231
frame232)))
(portion.join
(portion.join
frame233
(portion.join
frame234
frame235))
(portion.join
(portion.join
frame236
frame237)
(portion.join
frame238
frame239)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame240
(portion.join
frame241
frame242))
(portion.join
frame243
(portion.join
frame244
frame245)))
(portion.join
(portion.join
frame246
(portion.join
frame247
frame248))
(portion.join
(portion.join
frame249
frame250)
(portion.join
frame251
frame252))))
(portion.join
(portion.join
(portion.join
frame253
(portion.join
frame254
frame255))
(portion.join
frame256
(portion.join
frame257
frame258)))
(portion.join
(portion.join
frame259
(portion.join
frame260
frame261))
(portion.join
(portion.join
frame262
frame263)
(portion.join
frame264
frame265)))))))
end SquareFreeLists.QueryBatch
