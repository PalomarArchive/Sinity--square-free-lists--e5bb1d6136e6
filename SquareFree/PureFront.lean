module

public import SquareFree.Core
public import SquareFree.PureCover
public import SquareFree.PurePrices0
public import SquareFree.PurePrices1
public import SquareFree.PurePrices2
public import SquareFree.PurePrices3

@[expose] public section

namespace SquareFreeLists.Q18
open CircularEnum CircularSingle
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem verifiedB : ColumnChecks 0 2283 := (ColumnChecks.merge (a := 0) (m := 1141) (n := 1142)
(ColumnChecks.merge (a := 0) (m := 570) (n := 571)
(ColumnChecks.merge (a := 0) (m := 285) (n := 285)
(ColumnChecks.merge (a := 0) (m := 142) (n := 143)
(ColumnChecks.merge (a := 0) (m := 71) (n := 71)
blockB0_71
blockB71_142)
(ColumnChecks.merge (a := 142) (m := 71) (n := 72)
blockB142_213
blockB213_285))
(ColumnChecks.merge (a := 285) (m := 142) (n := 143)
(ColumnChecks.merge (a := 285) (m := 71) (n := 71)
blockB285_356
blockB356_427)
(ColumnChecks.merge (a := 427) (m := 71) (n := 72)
blockB427_498
blockB498_570)))
(ColumnChecks.merge (a := 570) (m := 285) (n := 286)
(ColumnChecks.merge (a := 570) (m := 142) (n := 143)
(ColumnChecks.merge (a := 570) (m := 71) (n := 71)
blockB570_641
blockB641_712)
(ColumnChecks.merge (a := 712) (m := 71) (n := 72)
blockB712_783
blockB783_855))
(ColumnChecks.merge (a := 855) (m := 143) (n := 143)
(ColumnChecks.merge (a := 855) (m := 71) (n := 72)
blockB855_926
blockB926_998)
(ColumnChecks.merge (a := 998) (m := 71) (n := 72)
blockB998_1069
blockB1069_1141))))
(ColumnChecks.merge (a := 1141) (m := 571) (n := 571)
(ColumnChecks.merge (a := 1141) (m := 285) (n := 286)
(ColumnChecks.merge (a := 1141) (m := 142) (n := 143)
(ColumnChecks.merge (a := 1141) (m := 71) (n := 71)
blockB1141_1212
blockB1212_1283)
(ColumnChecks.merge (a := 1283) (m := 71) (n := 72)
blockB1283_1354
blockB1354_1426))
(ColumnChecks.merge (a := 1426) (m := 143) (n := 143)
(ColumnChecks.merge (a := 1426) (m := 71) (n := 72)
blockB1426_1497
blockB1497_1569)
(ColumnChecks.merge (a := 1569) (m := 71) (n := 72)
blockB1569_1640
blockB1640_1712)))
(ColumnChecks.merge (a := 1712) (m := 285) (n := 286)
(ColumnChecks.merge (a := 1712) (m := 142) (n := 143)
(ColumnChecks.merge (a := 1712) (m := 71) (n := 71)
blockB1712_1783
blockB1783_1854)
(ColumnChecks.merge (a := 1854) (m := 71) (n := 72)
blockB1854_1925
blockB1925_1997))
(ColumnChecks.merge (a := 1997) (m := 143) (n := 143)
(ColumnChecks.merge (a := 1997) (m := 71) (n := 72)
blockB1997_2068
blockB2068_2140)
(ColumnChecks.merge (a := 2140) (m := 71) (n := 72)
blockB2140_2211
blockB2211_2283)))))
end SquareFreeLists.Q18

namespace SquareFreeLists.Q18
open Reversal CircularSingle CircularEnum

theorem front_bound : FrontBound C B :=
  front_from_columns C hinted applyHint (fun z => priceHint z.1 z.2)
    (hinted_cover CircularEnum.cover) hinted_small
    (fun z => singleHint_eq z.1 z.2) (fun z => priceHint_lt z.1 z.2)
    (@priceHint_le) verifiedB.extract

end SquareFreeLists.Q18
