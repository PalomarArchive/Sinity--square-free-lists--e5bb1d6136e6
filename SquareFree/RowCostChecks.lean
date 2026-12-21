module

public import SquareFree.RowCostPart6

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank
theorem catalog_valid : Valid (filtered PriceRows.tariff) catalog := by
  have h : Interval 0 27965 := (join (join (join (join (join piece0
 (join piece512
 piece1024))
 (join piece1536
 (join piece2048
 piece2560)))
 (join (join piece3072
 (join piece3584
 piece4096))
 (join (join piece4608
 piece5120)
 (join piece5632
 piece6144))))
 (join (join (join piece6656
 (join piece7168
 piece7680))
 (join (join piece8192
 piece8704)
 (join piece9216
 piece9728)))
 (join (join piece10240
 (join piece10752
 piece11264))
 (join (join piece11776
 piece12288)
 (join piece12800
 piece13312)))))
 (join (join (join (join piece13824
 (join piece14336
 piece14848))
 (join (join piece15360
 piece15872)
 (join piece16384
 piece16896)))
 (join (join piece17408
 (join piece17920
 piece18432))
 (join (join piece18944
 piece19456)
 (join piece19968
 piece20480))))
 (join (join (join piece20992
 (join piece21504
 piece22016))
 (join (join piece22528
 piece23040)
 (join piece23552
 piece24064)))
 (join (join piece24576
 (join piece25088
 piece25600))
 (join (join piece26112
 piece26624)
 (join piece27136
 piece27648))))))
  exact fun i hi => h i (Nat.zero_le _) hi

end SquareFreeLists.RowCost
