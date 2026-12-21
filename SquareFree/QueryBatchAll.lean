module

public import SquareFree.QueryBatchP0
public import SquareFree.QueryBatchP1
public import SquareFree.QueryBatchP2
public import SquareFree.QueryBatchP3
public import SquareFree.QueryBatchP4
public import SquareFree.QueryBatchP5
public import SquareFree.QueryBatchP6
public import SquareFree.QueryBatchP7
public import SquareFree.QueryBatchP8
public import SquareFree.QueryBatchP9
public import SquareFree.QueryBatchP10
public import SquareFree.QueryBatchP11
public import SquareFree.QueryBatchP12
public import SquareFree.QueryBatchP13
public import SquareFree.QueryBatchP14
public import SquareFree.QueryBatchP15
public import SquareFree.QueryBatchP16
public import SquareFree.QueryBatchP17
public import SquareFree.QueryBatchP18
public import SquareFree.QueryBatchP19
public import SquareFree.QueryBatchP20
public import SquareFree.QueryBatchP21
public import SquareFree.QueryBatchP22
public import SquareFree.QueryBatchP23
public import SquareFree.QueryBatchP24
public import SquareFree.QueryBatchP25
public import SquareFree.QueryBatchP26
public import SquareFree.QueryBatchP27
public import SquareFree.QueryBatchP28
public import SquareFree.QueryBatchP29
public import SquareFree.QueryBatchP30
public import SquareFree.QueryBatchP31
public import SquareFree.QueryBatchP32
public import SquareFree.QueryBatchP33
public import SquareFree.QueryBatchP34
public import SquareFree.QueryBatchP35
public import SquareFree.QueryBatchP36
public import SquareFree.QueryBatchP37
public import SquareFree.QueryBatchP38
public import SquareFree.QueryBatchP39
public import SquareFree.QueryBatchP40
public import SquareFree.QueryBatchP41
public import SquareFree.QueryBatchP42
public import SquareFree.QueryBatchP43
public import SquareFree.QueryBatchP44
public import SquareFree.QueryBatchP45
public import SquareFree.QueryBatchP46
public import SquareFree.QueryBatchP47
public import SquareFree.QueryBatchP48
public import SquareFree.QueryBatchP49
public import SquareFree.QueryBatchP50
public import SquareFree.QueryBatchP51
public import SquareFree.QueryBatchP52
public import SquareFree.QueryBatchP53
public import SquareFree.QueryBatchP54
public import SquareFree.QueryBatchP55
public import SquareFree.QueryBatchP56
public import SquareFree.QueryBatchP57
public import SquareFree.QueryBatchP58
public import SquareFree.QueryBatchP59
public import SquareFree.QueryBatchP60
public import SquareFree.QueryBatchP61
public import SquareFree.QueryBatchP62
public import SquareFree.QueryBatchP63
public import SquareFree.QueryBatchP64
public import SquareFree.QueryBatchP65

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
theorem pass10 : Passed store level10 10 := portion.done ((portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
part0
part1)
(portion.join
part2
part3))
(portion.join
(portion.join
part4
part5)
(portion.join
part6
part7)))
(portion.join
(portion.join
(portion.join
part8
part9)
(portion.join
part10
part11))
(portion.join
(portion.join
part12
part13)
(portion.join
part14
part15))))
(portion.join
(portion.join
(portion.join
(portion.join
part16
part17)
(portion.join
part18
part19))
(portion.join
(portion.join
part20
part21)
(portion.join
part22
part23)))
(portion.join
(portion.join
(portion.join
part24
part25)
(portion.join
part26
part27))
(portion.join
(portion.join
part28
part29)
(portion.join
part30
(portion.join
part31
part32))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
part33
part34)
(portion.join
part35
part36))
(portion.join
(portion.join
part37
part38)
(portion.join
part39
part40)))
(portion.join
(portion.join
(portion.join
part41
part42)
(portion.join
part43
part44))
(portion.join
(portion.join
part45
part46)
(portion.join
part47
part48))))
(portion.join
(portion.join
(portion.join
(portion.join
part49
part50)
(portion.join
part51
part52))
(portion.join
(portion.join
part53
part54)
(portion.join
part55
part56)))
(portion.join
(portion.join
(portion.join
part57
part58)
(portion.join
part59
part60))
(portion.join
(portion.join
part61
part62)
(portion.join
part63
(portion.join
part64
part65))))))))
theorem all10 : Covered store GraphDag.simple GraphDag.width 10 := final pass10
end SquareFreeLists.QueryBatch
