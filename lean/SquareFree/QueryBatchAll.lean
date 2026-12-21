import SquareFree.QueryBatchP0
import SquareFree.QueryBatchP1
import SquareFree.QueryBatchP2
import SquareFree.QueryBatchP3
import SquareFree.QueryBatchP4
import SquareFree.QueryBatchP5
import SquareFree.QueryBatchP6
import SquareFree.QueryBatchP7
import SquareFree.QueryBatchP8
import SquareFree.QueryBatchP9
import SquareFree.QueryBatchP10
import SquareFree.QueryBatchP11
import SquareFree.QueryBatchP12
import SquareFree.QueryBatchP13
import SquareFree.QueryBatchP14
import SquareFree.QueryBatchP15
import SquareFree.QueryBatchP16
import SquareFree.QueryBatchP17
import SquareFree.QueryBatchP18
import SquareFree.QueryBatchP19
import SquareFree.QueryBatchP20
import SquareFree.QueryBatchP21
import SquareFree.QueryBatchP22
import SquareFree.QueryBatchP23
import SquareFree.QueryBatchP24
import SquareFree.QueryBatchP25
import SquareFree.QueryBatchP26
import SquareFree.QueryBatchP27
import SquareFree.QueryBatchP28
import SquareFree.QueryBatchP29
import SquareFree.QueryBatchP30
import SquareFree.QueryBatchP31
import SquareFree.QueryBatchP32
import SquareFree.QueryBatchP33
import SquareFree.QueryBatchP34
import SquareFree.QueryBatchP35
import SquareFree.QueryBatchP36
import SquareFree.QueryBatchP37
import SquareFree.QueryBatchP38
import SquareFree.QueryBatchP39
import SquareFree.QueryBatchP40
import SquareFree.QueryBatchP41
import SquareFree.QueryBatchP42
import SquareFree.QueryBatchP43
import SquareFree.QueryBatchP44
import SquareFree.QueryBatchP45
import SquareFree.QueryBatchP46
import SquareFree.QueryBatchP47
import SquareFree.QueryBatchP48
import SquareFree.QueryBatchP49
import SquareFree.QueryBatchP50
import SquareFree.QueryBatchP51
import SquareFree.QueryBatchP52
import SquareFree.QueryBatchP53
import SquareFree.QueryBatchP54
import SquareFree.QueryBatchP55
import SquareFree.QueryBatchP56
import SquareFree.QueryBatchP57
import SquareFree.QueryBatchP58
import SquareFree.QueryBatchP59
import SquareFree.QueryBatchP60
import SquareFree.QueryBatchP61
import SquareFree.QueryBatchP62
import SquareFree.QueryBatchP63
import SquareFree.QueryBatchP64
import SquareFree.QueryBatchP65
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
