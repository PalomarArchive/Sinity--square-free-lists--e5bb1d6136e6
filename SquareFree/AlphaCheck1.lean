module

public import SquareFree.AlphaSetup

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem alphaCheck_1024 : Pages alphaTest 1024 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_1088 : Pages alphaTest 1088 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_1152 : Pages alphaTest 1152 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_1216 : Pages alphaTest 1216 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_1280 : Pages alphaTest 1280 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_1344 : Pages alphaTest 1344 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_1408 : Pages alphaTest 1408 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_1472 : Pages alphaTest 1472 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_1536 : Pages alphaTest 1536 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_1600 : Pages alphaTest 1600 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_1664 : Pages alphaTest 1664 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_1728 : Pages alphaTest 1728 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_1792 : Pages alphaTest 1792 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_1856 : Pages alphaTest 1856 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_1920 : Pages alphaTest 1920 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_1984 : Pages alphaTest 1984 64 := pages_of_run (by decide +kernel)
theorem alphaGroup1 : Pages alphaTest 1024 1024 := (pages_join (pages_join (pages_join (pages_join alphaCheck_1024
  alphaCheck_1088)
  (pages_join alphaCheck_1152
  alphaCheck_1216))
  (pages_join (pages_join alphaCheck_1280
  alphaCheck_1344)
  (pages_join alphaCheck_1408
  alphaCheck_1472)))
  (pages_join (pages_join (pages_join alphaCheck_1536
  alphaCheck_1600)
  (pages_join alphaCheck_1664
  alphaCheck_1728))
  (pages_join (pages_join alphaCheck_1792
  alphaCheck_1856)
  (pages_join alphaCheck_1920
  alphaCheck_1984))))
end SquareFreeLists.Bank
