module

public import SquareFree.AlphaSetup

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem alphaCheck_9216 : Pages alphaTest 9216 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_9280 : Pages alphaTest 9280 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_9344 : Pages alphaTest 9344 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_9408 : Pages alphaTest 9408 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_9472 : Pages alphaTest 9472 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_9536 : Pages alphaTest 9536 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_9600 : Pages alphaTest 9600 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_9664 : Pages alphaTest 9664 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_9728 : Pages alphaTest 9728 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_9792 : Pages alphaTest 9792 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_9856 : Pages alphaTest 9856 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_9920 : Pages alphaTest 9920 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_9984 : Pages alphaTest 9984 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_10048 : Pages alphaTest 10048 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_10112 : Pages alphaTest 10112 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_10176 : Pages alphaTest 10176 64 := pages_of_run (by decide +kernel)
theorem alphaGroup9 : Pages alphaTest 9216 1024 := (pages_join (pages_join (pages_join (pages_join alphaCheck_9216
  alphaCheck_9280)
  (pages_join alphaCheck_9344
  alphaCheck_9408))
  (pages_join (pages_join alphaCheck_9472
  alphaCheck_9536)
  (pages_join alphaCheck_9600
  alphaCheck_9664)))
  (pages_join (pages_join (pages_join alphaCheck_9728
  alphaCheck_9792)
  (pages_join alphaCheck_9856
  alphaCheck_9920))
  (pages_join (pages_join alphaCheck_9984
  alphaCheck_10048)
  (pages_join alphaCheck_10112
  alphaCheck_10176))))
end SquareFreeLists.Bank
