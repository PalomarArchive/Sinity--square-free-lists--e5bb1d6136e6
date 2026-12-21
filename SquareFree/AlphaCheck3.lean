module

public import SquareFree.AlphaSetup

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem alphaCheck_3072 : Pages alphaTest 3072 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_3136 : Pages alphaTest 3136 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_3200 : Pages alphaTest 3200 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_3264 : Pages alphaTest 3264 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_3328 : Pages alphaTest 3328 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_3392 : Pages alphaTest 3392 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_3456 : Pages alphaTest 3456 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_3520 : Pages alphaTest 3520 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_3584 : Pages alphaTest 3584 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_3648 : Pages alphaTest 3648 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_3712 : Pages alphaTest 3712 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_3776 : Pages alphaTest 3776 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_3840 : Pages alphaTest 3840 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_3904 : Pages alphaTest 3904 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_3968 : Pages alphaTest 3968 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_4032 : Pages alphaTest 4032 64 := pages_of_run (by decide +kernel)
theorem alphaGroup3 : Pages alphaTest 3072 1024 := (pages_join (pages_join (pages_join (pages_join alphaCheck_3072
  alphaCheck_3136)
  (pages_join alphaCheck_3200
  alphaCheck_3264))
  (pages_join (pages_join alphaCheck_3328
  alphaCheck_3392)
  (pages_join alphaCheck_3456
  alphaCheck_3520)))
  (pages_join (pages_join (pages_join alphaCheck_3584
  alphaCheck_3648)
  (pages_join alphaCheck_3712
  alphaCheck_3776))
  (pages_join (pages_join alphaCheck_3840
  alphaCheck_3904)
  (pages_join alphaCheck_3968
  alphaCheck_4032))))
end SquareFreeLists.Bank
