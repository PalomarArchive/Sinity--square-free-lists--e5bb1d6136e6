module

public import SquareFree.AlphaSetup

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem alphaCheck_7168 : Pages alphaTest 7168 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_7232 : Pages alphaTest 7232 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_7296 : Pages alphaTest 7296 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_7360 : Pages alphaTest 7360 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_7424 : Pages alphaTest 7424 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_7488 : Pages alphaTest 7488 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_7552 : Pages alphaTest 7552 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_7616 : Pages alphaTest 7616 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_7680 : Pages alphaTest 7680 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_7744 : Pages alphaTest 7744 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_7808 : Pages alphaTest 7808 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_7872 : Pages alphaTest 7872 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_7936 : Pages alphaTest 7936 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_8000 : Pages alphaTest 8000 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_8064 : Pages alphaTest 8064 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_8128 : Pages alphaTest 8128 64 := pages_of_run (by decide +kernel)
theorem alphaGroup7 : Pages alphaTest 7168 1024 := (pages_join (pages_join (pages_join (pages_join alphaCheck_7168
  alphaCheck_7232)
  (pages_join alphaCheck_7296
  alphaCheck_7360))
  (pages_join (pages_join alphaCheck_7424
  alphaCheck_7488)
  (pages_join alphaCheck_7552
  alphaCheck_7616)))
  (pages_join (pages_join (pages_join alphaCheck_7680
  alphaCheck_7744)
  (pages_join alphaCheck_7808
  alphaCheck_7872))
  (pages_join (pages_join alphaCheck_7936
  alphaCheck_8000)
  (pages_join alphaCheck_8064
  alphaCheck_8128))))
end SquareFreeLists.Bank
