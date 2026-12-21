module

public import SquareFree.AlphaSetup

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem alphaCheck_15360 : Pages alphaTest 15360 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_15424 : Pages alphaTest 15424 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_15488 : Pages alphaTest 15488 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_15552 : Pages alphaTest 15552 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_15616 : Pages alphaTest 15616 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_15680 : Pages alphaTest 15680 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_15744 : Pages alphaTest 15744 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_15808 : Pages alphaTest 15808 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_15872 : Pages alphaTest 15872 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_15936 : Pages alphaTest 15936 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_16000 : Pages alphaTest 16000 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_16064 : Pages alphaTest 16064 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_16128 : Pages alphaTest 16128 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_16192 : Pages alphaTest 16192 29 := pages_of_run (by decide +kernel)
theorem alphaGroup15 : Pages alphaTest 15360 861 := (pages_join (pages_join (pages_join alphaCheck_15360
  (pages_join alphaCheck_15424
  alphaCheck_15488))
  (pages_join (pages_join alphaCheck_15552
  alphaCheck_15616)
  (pages_join alphaCheck_15680
  alphaCheck_15744)))
  (pages_join (pages_join alphaCheck_15808
  (pages_join alphaCheck_15872
  alphaCheck_15936))
  (pages_join (pages_join alphaCheck_16000
  alphaCheck_16064)
  (pages_join alphaCheck_16128
  alphaCheck_16192))))
end SquareFreeLists.Bank
