module

public import SquareFree.AlphaSetup

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem alphaCheck_4096 : Pages alphaTest 4096 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_4160 : Pages alphaTest 4160 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_4224 : Pages alphaTest 4224 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_4288 : Pages alphaTest 4288 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_4352 : Pages alphaTest 4352 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_4416 : Pages alphaTest 4416 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_4480 : Pages alphaTest 4480 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_4544 : Pages alphaTest 4544 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_4608 : Pages alphaTest 4608 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_4672 : Pages alphaTest 4672 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_4736 : Pages alphaTest 4736 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_4800 : Pages alphaTest 4800 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_4864 : Pages alphaTest 4864 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_4928 : Pages alphaTest 4928 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_4992 : Pages alphaTest 4992 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_5056 : Pages alphaTest 5056 64 := pages_of_run (by decide +kernel)
theorem alphaGroup4 : Pages alphaTest 4096 1024 := (pages_join (pages_join (pages_join (pages_join alphaCheck_4096
  alphaCheck_4160)
  (pages_join alphaCheck_4224
  alphaCheck_4288))
  (pages_join (pages_join alphaCheck_4352
  alphaCheck_4416)
  (pages_join alphaCheck_4480
  alphaCheck_4544)))
  (pages_join (pages_join (pages_join alphaCheck_4608
  alphaCheck_4672)
  (pages_join alphaCheck_4736
  alphaCheck_4800))
  (pages_join (pages_join alphaCheck_4864
  alphaCheck_4928)
  (pages_join alphaCheck_4992
  alphaCheck_5056))))
end SquareFreeLists.Bank
