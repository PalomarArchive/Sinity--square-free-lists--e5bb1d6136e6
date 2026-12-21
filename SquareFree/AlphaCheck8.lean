module

public import SquareFree.AlphaSetup

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem alphaCheck_8192 : Pages alphaTest 8192 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_8256 : Pages alphaTest 8256 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_8320 : Pages alphaTest 8320 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_8384 : Pages alphaTest 8384 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_8448 : Pages alphaTest 8448 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_8512 : Pages alphaTest 8512 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_8576 : Pages alphaTest 8576 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_8640 : Pages alphaTest 8640 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_8704 : Pages alphaTest 8704 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_8768 : Pages alphaTest 8768 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_8832 : Pages alphaTest 8832 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_8896 : Pages alphaTest 8896 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_8960 : Pages alphaTest 8960 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_9024 : Pages alphaTest 9024 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_9088 : Pages alphaTest 9088 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_9152 : Pages alphaTest 9152 64 := pages_of_run (by decide +kernel)
theorem alphaGroup8 : Pages alphaTest 8192 1024 := (pages_join (pages_join (pages_join (pages_join alphaCheck_8192
  alphaCheck_8256)
  (pages_join alphaCheck_8320
  alphaCheck_8384))
  (pages_join (pages_join alphaCheck_8448
  alphaCheck_8512)
  (pages_join alphaCheck_8576
  alphaCheck_8640)))
  (pages_join (pages_join (pages_join alphaCheck_8704
  alphaCheck_8768)
  (pages_join alphaCheck_8832
  alphaCheck_8896))
  (pages_join (pages_join alphaCheck_8960
  alphaCheck_9024)
  (pages_join alphaCheck_9088
  alphaCheck_9152))))
end SquareFreeLists.Bank
