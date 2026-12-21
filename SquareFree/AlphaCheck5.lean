module

public import SquareFree.AlphaSetup

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem alphaCheck_5120 : Pages alphaTest 5120 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_5184 : Pages alphaTest 5184 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_5248 : Pages alphaTest 5248 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_5312 : Pages alphaTest 5312 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_5376 : Pages alphaTest 5376 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_5440 : Pages alphaTest 5440 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_5504 : Pages alphaTest 5504 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_5568 : Pages alphaTest 5568 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_5632 : Pages alphaTest 5632 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_5696 : Pages alphaTest 5696 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_5760 : Pages alphaTest 5760 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_5824 : Pages alphaTest 5824 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_5888 : Pages alphaTest 5888 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_5952 : Pages alphaTest 5952 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_6016 : Pages alphaTest 6016 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_6080 : Pages alphaTest 6080 64 := pages_of_run (by decide +kernel)
theorem alphaGroup5 : Pages alphaTest 5120 1024 := (pages_join (pages_join (pages_join (pages_join alphaCheck_5120
  alphaCheck_5184)
  (pages_join alphaCheck_5248
  alphaCheck_5312))
  (pages_join (pages_join alphaCheck_5376
  alphaCheck_5440)
  (pages_join alphaCheck_5504
  alphaCheck_5568)))
  (pages_join (pages_join (pages_join alphaCheck_5632
  alphaCheck_5696)
  (pages_join alphaCheck_5760
  alphaCheck_5824))
  (pages_join (pages_join alphaCheck_5888
  alphaCheck_5952)
  (pages_join alphaCheck_6016
  alphaCheck_6080))))
end SquareFreeLists.Bank
