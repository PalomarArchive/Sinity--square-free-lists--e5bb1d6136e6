module

public import SquareFree.AlphaSetup

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem alphaCheck_12288 : Pages alphaTest 12288 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_12352 : Pages alphaTest 12352 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_12416 : Pages alphaTest 12416 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_12480 : Pages alphaTest 12480 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_12544 : Pages alphaTest 12544 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_12608 : Pages alphaTest 12608 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_12672 : Pages alphaTest 12672 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_12736 : Pages alphaTest 12736 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_12800 : Pages alphaTest 12800 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_12864 : Pages alphaTest 12864 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_12928 : Pages alphaTest 12928 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_12992 : Pages alphaTest 12992 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_13056 : Pages alphaTest 13056 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_13120 : Pages alphaTest 13120 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_13184 : Pages alphaTest 13184 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_13248 : Pages alphaTest 13248 64 := pages_of_run (by decide +kernel)
theorem alphaGroup12 : Pages alphaTest 12288 1024 := (pages_join (pages_join (pages_join (pages_join alphaCheck_12288
  alphaCheck_12352)
  (pages_join alphaCheck_12416
  alphaCheck_12480))
  (pages_join (pages_join alphaCheck_12544
  alphaCheck_12608)
  (pages_join alphaCheck_12672
  alphaCheck_12736)))
  (pages_join (pages_join (pages_join alphaCheck_12800
  alphaCheck_12864)
  (pages_join alphaCheck_12928
  alphaCheck_12992))
  (pages_join (pages_join alphaCheck_13056
  alphaCheck_13120)
  (pages_join alphaCheck_13184
  alphaCheck_13248))))
end SquareFreeLists.Bank
