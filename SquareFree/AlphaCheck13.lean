module

public import SquareFree.AlphaSetup

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem alphaCheck_13312 : Pages alphaTest 13312 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_13376 : Pages alphaTest 13376 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_13440 : Pages alphaTest 13440 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_13504 : Pages alphaTest 13504 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_13568 : Pages alphaTest 13568 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_13632 : Pages alphaTest 13632 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_13696 : Pages alphaTest 13696 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_13760 : Pages alphaTest 13760 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_13824 : Pages alphaTest 13824 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_13888 : Pages alphaTest 13888 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_13952 : Pages alphaTest 13952 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_14016 : Pages alphaTest 14016 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_14080 : Pages alphaTest 14080 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_14144 : Pages alphaTest 14144 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_14208 : Pages alphaTest 14208 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_14272 : Pages alphaTest 14272 64 := pages_of_run (by decide +kernel)
theorem alphaGroup13 : Pages alphaTest 13312 1024 := (pages_join (pages_join (pages_join (pages_join alphaCheck_13312
  alphaCheck_13376)
  (pages_join alphaCheck_13440
  alphaCheck_13504))
  (pages_join (pages_join alphaCheck_13568
  alphaCheck_13632)
  (pages_join alphaCheck_13696
  alphaCheck_13760)))
  (pages_join (pages_join (pages_join alphaCheck_13824
  alphaCheck_13888)
  (pages_join alphaCheck_13952
  alphaCheck_14016))
  (pages_join (pages_join alphaCheck_14080
  alphaCheck_14144)
  (pages_join alphaCheck_14208
  alphaCheck_14272))))
end SquareFreeLists.Bank
