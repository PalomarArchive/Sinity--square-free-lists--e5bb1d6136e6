module

public import SquareFree.AlphaSetup

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem alphaCheck_6144 : Pages alphaTest 6144 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_6208 : Pages alphaTest 6208 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_6272 : Pages alphaTest 6272 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_6336 : Pages alphaTest 6336 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_6400 : Pages alphaTest 6400 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_6464 : Pages alphaTest 6464 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_6528 : Pages alphaTest 6528 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_6592 : Pages alphaTest 6592 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_6656 : Pages alphaTest 6656 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_6720 : Pages alphaTest 6720 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_6784 : Pages alphaTest 6784 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_6848 : Pages alphaTest 6848 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_6912 : Pages alphaTest 6912 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_6976 : Pages alphaTest 6976 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_7040 : Pages alphaTest 7040 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_7104 : Pages alphaTest 7104 64 := pages_of_run (by decide +kernel)
theorem alphaGroup6 : Pages alphaTest 6144 1024 := (pages_join (pages_join (pages_join (pages_join alphaCheck_6144
  alphaCheck_6208)
  (pages_join alphaCheck_6272
  alphaCheck_6336))
  (pages_join (pages_join alphaCheck_6400
  alphaCheck_6464)
  (pages_join alphaCheck_6528
  alphaCheck_6592)))
  (pages_join (pages_join (pages_join alphaCheck_6656
  alphaCheck_6720)
  (pages_join alphaCheck_6784
  alphaCheck_6848))
  (pages_join (pages_join alphaCheck_6912
  alphaCheck_6976)
  (pages_join alphaCheck_7040
  alphaCheck_7104))))
end SquareFreeLists.Bank
