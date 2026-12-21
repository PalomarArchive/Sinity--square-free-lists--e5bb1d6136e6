module

public import SquareFree.AlphaSetup

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem alphaCheck_14336 : Pages alphaTest 14336 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_14400 : Pages alphaTest 14400 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_14464 : Pages alphaTest 14464 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_14528 : Pages alphaTest 14528 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_14592 : Pages alphaTest 14592 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_14656 : Pages alphaTest 14656 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_14720 : Pages alphaTest 14720 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_14784 : Pages alphaTest 14784 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_14848 : Pages alphaTest 14848 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_14912 : Pages alphaTest 14912 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_14976 : Pages alphaTest 14976 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_15040 : Pages alphaTest 15040 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_15104 : Pages alphaTest 15104 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_15168 : Pages alphaTest 15168 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_15232 : Pages alphaTest 15232 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_15296 : Pages alphaTest 15296 64 := pages_of_run (by decide +kernel)
theorem alphaGroup14 : Pages alphaTest 14336 1024 := (pages_join (pages_join (pages_join (pages_join alphaCheck_14336
  alphaCheck_14400)
  (pages_join alphaCheck_14464
  alphaCheck_14528))
  (pages_join (pages_join alphaCheck_14592
  alphaCheck_14656)
  (pages_join alphaCheck_14720
  alphaCheck_14784)))
  (pages_join (pages_join (pages_join alphaCheck_14848
  alphaCheck_14912)
  (pages_join alphaCheck_14976
  alphaCheck_15040))
  (pages_join (pages_join alphaCheck_15104
  alphaCheck_15168)
  (pages_join alphaCheck_15232
  alphaCheck_15296))))
end SquareFreeLists.Bank
