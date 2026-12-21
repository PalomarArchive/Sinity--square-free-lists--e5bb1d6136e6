module

public import SquareFree.MixedCapTest

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem mixedPage14336 : Pages mixedTest 14336 64 := pages_of_run (by decide +kernel)
private theorem mixedPage14400 : Pages mixedTest 14400 64 := pages_of_run (by decide +kernel)
private theorem mixedPage14464 : Pages mixedTest 14464 64 := pages_of_run (by decide +kernel)
private theorem mixedPage14528 : Pages mixedTest 14528 64 := pages_of_run (by decide +kernel)
private theorem mixedPage14592 : Pages mixedTest 14592 64 := pages_of_run (by decide +kernel)
private theorem mixedPage14656 : Pages mixedTest 14656 64 := pages_of_run (by decide +kernel)
private theorem mixedPage14720 : Pages mixedTest 14720 64 := pages_of_run (by decide +kernel)
private theorem mixedPage14784 : Pages mixedTest 14784 64 := pages_of_run (by decide +kernel)
private theorem mixedPage14848 : Pages mixedTest 14848 64 := pages_of_run (by decide +kernel)
private theorem mixedPage14912 : Pages mixedTest 14912 64 := pages_of_run (by decide +kernel)
private theorem mixedPage14976 : Pages mixedTest 14976 64 := pages_of_run (by decide +kernel)
private theorem mixedPage15040 : Pages mixedTest 15040 64 := pages_of_run (by decide +kernel)
private theorem mixedPage15104 : Pages mixedTest 15104 64 := pages_of_run (by decide +kernel)
private theorem mixedPage15168 : Pages mixedTest 15168 64 := pages_of_run (by decide +kernel)
private theorem mixedPage15232 : Pages mixedTest 15232 64 := pages_of_run (by decide +kernel)
private theorem mixedPage15296 : Pages mixedTest 15296 64 := pages_of_run (by decide +kernel)
theorem mixedGroup14 : Pages mixedTest 14336 1024 := (pages_join (pages_join (pages_join (pages_join mixedPage14336
  mixedPage14400)
  (pages_join mixedPage14464
  mixedPage14528))
  (pages_join (pages_join mixedPage14592
  mixedPage14656)
  (pages_join mixedPage14720
  mixedPage14784)))
  (pages_join (pages_join (pages_join mixedPage14848
  mixedPage14912)
  (pages_join mixedPage14976
  mixedPage15040))
  (pages_join (pages_join mixedPage15104
  mixedPage15168)
  (pages_join mixedPage15232
  mixedPage15296))))
end SquareFreeLists.Bank
