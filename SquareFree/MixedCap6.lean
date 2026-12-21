module

public import SquareFree.MixedCapTest

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem mixedPage6144 : Pages mixedTest 6144 64 := pages_of_run (by decide +kernel)
private theorem mixedPage6208 : Pages mixedTest 6208 64 := pages_of_run (by decide +kernel)
private theorem mixedPage6272 : Pages mixedTest 6272 64 := pages_of_run (by decide +kernel)
private theorem mixedPage6336 : Pages mixedTest 6336 64 := pages_of_run (by decide +kernel)
private theorem mixedPage6400 : Pages mixedTest 6400 64 := pages_of_run (by decide +kernel)
private theorem mixedPage6464 : Pages mixedTest 6464 64 := pages_of_run (by decide +kernel)
private theorem mixedPage6528 : Pages mixedTest 6528 64 := pages_of_run (by decide +kernel)
private theorem mixedPage6592 : Pages mixedTest 6592 64 := pages_of_run (by decide +kernel)
private theorem mixedPage6656 : Pages mixedTest 6656 64 := pages_of_run (by decide +kernel)
private theorem mixedPage6720 : Pages mixedTest 6720 64 := pages_of_run (by decide +kernel)
private theorem mixedPage6784 : Pages mixedTest 6784 64 := pages_of_run (by decide +kernel)
private theorem mixedPage6848 : Pages mixedTest 6848 64 := pages_of_run (by decide +kernel)
private theorem mixedPage6912 : Pages mixedTest 6912 64 := pages_of_run (by decide +kernel)
private theorem mixedPage6976 : Pages mixedTest 6976 64 := pages_of_run (by decide +kernel)
private theorem mixedPage7040 : Pages mixedTest 7040 64 := pages_of_run (by decide +kernel)
private theorem mixedPage7104 : Pages mixedTest 7104 64 := pages_of_run (by decide +kernel)
theorem mixedGroup6 : Pages mixedTest 6144 1024 := (pages_join (pages_join (pages_join (pages_join mixedPage6144
  mixedPage6208)
  (pages_join mixedPage6272
  mixedPage6336))
  (pages_join (pages_join mixedPage6400
  mixedPage6464)
  (pages_join mixedPage6528
  mixedPage6592)))
  (pages_join (pages_join (pages_join mixedPage6656
  mixedPage6720)
  (pages_join mixedPage6784
  mixedPage6848))
  (pages_join (pages_join mixedPage6912
  mixedPage6976)
  (pages_join mixedPage7040
  mixedPage7104))))
end SquareFreeLists.Bank
