module

public import SquareFree.MixedCapTest

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem mixedPage1024 : Pages mixedTest 1024 64 := pages_of_run (by decide +kernel)
private theorem mixedPage1088 : Pages mixedTest 1088 64 := pages_of_run (by decide +kernel)
private theorem mixedPage1152 : Pages mixedTest 1152 64 := pages_of_run (by decide +kernel)
private theorem mixedPage1216 : Pages mixedTest 1216 64 := pages_of_run (by decide +kernel)
private theorem mixedPage1280 : Pages mixedTest 1280 64 := pages_of_run (by decide +kernel)
private theorem mixedPage1344 : Pages mixedTest 1344 64 := pages_of_run (by decide +kernel)
private theorem mixedPage1408 : Pages mixedTest 1408 64 := pages_of_run (by decide +kernel)
private theorem mixedPage1472 : Pages mixedTest 1472 64 := pages_of_run (by decide +kernel)
private theorem mixedPage1536 : Pages mixedTest 1536 64 := pages_of_run (by decide +kernel)
private theorem mixedPage1600 : Pages mixedTest 1600 64 := pages_of_run (by decide +kernel)
private theorem mixedPage1664 : Pages mixedTest 1664 64 := pages_of_run (by decide +kernel)
private theorem mixedPage1728 : Pages mixedTest 1728 64 := pages_of_run (by decide +kernel)
private theorem mixedPage1792 : Pages mixedTest 1792 64 := pages_of_run (by decide +kernel)
private theorem mixedPage1856 : Pages mixedTest 1856 64 := pages_of_run (by decide +kernel)
private theorem mixedPage1920 : Pages mixedTest 1920 64 := pages_of_run (by decide +kernel)
private theorem mixedPage1984 : Pages mixedTest 1984 64 := pages_of_run (by decide +kernel)
theorem mixedGroup1 : Pages mixedTest 1024 1024 := (pages_join (pages_join (pages_join (pages_join mixedPage1024
  mixedPage1088)
  (pages_join mixedPage1152
  mixedPage1216))
  (pages_join (pages_join mixedPage1280
  mixedPage1344)
  (pages_join mixedPage1408
  mixedPage1472)))
  (pages_join (pages_join (pages_join mixedPage1536
  mixedPage1600)
  (pages_join mixedPage1664
  mixedPage1728))
  (pages_join (pages_join mixedPage1792
  mixedPage1856)
  (pages_join mixedPage1920
  mixedPage1984))))
end SquareFreeLists.Bank
