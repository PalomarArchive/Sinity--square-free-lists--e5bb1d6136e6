module

public import SquareFree.MixedCapTest

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem mixedPage3072 : Pages mixedTest 3072 64 := pages_of_run (by decide +kernel)
private theorem mixedPage3136 : Pages mixedTest 3136 64 := pages_of_run (by decide +kernel)
private theorem mixedPage3200 : Pages mixedTest 3200 64 := pages_of_run (by decide +kernel)
private theorem mixedPage3264 : Pages mixedTest 3264 64 := pages_of_run (by decide +kernel)
private theorem mixedPage3328 : Pages mixedTest 3328 64 := pages_of_run (by decide +kernel)
private theorem mixedPage3392 : Pages mixedTest 3392 64 := pages_of_run (by decide +kernel)
private theorem mixedPage3456 : Pages mixedTest 3456 64 := pages_of_run (by decide +kernel)
private theorem mixedPage3520 : Pages mixedTest 3520 64 := pages_of_run (by decide +kernel)
private theorem mixedPage3584 : Pages mixedTest 3584 64 := pages_of_run (by decide +kernel)
private theorem mixedPage3648 : Pages mixedTest 3648 64 := pages_of_run (by decide +kernel)
private theorem mixedPage3712 : Pages mixedTest 3712 64 := pages_of_run (by decide +kernel)
private theorem mixedPage3776 : Pages mixedTest 3776 64 := pages_of_run (by decide +kernel)
private theorem mixedPage3840 : Pages mixedTest 3840 64 := pages_of_run (by decide +kernel)
private theorem mixedPage3904 : Pages mixedTest 3904 64 := pages_of_run (by decide +kernel)
private theorem mixedPage3968 : Pages mixedTest 3968 64 := pages_of_run (by decide +kernel)
private theorem mixedPage4032 : Pages mixedTest 4032 64 := pages_of_run (by decide +kernel)
theorem mixedGroup3 : Pages mixedTest 3072 1024 := (pages_join (pages_join (pages_join (pages_join mixedPage3072
  mixedPage3136)
  (pages_join mixedPage3200
  mixedPage3264))
  (pages_join (pages_join mixedPage3328
  mixedPage3392)
  (pages_join mixedPage3456
  mixedPage3520)))
  (pages_join (pages_join (pages_join mixedPage3584
  mixedPage3648)
  (pages_join mixedPage3712
  mixedPage3776))
  (pages_join (pages_join mixedPage3840
  mixedPage3904)
  (pages_join mixedPage3968
  mixedPage4032))))
end SquareFreeLists.Bank
