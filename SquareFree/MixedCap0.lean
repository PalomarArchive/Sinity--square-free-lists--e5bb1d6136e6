module

public import SquareFree.MixedCapTest

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem mixedPage0 : Pages mixedTest 0 64 := pages_of_run (by decide +kernel)
private theorem mixedPage64 : Pages mixedTest 64 64 := pages_of_run (by decide +kernel)
private theorem mixedPage128 : Pages mixedTest 128 64 := pages_of_run (by decide +kernel)
private theorem mixedPage192 : Pages mixedTest 192 64 := pages_of_run (by decide +kernel)
private theorem mixedPage256 : Pages mixedTest 256 64 := pages_of_run (by decide +kernel)
private theorem mixedPage320 : Pages mixedTest 320 64 := pages_of_run (by decide +kernel)
private theorem mixedPage384 : Pages mixedTest 384 64 := pages_of_run (by decide +kernel)
private theorem mixedPage448 : Pages mixedTest 448 64 := pages_of_run (by decide +kernel)
private theorem mixedPage512 : Pages mixedTest 512 64 := pages_of_run (by decide +kernel)
private theorem mixedPage576 : Pages mixedTest 576 64 := pages_of_run (by decide +kernel)
private theorem mixedPage640 : Pages mixedTest 640 64 := pages_of_run (by decide +kernel)
private theorem mixedPage704 : Pages mixedTest 704 64 := pages_of_run (by decide +kernel)
private theorem mixedPage768 : Pages mixedTest 768 64 := pages_of_run (by decide +kernel)
private theorem mixedPage832 : Pages mixedTest 832 64 := pages_of_run (by decide +kernel)
private theorem mixedPage896 : Pages mixedTest 896 64 := pages_of_run (by decide +kernel)
private theorem mixedPage960 : Pages mixedTest 960 64 := pages_of_run (by decide +kernel)
theorem mixedGroup0 : Pages mixedTest 0 1024 := (pages_join (pages_join (pages_join (pages_join mixedPage0
  mixedPage64)
  (pages_join mixedPage128
  mixedPage192))
  (pages_join (pages_join mixedPage256
  mixedPage320)
  (pages_join mixedPage384
  mixedPage448)))
  (pages_join (pages_join (pages_join mixedPage512
  mixedPage576)
  (pages_join mixedPage640
  mixedPage704))
  (pages_join (pages_join mixedPage768
  mixedPage832)
  (pages_join mixedPage896
  mixedPage960))))
end SquareFreeLists.Bank
