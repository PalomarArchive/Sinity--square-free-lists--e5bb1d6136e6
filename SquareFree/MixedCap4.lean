module

public import SquareFree.MixedCapTest

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem mixedPage4096 : Pages mixedTest 4096 64 := pages_of_run (by decide +kernel)
private theorem mixedPage4160 : Pages mixedTest 4160 64 := pages_of_run (by decide +kernel)
private theorem mixedPage4224 : Pages mixedTest 4224 64 := pages_of_run (by decide +kernel)
private theorem mixedPage4288 : Pages mixedTest 4288 64 := pages_of_run (by decide +kernel)
private theorem mixedPage4352 : Pages mixedTest 4352 64 := pages_of_run (by decide +kernel)
private theorem mixedPage4416 : Pages mixedTest 4416 64 := pages_of_run (by decide +kernel)
private theorem mixedPage4480 : Pages mixedTest 4480 64 := pages_of_run (by decide +kernel)
private theorem mixedPage4544 : Pages mixedTest 4544 64 := pages_of_run (by decide +kernel)
private theorem mixedPage4608 : Pages mixedTest 4608 64 := pages_of_run (by decide +kernel)
private theorem mixedPage4672 : Pages mixedTest 4672 64 := pages_of_run (by decide +kernel)
private theorem mixedPage4736 : Pages mixedTest 4736 64 := pages_of_run (by decide +kernel)
private theorem mixedPage4800 : Pages mixedTest 4800 64 := pages_of_run (by decide +kernel)
private theorem mixedPage4864 : Pages mixedTest 4864 64 := pages_of_run (by decide +kernel)
private theorem mixedPage4928 : Pages mixedTest 4928 64 := pages_of_run (by decide +kernel)
private theorem mixedPage4992 : Pages mixedTest 4992 64 := pages_of_run (by decide +kernel)
private theorem mixedPage5056 : Pages mixedTest 5056 64 := pages_of_run (by decide +kernel)
theorem mixedGroup4 : Pages mixedTest 4096 1024 := (pages_join (pages_join (pages_join (pages_join mixedPage4096
  mixedPage4160)
  (pages_join mixedPage4224
  mixedPage4288))
  (pages_join (pages_join mixedPage4352
  mixedPage4416)
  (pages_join mixedPage4480
  mixedPage4544)))
  (pages_join (pages_join (pages_join mixedPage4608
  mixedPage4672)
  (pages_join mixedPage4736
  mixedPage4800))
  (pages_join (pages_join mixedPage4864
  mixedPage4928)
  (pages_join mixedPage4992
  mixedPage5056))))
end SquareFreeLists.Bank
