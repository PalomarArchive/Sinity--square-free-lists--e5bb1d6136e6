module

public import SquareFree.MixedCapTest

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem mixedPage15360 : Pages mixedTest 15360 64 := pages_of_run (by decide +kernel)
private theorem mixedPage15424 : Pages mixedTest 15424 64 := pages_of_run (by decide +kernel)
private theorem mixedPage15488 : Pages mixedTest 15488 64 := pages_of_run (by decide +kernel)
private theorem mixedPage15552 : Pages mixedTest 15552 64 := pages_of_run (by decide +kernel)
private theorem mixedPage15616 : Pages mixedTest 15616 64 := pages_of_run (by decide +kernel)
private theorem mixedPage15680 : Pages mixedTest 15680 64 := pages_of_run (by decide +kernel)
private theorem mixedPage15744 : Pages mixedTest 15744 64 := pages_of_run (by decide +kernel)
private theorem mixedPage15808 : Pages mixedTest 15808 64 := pages_of_run (by decide +kernel)
private theorem mixedPage15872 : Pages mixedTest 15872 64 := pages_of_run (by decide +kernel)
private theorem mixedPage15936 : Pages mixedTest 15936 64 := pages_of_run (by decide +kernel)
private theorem mixedPage16000 : Pages mixedTest 16000 64 := pages_of_run (by decide +kernel)
private theorem mixedPage16064 : Pages mixedTest 16064 64 := pages_of_run (by decide +kernel)
private theorem mixedPage16128 : Pages mixedTest 16128 64 := pages_of_run (by decide +kernel)
private theorem mixedPage16192 : Pages mixedTest 16192 29 := pages_of_run (by decide +kernel)
theorem mixedGroup15 : Pages mixedTest 15360 861 := (pages_join (pages_join (pages_join mixedPage15360
  (pages_join mixedPage15424
  mixedPage15488))
  (pages_join (pages_join mixedPage15552
  mixedPage15616)
  (pages_join mixedPage15680
  mixedPage15744)))
  (pages_join (pages_join mixedPage15808
  (pages_join mixedPage15872
  mixedPage15936))
  (pages_join (pages_join mixedPage16000
  mixedPage16064)
  (pages_join mixedPage16128
  mixedPage16192))))
end SquareFreeLists.Bank
