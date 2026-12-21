module

public import SquareFree.MixedCapTest

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem mixedPage7168 : Pages mixedTest 7168 64 := pages_of_run (by decide +kernel)
private theorem mixedPage7232 : Pages mixedTest 7232 64 := pages_of_run (by decide +kernel)
private theorem mixedPage7296 : Pages mixedTest 7296 64 := pages_of_run (by decide +kernel)
private theorem mixedPage7360 : Pages mixedTest 7360 64 := pages_of_run (by decide +kernel)
private theorem mixedPage7424 : Pages mixedTest 7424 64 := pages_of_run (by decide +kernel)
private theorem mixedPage7488 : Pages mixedTest 7488 64 := pages_of_run (by decide +kernel)
private theorem mixedPage7552 : Pages mixedTest 7552 64 := pages_of_run (by decide +kernel)
private theorem mixedPage7616 : Pages mixedTest 7616 64 := pages_of_run (by decide +kernel)
private theorem mixedPage7680 : Pages mixedTest 7680 64 := pages_of_run (by decide +kernel)
private theorem mixedPage7744 : Pages mixedTest 7744 64 := pages_of_run (by decide +kernel)
private theorem mixedPage7808 : Pages mixedTest 7808 64 := pages_of_run (by decide +kernel)
private theorem mixedPage7872 : Pages mixedTest 7872 64 := pages_of_run (by decide +kernel)
private theorem mixedPage7936 : Pages mixedTest 7936 64 := pages_of_run (by decide +kernel)
private theorem mixedPage8000 : Pages mixedTest 8000 64 := pages_of_run (by decide +kernel)
private theorem mixedPage8064 : Pages mixedTest 8064 64 := pages_of_run (by decide +kernel)
private theorem mixedPage8128 : Pages mixedTest 8128 64 := pages_of_run (by decide +kernel)
theorem mixedGroup7 : Pages mixedTest 7168 1024 := (pages_join (pages_join (pages_join (pages_join mixedPage7168
  mixedPage7232)
  (pages_join mixedPage7296
  mixedPage7360))
  (pages_join (pages_join mixedPage7424
  mixedPage7488)
  (pages_join mixedPage7552
  mixedPage7616)))
  (pages_join (pages_join (pages_join mixedPage7680
  mixedPage7744)
  (pages_join mixedPage7808
  mixedPage7872))
  (pages_join (pages_join mixedPage7936
  mixedPage8000)
  (pages_join mixedPage8064
  mixedPage8128))))
end SquareFreeLists.Bank
