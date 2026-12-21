module

public import SquareFree.MixedCapTest

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem mixedPage2048 : Pages mixedTest 2048 64 := pages_of_run (by decide +kernel)
private theorem mixedPage2112 : Pages mixedTest 2112 64 := pages_of_run (by decide +kernel)
private theorem mixedPage2176 : Pages mixedTest 2176 64 := pages_of_run (by decide +kernel)
private theorem mixedPage2240 : Pages mixedTest 2240 64 := pages_of_run (by decide +kernel)
private theorem mixedPage2304 : Pages mixedTest 2304 64 := pages_of_run (by decide +kernel)
private theorem mixedPage2368 : Pages mixedTest 2368 64 := pages_of_run (by decide +kernel)
private theorem mixedPage2432 : Pages mixedTest 2432 64 := pages_of_run (by decide +kernel)
private theorem mixedPage2496 : Pages mixedTest 2496 64 := pages_of_run (by decide +kernel)
private theorem mixedPage2560 : Pages mixedTest 2560 64 := pages_of_run (by decide +kernel)
private theorem mixedPage2624 : Pages mixedTest 2624 64 := pages_of_run (by decide +kernel)
private theorem mixedPage2688 : Pages mixedTest 2688 64 := pages_of_run (by decide +kernel)
private theorem mixedPage2752 : Pages mixedTest 2752 64 := pages_of_run (by decide +kernel)
private theorem mixedPage2816 : Pages mixedTest 2816 64 := pages_of_run (by decide +kernel)
private theorem mixedPage2880 : Pages mixedTest 2880 64 := pages_of_run (by decide +kernel)
private theorem mixedPage2944 : Pages mixedTest 2944 64 := pages_of_run (by decide +kernel)
private theorem mixedPage3008 : Pages mixedTest 3008 64 := pages_of_run (by decide +kernel)
theorem mixedGroup2 : Pages mixedTest 2048 1024 := (pages_join (pages_join (pages_join (pages_join mixedPage2048
  mixedPage2112)
  (pages_join mixedPage2176
  mixedPage2240))
  (pages_join (pages_join mixedPage2304
  mixedPage2368)
  (pages_join mixedPage2432
  mixedPage2496)))
  (pages_join (pages_join (pages_join mixedPage2560
  mixedPage2624)
  (pages_join mixedPage2688
  mixedPage2752))
  (pages_join (pages_join mixedPage2816
  mixedPage2880)
  (pages_join mixedPage2944
  mixedPage3008))))
end SquareFreeLists.Bank
