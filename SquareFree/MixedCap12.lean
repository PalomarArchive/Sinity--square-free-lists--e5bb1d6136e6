module

public import SquareFree.MixedCapTest

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem mixedPage12288 : Pages mixedTest 12288 64 := pages_of_run (by decide +kernel)
private theorem mixedPage12352 : Pages mixedTest 12352 64 := pages_of_run (by decide +kernel)
private theorem mixedPage12416 : Pages mixedTest 12416 64 := pages_of_run (by decide +kernel)
private theorem mixedPage12480 : Pages mixedTest 12480 64 := pages_of_run (by decide +kernel)
private theorem mixedPage12544 : Pages mixedTest 12544 64 := pages_of_run (by decide +kernel)
private theorem mixedPage12608 : Pages mixedTest 12608 64 := pages_of_run (by decide +kernel)
private theorem mixedPage12672 : Pages mixedTest 12672 64 := pages_of_run (by decide +kernel)
private theorem mixedPage12736 : Pages mixedTest 12736 64 := pages_of_run (by decide +kernel)
private theorem mixedPage12800 : Pages mixedTest 12800 64 := pages_of_run (by decide +kernel)
private theorem mixedPage12864 : Pages mixedTest 12864 64 := pages_of_run (by decide +kernel)
private theorem mixedPage12928 : Pages mixedTest 12928 64 := pages_of_run (by decide +kernel)
private theorem mixedPage12992 : Pages mixedTest 12992 64 := pages_of_run (by decide +kernel)
private theorem mixedPage13056 : Pages mixedTest 13056 64 := pages_of_run (by decide +kernel)
private theorem mixedPage13120 : Pages mixedTest 13120 64 := pages_of_run (by decide +kernel)
private theorem mixedPage13184 : Pages mixedTest 13184 64 := pages_of_run (by decide +kernel)
private theorem mixedPage13248 : Pages mixedTest 13248 64 := pages_of_run (by decide +kernel)
theorem mixedGroup12 : Pages mixedTest 12288 1024 := (pages_join (pages_join (pages_join (pages_join mixedPage12288
  mixedPage12352)
  (pages_join mixedPage12416
  mixedPage12480))
  (pages_join (pages_join mixedPage12544
  mixedPage12608)
  (pages_join mixedPage12672
  mixedPage12736)))
  (pages_join (pages_join (pages_join mixedPage12800
  mixedPage12864)
  (pages_join mixedPage12928
  mixedPage12992))
  (pages_join (pages_join mixedPage13056
  mixedPage13120)
  (pages_join mixedPage13184
  mixedPage13248))))
end SquareFreeLists.Bank
