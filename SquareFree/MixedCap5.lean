module

public import SquareFree.MixedCapTest

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem mixedPage5120 : Pages mixedTest 5120 64 := pages_of_run (by decide +kernel)
private theorem mixedPage5184 : Pages mixedTest 5184 64 := pages_of_run (by decide +kernel)
private theorem mixedPage5248 : Pages mixedTest 5248 64 := pages_of_run (by decide +kernel)
private theorem mixedPage5312 : Pages mixedTest 5312 64 := pages_of_run (by decide +kernel)
private theorem mixedPage5376 : Pages mixedTest 5376 64 := pages_of_run (by decide +kernel)
private theorem mixedPage5440 : Pages mixedTest 5440 64 := pages_of_run (by decide +kernel)
private theorem mixedPage5504 : Pages mixedTest 5504 64 := pages_of_run (by decide +kernel)
private theorem mixedPage5568 : Pages mixedTest 5568 64 := pages_of_run (by decide +kernel)
private theorem mixedPage5632 : Pages mixedTest 5632 64 := pages_of_run (by decide +kernel)
private theorem mixedPage5696 : Pages mixedTest 5696 64 := pages_of_run (by decide +kernel)
private theorem mixedPage5760 : Pages mixedTest 5760 64 := pages_of_run (by decide +kernel)
private theorem mixedPage5824 : Pages mixedTest 5824 64 := pages_of_run (by decide +kernel)
private theorem mixedPage5888 : Pages mixedTest 5888 64 := pages_of_run (by decide +kernel)
private theorem mixedPage5952 : Pages mixedTest 5952 64 := pages_of_run (by decide +kernel)
private theorem mixedPage6016 : Pages mixedTest 6016 64 := pages_of_run (by decide +kernel)
private theorem mixedPage6080 : Pages mixedTest 6080 64 := pages_of_run (by decide +kernel)
theorem mixedGroup5 : Pages mixedTest 5120 1024 := (pages_join (pages_join (pages_join (pages_join mixedPage5120
  mixedPage5184)
  (pages_join mixedPage5248
  mixedPage5312))
  (pages_join (pages_join mixedPage5376
  mixedPage5440)
  (pages_join mixedPage5504
  mixedPage5568)))
  (pages_join (pages_join (pages_join mixedPage5632
  mixedPage5696)
  (pages_join mixedPage5760
  mixedPage5824))
  (pages_join (pages_join mixedPage5888
  mixedPage5952)
  (pages_join mixedPage6016
  mixedPage6080))))
end SquareFreeLists.Bank
