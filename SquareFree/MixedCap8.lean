module

public import SquareFree.MixedCapTest

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem mixedPage8192 : Pages mixedTest 8192 64 := pages_of_run (by decide +kernel)
private theorem mixedPage8256 : Pages mixedTest 8256 64 := pages_of_run (by decide +kernel)
private theorem mixedPage8320 : Pages mixedTest 8320 64 := pages_of_run (by decide +kernel)
private theorem mixedPage8384 : Pages mixedTest 8384 64 := pages_of_run (by decide +kernel)
private theorem mixedPage8448 : Pages mixedTest 8448 64 := pages_of_run (by decide +kernel)
private theorem mixedPage8512 : Pages mixedTest 8512 64 := pages_of_run (by decide +kernel)
private theorem mixedPage8576 : Pages mixedTest 8576 64 := pages_of_run (by decide +kernel)
private theorem mixedPage8640 : Pages mixedTest 8640 64 := pages_of_run (by decide +kernel)
private theorem mixedPage8704 : Pages mixedTest 8704 64 := pages_of_run (by decide +kernel)
private theorem mixedPage8768 : Pages mixedTest 8768 64 := pages_of_run (by decide +kernel)
private theorem mixedPage8832 : Pages mixedTest 8832 64 := pages_of_run (by decide +kernel)
private theorem mixedPage8896 : Pages mixedTest 8896 64 := pages_of_run (by decide +kernel)
private theorem mixedPage8960 : Pages mixedTest 8960 64 := pages_of_run (by decide +kernel)
private theorem mixedPage9024 : Pages mixedTest 9024 64 := pages_of_run (by decide +kernel)
private theorem mixedPage9088 : Pages mixedTest 9088 64 := pages_of_run (by decide +kernel)
private theorem mixedPage9152 : Pages mixedTest 9152 64 := pages_of_run (by decide +kernel)
theorem mixedGroup8 : Pages mixedTest 8192 1024 := (pages_join (pages_join (pages_join (pages_join mixedPage8192
  mixedPage8256)
  (pages_join mixedPage8320
  mixedPage8384))
  (pages_join (pages_join mixedPage8448
  mixedPage8512)
  (pages_join mixedPage8576
  mixedPage8640)))
  (pages_join (pages_join (pages_join mixedPage8704
  mixedPage8768)
  (pages_join mixedPage8832
  mixedPage8896))
  (pages_join (pages_join mixedPage8960
  mixedPage9024)
  (pages_join mixedPage9088
  mixedPage9152))))
end SquareFreeLists.Bank
