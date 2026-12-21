module

public import SquareFree.MixedCapTest

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem mixedPage9216 : Pages mixedTest 9216 64 := pages_of_run (by decide +kernel)
private theorem mixedPage9280 : Pages mixedTest 9280 64 := pages_of_run (by decide +kernel)
private theorem mixedPage9344 : Pages mixedTest 9344 64 := pages_of_run (by decide +kernel)
private theorem mixedPage9408 : Pages mixedTest 9408 64 := pages_of_run (by decide +kernel)
private theorem mixedPage9472 : Pages mixedTest 9472 64 := pages_of_run (by decide +kernel)
private theorem mixedPage9536 : Pages mixedTest 9536 64 := pages_of_run (by decide +kernel)
private theorem mixedPage9600 : Pages mixedTest 9600 64 := pages_of_run (by decide +kernel)
private theorem mixedPage9664 : Pages mixedTest 9664 64 := pages_of_run (by decide +kernel)
private theorem mixedPage9728 : Pages mixedTest 9728 64 := pages_of_run (by decide +kernel)
private theorem mixedPage9792 : Pages mixedTest 9792 64 := pages_of_run (by decide +kernel)
private theorem mixedPage9856 : Pages mixedTest 9856 64 := pages_of_run (by decide +kernel)
private theorem mixedPage9920 : Pages mixedTest 9920 64 := pages_of_run (by decide +kernel)
private theorem mixedPage9984 : Pages mixedTest 9984 64 := pages_of_run (by decide +kernel)
private theorem mixedPage10048 : Pages mixedTest 10048 64 := pages_of_run (by decide +kernel)
private theorem mixedPage10112 : Pages mixedTest 10112 64 := pages_of_run (by decide +kernel)
private theorem mixedPage10176 : Pages mixedTest 10176 64 := pages_of_run (by decide +kernel)
theorem mixedGroup9 : Pages mixedTest 9216 1024 := (pages_join (pages_join (pages_join (pages_join mixedPage9216
  mixedPage9280)
  (pages_join mixedPage9344
  mixedPage9408))
  (pages_join (pages_join mixedPage9472
  mixedPage9536)
  (pages_join mixedPage9600
  mixedPage9664)))
  (pages_join (pages_join (pages_join mixedPage9728
  mixedPage9792)
  (pages_join mixedPage9856
  mixedPage9920))
  (pages_join (pages_join mixedPage9984
  mixedPage10048)
  (pages_join mixedPage10112
  mixedPage10176))))
end SquareFreeLists.Bank
