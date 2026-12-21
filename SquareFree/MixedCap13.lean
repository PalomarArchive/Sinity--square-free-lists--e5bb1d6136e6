module

public import SquareFree.MixedCapTest

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem mixedPage13312 : Pages mixedTest 13312 64 := pages_of_run (by decide +kernel)
private theorem mixedPage13376 : Pages mixedTest 13376 64 := pages_of_run (by decide +kernel)
private theorem mixedPage13440 : Pages mixedTest 13440 64 := pages_of_run (by decide +kernel)
private theorem mixedPage13504 : Pages mixedTest 13504 64 := pages_of_run (by decide +kernel)
private theorem mixedPage13568 : Pages mixedTest 13568 64 := pages_of_run (by decide +kernel)
private theorem mixedPage13632 : Pages mixedTest 13632 64 := pages_of_run (by decide +kernel)
private theorem mixedPage13696 : Pages mixedTest 13696 64 := pages_of_run (by decide +kernel)
private theorem mixedPage13760 : Pages mixedTest 13760 64 := pages_of_run (by decide +kernel)
private theorem mixedPage13824 : Pages mixedTest 13824 64 := pages_of_run (by decide +kernel)
private theorem mixedPage13888 : Pages mixedTest 13888 64 := pages_of_run (by decide +kernel)
private theorem mixedPage13952 : Pages mixedTest 13952 64 := pages_of_run (by decide +kernel)
private theorem mixedPage14016 : Pages mixedTest 14016 64 := pages_of_run (by decide +kernel)
private theorem mixedPage14080 : Pages mixedTest 14080 64 := pages_of_run (by decide +kernel)
private theorem mixedPage14144 : Pages mixedTest 14144 64 := pages_of_run (by decide +kernel)
private theorem mixedPage14208 : Pages mixedTest 14208 64 := pages_of_run (by decide +kernel)
private theorem mixedPage14272 : Pages mixedTest 14272 64 := pages_of_run (by decide +kernel)
theorem mixedGroup13 : Pages mixedTest 13312 1024 := (pages_join (pages_join (pages_join (pages_join mixedPage13312
  mixedPage13376)
  (pages_join mixedPage13440
  mixedPage13504))
  (pages_join (pages_join mixedPage13568
  mixedPage13632)
  (pages_join mixedPage13696
  mixedPage13760)))
  (pages_join (pages_join (pages_join mixedPage13824
  mixedPage13888)
  (pages_join mixedPage13952
  mixedPage14016))
  (pages_join (pages_join mixedPage14080
  mixedPage14144)
  (pages_join mixedPage14208
  mixedPage14272))))
end SquareFreeLists.Bank
