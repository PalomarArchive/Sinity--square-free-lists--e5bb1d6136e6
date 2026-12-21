module

public import SquareFree.MixedCapTest

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem mixedPage10240 : Pages mixedTest 10240 64 := pages_of_run (by decide +kernel)
private theorem mixedPage10304 : Pages mixedTest 10304 64 := pages_of_run (by decide +kernel)
private theorem mixedPage10368 : Pages mixedTest 10368 64 := pages_of_run (by decide +kernel)
private theorem mixedPage10432 : Pages mixedTest 10432 64 := pages_of_run (by decide +kernel)
private theorem mixedPage10496 : Pages mixedTest 10496 64 := pages_of_run (by decide +kernel)
private theorem mixedPage10560 : Pages mixedTest 10560 64 := pages_of_run (by decide +kernel)
private theorem mixedPage10624 : Pages mixedTest 10624 64 := pages_of_run (by decide +kernel)
private theorem mixedPage10688 : Pages mixedTest 10688 64 := pages_of_run (by decide +kernel)
private theorem mixedPage10752 : Pages mixedTest 10752 64 := pages_of_run (by decide +kernel)
private theorem mixedPage10816 : Pages mixedTest 10816 64 := pages_of_run (by decide +kernel)
private theorem mixedPage10880 : Pages mixedTest 10880 64 := pages_of_run (by decide +kernel)
private theorem mixedPage10944 : Pages mixedTest 10944 64 := pages_of_run (by decide +kernel)
private theorem mixedPage11008 : Pages mixedTest 11008 64 := pages_of_run (by decide +kernel)
private theorem mixedPage11072 : Pages mixedTest 11072 64 := pages_of_run (by decide +kernel)
private theorem mixedPage11136 : Pages mixedTest 11136 64 := pages_of_run (by decide +kernel)
private theorem mixedPage11200 : Pages mixedTest 11200 64 := pages_of_run (by decide +kernel)
theorem mixedGroup10 : Pages mixedTest 10240 1024 := (pages_join (pages_join (pages_join (pages_join mixedPage10240
  mixedPage10304)
  (pages_join mixedPage10368
  mixedPage10432))
  (pages_join (pages_join mixedPage10496
  mixedPage10560)
  (pages_join mixedPage10624
  mixedPage10688)))
  (pages_join (pages_join (pages_join mixedPage10752
  mixedPage10816)
  (pages_join mixedPage10880
  mixedPage10944))
  (pages_join (pages_join mixedPage11008
  mixedPage11072)
  (pages_join mixedPage11136
  mixedPage11200))))
end SquareFreeLists.Bank
