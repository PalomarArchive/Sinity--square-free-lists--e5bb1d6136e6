module

public import SquareFree.AlphaSetup

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem alphaCheck_10240 : Pages alphaTest 10240 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_10304 : Pages alphaTest 10304 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_10368 : Pages alphaTest 10368 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_10432 : Pages alphaTest 10432 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_10496 : Pages alphaTest 10496 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_10560 : Pages alphaTest 10560 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_10624 : Pages alphaTest 10624 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_10688 : Pages alphaTest 10688 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_10752 : Pages alphaTest 10752 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_10816 : Pages alphaTest 10816 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_10880 : Pages alphaTest 10880 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_10944 : Pages alphaTest 10944 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_11008 : Pages alphaTest 11008 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_11072 : Pages alphaTest 11072 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_11136 : Pages alphaTest 11136 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_11200 : Pages alphaTest 11200 64 := pages_of_run (by decide +kernel)
theorem alphaGroup10 : Pages alphaTest 10240 1024 := (pages_join (pages_join (pages_join (pages_join alphaCheck_10240
  alphaCheck_10304)
  (pages_join alphaCheck_10368
  alphaCheck_10432))
  (pages_join (pages_join alphaCheck_10496
  alphaCheck_10560)
  (pages_join alphaCheck_10624
  alphaCheck_10688)))
  (pages_join (pages_join (pages_join alphaCheck_10752
  alphaCheck_10816)
  (pages_join alphaCheck_10880
  alphaCheck_10944))
  (pages_join (pages_join alphaCheck_11008
  alphaCheck_11072)
  (pages_join alphaCheck_11136
  alphaCheck_11200))))
end SquareFreeLists.Bank
