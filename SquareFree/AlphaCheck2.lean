module

public import SquareFree.AlphaSetup

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem alphaCheck_2048 : Pages alphaTest 2048 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_2112 : Pages alphaTest 2112 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_2176 : Pages alphaTest 2176 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_2240 : Pages alphaTest 2240 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_2304 : Pages alphaTest 2304 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_2368 : Pages alphaTest 2368 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_2432 : Pages alphaTest 2432 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_2496 : Pages alphaTest 2496 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_2560 : Pages alphaTest 2560 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_2624 : Pages alphaTest 2624 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_2688 : Pages alphaTest 2688 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_2752 : Pages alphaTest 2752 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_2816 : Pages alphaTest 2816 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_2880 : Pages alphaTest 2880 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_2944 : Pages alphaTest 2944 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_3008 : Pages alphaTest 3008 64 := pages_of_run (by decide +kernel)
theorem alphaGroup2 : Pages alphaTest 2048 1024 := (pages_join (pages_join (pages_join (pages_join alphaCheck_2048
  alphaCheck_2112)
  (pages_join alphaCheck_2176
  alphaCheck_2240))
  (pages_join (pages_join alphaCheck_2304
  alphaCheck_2368)
  (pages_join alphaCheck_2432
  alphaCheck_2496)))
  (pages_join (pages_join (pages_join alphaCheck_2560
  alphaCheck_2624)
  (pages_join alphaCheck_2688
  alphaCheck_2752))
  (pages_join (pages_join alphaCheck_2816
  alphaCheck_2880)
  (pages_join alphaCheck_2944
  alphaCheck_3008))))
end SquareFreeLists.Bank
