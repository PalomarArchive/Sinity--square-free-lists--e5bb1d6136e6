module

public import SquareFree.AlphaSetup

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem alphaCheck_0 : Pages alphaTest 0 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_64 : Pages alphaTest 64 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_128 : Pages alphaTest 128 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_192 : Pages alphaTest 192 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_256 : Pages alphaTest 256 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_320 : Pages alphaTest 320 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_384 : Pages alphaTest 384 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_448 : Pages alphaTest 448 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_512 : Pages alphaTest 512 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_576 : Pages alphaTest 576 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_640 : Pages alphaTest 640 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_704 : Pages alphaTest 704 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_768 : Pages alphaTest 768 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_832 : Pages alphaTest 832 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_896 : Pages alphaTest 896 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_960 : Pages alphaTest 960 64 := pages_of_run (by decide +kernel)
theorem alphaGroup0 : Pages alphaTest 0 1024 := (pages_join (pages_join (pages_join (pages_join alphaCheck_0
  alphaCheck_64)
  (pages_join alphaCheck_128
  alphaCheck_192))
  (pages_join (pages_join alphaCheck_256
  alphaCheck_320)
  (pages_join alphaCheck_384
  alphaCheck_448)))
  (pages_join (pages_join (pages_join alphaCheck_512
  alphaCheck_576)
  (pages_join alphaCheck_640
  alphaCheck_704))
  (pages_join (pages_join alphaCheck_768
  alphaCheck_832)
  (pages_join alphaCheck_896
  alphaCheck_960))))
end SquareFreeLists.Bank
