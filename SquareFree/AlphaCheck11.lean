module

public import SquareFree.AlphaSetup

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem alphaCheck_11264 : Pages alphaTest 11264 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_11328 : Pages alphaTest 11328 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_11392 : Pages alphaTest 11392 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_11456 : Pages alphaTest 11456 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_11520 : Pages alphaTest 11520 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_11584 : Pages alphaTest 11584 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_11648 : Pages alphaTest 11648 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_11712 : Pages alphaTest 11712 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_11776 : Pages alphaTest 11776 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_11840 : Pages alphaTest 11840 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_11904 : Pages alphaTest 11904 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_11968 : Pages alphaTest 11968 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_12032 : Pages alphaTest 12032 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_12096 : Pages alphaTest 12096 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_12160 : Pages alphaTest 12160 64 := pages_of_run (by decide +kernel)
private theorem alphaCheck_12224 : Pages alphaTest 12224 64 := pages_of_run (by decide +kernel)
theorem alphaGroup11 : Pages alphaTest 11264 1024 := (pages_join (pages_join (pages_join (pages_join alphaCheck_11264
  alphaCheck_11328)
  (pages_join alphaCheck_11392
  alphaCheck_11456))
  (pages_join (pages_join alphaCheck_11520
  alphaCheck_11584)
  (pages_join alphaCheck_11648
  alphaCheck_11712)))
  (pages_join (pages_join (pages_join alphaCheck_11776
  alphaCheck_11840)
  (pages_join alphaCheck_11904
  alphaCheck_11968))
  (pages_join (pages_join alphaCheck_12032
  alphaCheck_12096)
  (pages_join alphaCheck_12160
  alphaCheck_12224))))
end SquareFreeLists.Bank
