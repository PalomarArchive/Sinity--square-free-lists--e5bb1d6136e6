module

public import SquareFree.MixedCapTest

@[expose] public section

namespace SquareFreeLists.Bank
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem mixedPage11264 : Pages mixedTest 11264 64 := pages_of_run (by decide +kernel)
private theorem mixedPage11328 : Pages mixedTest 11328 64 := pages_of_run (by decide +kernel)
private theorem mixedPage11392 : Pages mixedTest 11392 64 := pages_of_run (by decide +kernel)
private theorem mixedPage11456 : Pages mixedTest 11456 64 := pages_of_run (by decide +kernel)
private theorem mixedPage11520 : Pages mixedTest 11520 64 := pages_of_run (by decide +kernel)
private theorem mixedPage11584 : Pages mixedTest 11584 64 := pages_of_run (by decide +kernel)
private theorem mixedPage11648 : Pages mixedTest 11648 64 := pages_of_run (by decide +kernel)
private theorem mixedPage11712 : Pages mixedTest 11712 64 := pages_of_run (by decide +kernel)
private theorem mixedPage11776 : Pages mixedTest 11776 64 := pages_of_run (by decide +kernel)
private theorem mixedPage11840 : Pages mixedTest 11840 64 := pages_of_run (by decide +kernel)
private theorem mixedPage11904 : Pages mixedTest 11904 64 := pages_of_run (by decide +kernel)
private theorem mixedPage11968 : Pages mixedTest 11968 64 := pages_of_run (by decide +kernel)
private theorem mixedPage12032 : Pages mixedTest 12032 64 := pages_of_run (by decide +kernel)
private theorem mixedPage12096 : Pages mixedTest 12096 64 := pages_of_run (by decide +kernel)
private theorem mixedPage12160 : Pages mixedTest 12160 64 := pages_of_run (by decide +kernel)
private theorem mixedPage12224 : Pages mixedTest 12224 64 := pages_of_run (by decide +kernel)
theorem mixedGroup11 : Pages mixedTest 11264 1024 := (pages_join (pages_join (pages_join (pages_join mixedPage11264
  mixedPage11328)
  (pages_join mixedPage11392
  mixedPage11456))
  (pages_join (pages_join mixedPage11520
  mixedPage11584)
  (pages_join mixedPage11648
  mixedPage11712)))
  (pages_join (pages_join (pages_join mixedPage11776
  mixedPage11840)
  (pages_join mixedPage11904
  mixedPage11968))
  (pages_join (pages_join mixedPage12032
  mixedPage12096)
  (pages_join mixedPage12160
  mixedPage12224))))
end SquareFreeLists.Bank
