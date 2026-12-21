module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2670_0_0 : part store 2670 0 0 148 = true := by decide +kernel
private theorem piece2670_0_148 : part store 2670 0 148 148 = true := by decide +kernel
private theorem piece2670_0_296 : part store 2670 0 296 148 = true := by decide +kernel
private theorem piece2670_0_444 : part store 2670 0 444 148 = true := by decide +kernel
private theorem piece2670_0_592 : part store 2670 0 592 148 = true := by decide +kernel
private theorem piece2670_0_740 : rest store 2670 0 740 = true := by decide +kernel
theorem part40 : portion store 2670 1 := (portion.one (i:=2670) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=148) piece2670_0_0
(rest.prepend (a:=148) (n:=148) piece2670_0_148
(rest.prepend (a:=296) (n:=148) piece2670_0_296
(rest.prepend (a:=444) (n:=148) piece2670_0_444
(rest.prepend (a:=592) (n:=148) piece2670_0_592
piece2670_0_740)))))) (by decide +kernel))
end SquareFreeLists.QueryBatch
