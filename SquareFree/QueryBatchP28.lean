module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece2637_0_0 : part store 2637 0 0 154 = true := by decide +kernel
private theorem piece2637_0_154 : part store 2637 0 154 154 = true := by decide +kernel
private theorem piece2637_0_308 : part store 2637 0 308 154 = true := by decide +kernel
private theorem piece2637_0_462 : part store 2637 0 462 154 = true := by decide +kernel
private theorem piece2637_0_616 : part store 2637 0 616 154 = true := by decide +kernel
private theorem piece2637_0_770 : rest store 2637 0 770 = true := by decide +kernel
theorem part28 : portion store 2637 1 := (portion.one (i:=2637) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=154) piece2637_0_0
(rest.prepend (a:=154) (n:=154) piece2637_0_154
(rest.prepend (a:=308) (n:=154) piece2637_0_308
(rest.prepend (a:=462) (n:=154) piece2637_0_462
(rest.prepend (a:=616) (n:=154) piece2637_0_616
piece2637_0_770)))))) (by decide +kernel))
end SquareFreeLists.QueryBatch
