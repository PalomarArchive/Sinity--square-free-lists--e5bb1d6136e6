module

public import SquareFree.ActualTables
public import SquareFree.Alpha
public import SquareFree.ActualArithmetic
public import SquareFree.ActualSweep

@[expose] public section

namespace SquareFreeLists.Actual
open Graph Scaling Bank
noncomputable section

private theorem start (i : Row) : value 0 i = Q18.reference.L 0 := by
  change lane (row values i.val) 0 * grid 0 = Q18.shortScale 0
  rw [values_zero i.isLt]
  decide +kernel

theorem verified : Verified Q18.reference tables :=
  by_rows Q18.reference value (fun k i => targetAt i.val k * grid k) start
    (fun k hk i => finite_ratio k hk (row values i.val))
    (fun i => final_ratio (row values i.val))

end
end SquareFreeLists.Actual
