module

public import SquareFree.Pure
public import SquareFree.OrientationDefs

@[expose] public section

namespace SquareFreeLists.Actual
open Graph Scaling Bank
noncomputable section

/-- The first 21 scale changes are exact. At the bridge the new grid was
rounded down to permit the same total as the stored stationary lane. -/
def scaleTest (k : ℕ) : Bool :=
  decide (grid (k+1) * Q18.stepDen k ≤
      (if Orientation.twice k then 2 else 1) * grid k * Q18.stepNum k)

private theorem scales_ok : (List.range 22).all scaleTest = true := by
  decide +kernel

theorem ratios : ∀ k : Fin 22,
    grid (k.val+1) * Q18.stepDen k.val ≤
      (if Orientation.twice k.val then 2 else 1) * grid k.val * Q18.stepNum k.val := by
  intro k
  exact of_decide_eq_true (List.all_eq_true.mp scales_ok k.val (List.mem_range.mpr k.isLt))

end
end SquareFreeLists.Actual
