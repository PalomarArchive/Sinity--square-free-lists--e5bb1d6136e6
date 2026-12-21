module

public import SquareFree.Echo
public import SquareFree.AlphaSetup
public import SquareFree.RowCost
public import SquareFree.RowCostData
public import SquareFree.Values

@[expose] public section

namespace SquareFreeLists.Bank
noncomputable section

def mark (n : ℕ) := 32767 * (((1 <<< (16*(n*23))) - 1) / 65535)

/-- Add the echo charge only where the supplied lower bound is positive. -/
def raised (f : Reader) : Reader := fun s n =>
  let x := f s n
  x + Lanes.mux 15 (n*23) (x + mark n) (Echo.charges s n) 0

def store : Store where
  demandLow := raised alpha
  demandHigh := fun s n => raised higher s n + pivot s n
  creditOld := values
  creditFresh := RowCost.fresh valueTable RowCost.chargeTable
  demandOld1 := needOne
  demandOld2 := needTwo
  creditPure := RowCap.creditPure

end
end SquareFreeLists.Bank
