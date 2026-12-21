module

public import SquareFree.StoreProof
public import SquareFree.RowCostActual

@[expose] public section

namespace SquareFreeLists.Bank
open Graph GraphDag Scaling

theorem store_fresh (hv : RowCost.Valid (RowCost.filtered PriceRows.tariff) RowCost.catalog)
    {s : State 13} (hs : simple.contains s) (k : ℕ) (hk : k < 23) :
    lane (row store.creditFresh (gid s).val) k = 0 ∨
    lane (row store.creditFresh (gid s).val) k * grid k +
      units (weightUnits Q18.reference k) (initial (RowCost.filtered PriceRows.tariff) s k) ≤
      lane (row store.creditOld (gid s).val) k * grid k := by
  rw [← Echo.weights_eq hk]
  exact RowCost.credit valueTable RowCost.chargeTable rfl RowCost.weights_small hv
    RowCost.root_pass hs k hk

theorem store_pure (s : State 13) (hd : depth s = 13) (k : ℕ) (hk : k < 23) :
    lane (store.creditPure (RowCap.window s)) k * grid k ≤
      Transport.lower Q18.reference PriceSupport.Q22.book (rowKey s) k := by
  rw [show store.creditPure = RowCap.creditPure from rfl]
  exact RowCap.creditPure_le Q18.reference_growth s hd k (by omega)

theorem store_one {i k : ℕ} (hi : i < 2076168) (hk : k < 23) :
    lane (row store.demandOld1 i) k = if firstHigh i k then higherAt i k else betaAt i k :=
  needOne_eq hi hk

theorem store_two {i k : ℕ} (hi : i < 2076168) (hk : k < 23) :
    lane (row store.demandOld2 i) k = if firstHigh i k then betaAt i k else higherAt i k :=
  needTwo_eq hi hk

end SquareFreeLists.Bank

