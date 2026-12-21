module

public import SquareFree.ActualVerified
public import SquareFree.SeedChecks
public import SquareFree.DAGProof

@[expose] public section

namespace SquareFreeLists.Actual
open Graph GraphDag Scaling Bank

abbrev Ceiling : Prop :=
  ∀ s : State 13, simple.contains s → ∀ k : ℕ, k < 23 →
    lane (row values (gid s).val) k * grid k ≤
      Transport.upper Q18.reference PriceSupport.Q22.book (rowKey s) k

theorem numeric_of_ceiling (hc : Ceiling) (hp : Pairs) :
    Numeric index PriceSupport.Q22.book (RowCost.filtered PriceRows.tariff)
      Q18.reference tables := by
  refine ⟨verified, simple_closed GraphDag.seed, Q18.reference_early,
    Q18.reference_gap, ?_, ?_, hp⟩
  · intro t ht hl hn k hk
    rw [entry_eq k hk]
    exact SeedChecks.seeds t ht hl hn k hk
  · intro s hs k hk
    rw [entry_eq k hk]
    exact hc s hs k (Nat.lt_succ_of_le hk)

end SquareFreeLists.Actual
