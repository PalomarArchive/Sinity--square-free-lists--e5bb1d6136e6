module

public import SquareFree.Pure
public import SquareFree.DAG
public import SquareFree.AlphaSetup
public import SquareFree.RowCost
public import SquareFree.Prices

@[expose] public section

namespace SquareFreeLists.Actual
open Graph Scaling
noncomputable section

abbrev Row := Fin 2076168

def index : Graph.Index Row := ⟨GraphDag.simple.contains,GraphDag.gid⟩

def value (k : ℕ) (i : Row) : ℕ :=
  Bank.lane (Bank.row Bank.values i.val) k * Bank.grid k

/-- The terminal column is already a frozen lower witness, so the
certificate needs no iterations. Each entry serves as its own local cap. -/
def tables : Tables Row where
  short := value
  cap := value
  best := fun k _ i => Bank.targetAt i.val k * Bank.grid k
  order := List.finRange 2076168
  passes := 0

theorem permanent_eq : permanent Q18.reference tables = value 22 := rfl

theorem entry_eq (k : ℕ) (hk : k ≤ 22) (i : Row) :
    entry Q18.reference tables k i =
      Bank.lane (Bank.row Bank.values i.val) k * Bank.grid k := by
  rw [entry]
  split
  · rfl
  next h =>
    change ¬k < 22 at h
    obtain rfl : k = 22 := by omega
    rw [permanent_eq]
    rfl

theorem best_eq (k : ℕ) (v : Row → ℕ) (i : Row) :
    tables.best k v i = Bank.targetAt i.val k * Bank.grid k := rfl

abbrev Pairs : Prop :=
  ∀ s, index.has s → ∀ k ≤ Q18.reference.cut, ∀ a b, Pair s a b →
    tables.best k (entry Q18.reference tables k) (index.id s) ≤
      reward index PriceSupport.Q22.book (RowCost.filtered PriceRows.tariff)
        Q18.reference s a k (entry Q18.reference tables k) +
      reward index PriceSupport.Q22.book (RowCost.filtered PriceRows.tariff)
        Q18.reference s b k (entry Q18.reference tables k)

end
end SquareFreeLists.Actual
