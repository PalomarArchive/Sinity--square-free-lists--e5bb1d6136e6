module

public import SquareFree.RowCost
public import SquareFree.RowCostData
public import SquareFree.Prices

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank Packed

def decodeEntry (z : ℕ) : Entry :=
  let q := (z >>> 12) % 16
  let c := (z >>> 20) % 16
  let a := (z >>> 24) % 16
  let len := if c = 0 ∨ c = 9 then 0 else q - (a + 1)
  let y := (List.range len).reverse.map fun i => readSlot 2 i (z >>> 28)
  ⟨z % 4096, ⟨q,(z >>> 16) % 16,c,a,y,(z >>> 46) % 1048576⟩,
    (z >>> 66) % 2097152,z >>> 87⟩

noncomputable def catalog : Catalog :=
  ⟨size,fun i => decodeEntry (recordBits i),blocks chargeTable,weights⟩

theorem weights_small : ∀ k < 23, catalog.w k ≤ 10^8 := by
  have h : ∀ k : Fin 23, weights k ≤ 10^8 := by decide +kernel
  exact fun k hk => h ⟨k,hk⟩

noncomputable def segment (lo len : ℕ) :=
  (List.range' lo len).all (fun i => check (filtered PriceRows.tariff) catalog (catalog.get i))

theorem root_pass :
    check (filtered PriceRows.tariff) catalog ⟨simple.root,start,0,rootTargets⟩ = true := by decide +kernel

theorem segment_valid {lo len : ℕ} (h : segment lo len = true) {i : ℕ}
    (hl : lo ≤ i) (hu : i < lo + len) :
    check (filtered PriceRows.tariff) catalog (catalog.get i) = true :=
  List.all_eq_true.mp h i (List.mem_range'.mpr ⟨i-lo,by omega,by omega⟩)

end SquareFreeLists.RowCost
