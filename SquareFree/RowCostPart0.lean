module

public import SquareFree.RowCostActual

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag Bank

def Interval (start stop : ℕ) :=
  ∀ i, start ≤ i → i < stop → check (filtered PriceRows.tariff) catalog (catalog.get i) = true

theorem join {i j k : ℕ} (a : Interval i j) (b : Interval j k) : Interval i k := by
  intro t ht hu
  by_cases h : t < j
  · exact a t ht h
  exact b t (Nat.le_of_not_lt h) hu

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
theorem piece0 : Interval 0 512 := by
  have h : segment 0 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece512 : Interval 512 1024 := by
  have h : segment 512 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece1024 : Interval 1024 1536 := by
  have h : segment 1024 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece1536 : Interval 1536 2048 := by
  have h : segment 1536 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece2048 : Interval 2048 2560 := by
  have h : segment 2048 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece2560 : Interval 2560 3072 := by
  have h : segment 2560 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece3072 : Interval 3072 3584 := by
  have h : segment 3072 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu

theorem piece3584 : Interval 3584 4096 := by
  have h : segment 3584 512 = true := by decide +kernel
  exact fun _ hl hu => segment_valid h hl hu


end SquareFreeLists.RowCost
