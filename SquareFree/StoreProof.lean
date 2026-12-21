module

public import SquareFree.StoreRows

@[expose] public section

namespace SquareFreeLists.Bank
open Packed
noncomputable section

variable {i k : ℕ}

theorem low_rows : PackedRows store.demandLow (withFee alphaAt) :=
  raised_rows (of_coherent alpha_coherent (fun _ hi _ hk => alpha_eq hi hk))
    (fun _ hi _ hk => alpha_lt hi hk)

theorem high_rows : PackedRows store.demandHigh
    (fun i k => withFee higherAt i k + if k = pivotAt i then 32768 else 0) := by
  have hh : PackedRows (raised higher) (withFee higherAt) :=
    raised_rows (of_coherent higher_coherent (fun _ hi _ hk => higher_eq hi hk))
      (fun _ hi _ hk => higher_lt hi hk)
  constructor
  · intro i hi k hk
    have := withFee_lt (higher_lt hi hk) hk
    split <;> omega
  intro s n hn hs
  change raised higher s n + pivot s n = _
  rw [hh.flat s n hn hs,pivot_rows.flat s n hn hs,← pack_add]

theorem store_low (hi : i < 2076168) (hk : k < 23) :
    lane (row store.demandLow i) k =
      if 0 < alphaAt i k then alphaAt i k + Echo.fee i k else 0 :=
  low_rows.read hi hk

theorem store_high (hi : i < 2076168) (hk : k < 23) :
    lane (row store.demandHigh i) k =
      (if 0 < higherAt i k then higherAt i k + Echo.fee i k else 0) +
      (if k = pivotAt i then 32768 else 0) :=
  high_rows.read hi hk

theorem store_valid : Valid store := by
  refine ⟨low_rows.coherent,high_rows.coherent,values_coherent,
    ?_,needOne_coherent,needTwo_coherent,?_,?_⟩
  · change Coherent (RowCost.fresh valueTable RowCost.chargeTable)
    unfold RowCost.fresh
    exact blocks_coherent _
  · intro i hi
    exact low_rows.top hi (withFee_lt (alpha_lt hi (by decide)) (by decide))
  intro i hi
  apply high_rows.top hi
  have hp := pivotAt_lt hi
  rw [if_neg (by omega : 22 ≠ pivotAt i),Nat.add_zero]
  exact withFee_lt (higher_lt hi (by decide)) (by decide)

theorem store_high_clear (hi : i < 2076168) (hk : k < 23) :
    lane (Pivot.clear 1 (row store.demandHigh i)) k =
      if 0 < higherAt i k then higherAt i k + Echo.fee i k else 0 := by
  rw [lane,Pivot.read_clear_lane hk]
  change lane (row store.demandHigh i) k % 32768 = withFee higherAt i k
  rw [high_rows.read hi hk]
  have h := withFee_lt (higher_lt hi hk) hk
  split <;> omega

theorem store_low_clear (hi : i < 2076168) (hk : k < 23) :
    lane (Pivot.clear 1 (row store.demandLow i)) k =
      if 0 < alphaAt i k then alphaAt i k + Echo.fee i k else 0 := by
  rw [lane,Pivot.read_clear_lane hk]
  change lane (row store.demandLow i) k % 32768 = withFee alphaAt i k
  rw [low_rows.read hi hk]
  exact Nat.mod_eq_of_lt (withFee_lt (alpha_lt hi hk) hk)

theorem store_hit (hi : i < 2076168) (mask : ℕ) :
    Pivot.hit mask (row store.demandHigh i) = mask.testBit (pivotAt i) := by
  have h (p : ℕ) (hp : p < 13) :
      (row store.demandHigh i).testBit (16*p+15) = true ↔ p = pivotAt i := by
    change Lanes.selected 15 (row store.demandHigh i) p = true ↔ _
    rw [Lanes.selected_iff,show 15+1=16 by decide,← readSlot_eq]
    change 32768 ≤ lane (row store.demandHigh i) p ↔ _
    have hk : p < 23 := by omega
    rw [high_rows.read hi hk]
    have := withFee_lt (higher_lt hi hk) hk
    split <;> omega
  rw [Bool.eq_iff_iff,Pivot.hit_iff]
  constructor
  · rintro ⟨p,hp,hm,hb⟩
    rw [← (h p hp).mp hb]
    exact hm
  · intro hm
    exact ⟨_,pivotAt_lt hi,hm,(h _ (pivotAt_lt hi)).mpr rfl⟩

end
end SquareFreeLists.Bank

