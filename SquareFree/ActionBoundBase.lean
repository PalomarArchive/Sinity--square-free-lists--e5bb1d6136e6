module

public import SquareFree.StoreCredit
public import SquareFree.QueryBatch

@[expose] public section

namespace SquareFreeLists.Actual
open Bank Graph GraphDag Scaling
open scoped Classical
noncomputable section

/-- The contribution requested before accounting for charges. A fresh action
gets the lower threshold when its marked positions include the pivot. -/
def demanded (s : State 13) (a : Action) (k : ℕ) :=
  let i := (gid s).val
  if a.1 = 3 then
    if Cut.marked s a (pivotAt i) then alphaAt i k else higherAt i k
  else if a.1 = 1 then
    if firstHigh i k then higherAt i k else betaAt i k
  else
    if firstHigh i k then betaAt i k else higherAt i k

def billed (s : State 13) (a : Action) (k : ℕ) :=
  lane (Route.demand store a.1 (gid s).val (MaskExec.bits 13 (Cut.marked s a))) k

def available (s : State 13) (a : Action) (k : ℕ) :=
  lane (Route.credit store a.1 (gid (go s a)).val (RowCap.window (go s a))
    (decide (Mask.Accepted s.ov a.2)) (decide (depth (go s a) < 13))) k

variable {s : State 13} {a : Action} {k : ℕ}

theorem billed_eq (s : State 13) (a : Action) (k : ℕ) (hk : k < 23)
    (hp : 0 < demanded s a k) :
    billed s a k = demanded s a k + (if a.1 = 3 then Echo.fee (gid s).val k else 0) := by
  have hi := (gid s).isLt
  have hit : (MaskExec.bits 13 (Cut.marked s a)).testBit (pivotAt (gid s).val) =
      Cut.marked s a (pivotAt (gid s).val) := by
    rw [Bool.eq_iff_iff,MaskExec.test_bits,and_iff_right (pivotAt_lt hi)]
  by_cases hr : a.1 = 3
  · simp only [billed,Route.demand,demanded,if_pos hr,store_hit hi,hit] at hp ⊢
    split at hp
    next hm => rw [if_pos hm,if_pos hm,store_low_clear hi hk,if_pos hp]
    next hm => rw [if_neg hm,if_neg hm,store_high_clear hi hk,if_pos hp]
  · simp only [billed,Route.demand,demanded,if_neg hr,Nat.add_zero]
    split
    · exact store_one hi hk
    · exact store_two hi hk

theorem full_depth (s : State 13) (hd : ¬ depth s < 13) : depth s = 13 := by
  have h : depth s ≤ 13 := by
    unfold depth
    exact (Finset.card_filter_le _ _).trans (Finset.card_range 13).le
  omega

theorem pure_initial (F : Tariff) (s : State 13) (hd : depth s = 13) (k : ℕ) :
    initial F s k = 0 := by
  have hh : (Finset.range 13).filter (fun i => ∀ j : Fin 13, j.val ≤ i → s.win j < 3) =
      Finset.range 13 := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    rw [Finset.card_range]
    exact hd.ge
  have hw (i : Fin 13) : s.win i ≠ 3 := by
    have h := (Finset.mem_filter.mp (hh.symm ▸ Finset.mem_range.mpr i.isLt :
      i.val ∈ (Finset.range 13).filter (fun z => ∀ j : Fin 13, j.val ≤ z → s.win j < 3))).2
    exact (h i le_rfl).ne
  have he : PriceCode.shape s.win = 0 := by
    simp [PriceCode.shape,hw 3,hw 4]
  simp only [initial,PriceCode.tag,he,if_true,ite_self]

end
end SquareFreeLists.Actual

