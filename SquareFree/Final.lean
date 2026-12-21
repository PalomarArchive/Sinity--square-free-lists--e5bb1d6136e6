module

public import SquareFree.ActualNumeric
public import SquareFree.ActualPairs
public import SquareFree.RowCostChecks

@[expose] public section

namespace SquareFreeLists.Actual
open Graph GraphDag Bank PriceSupport
open scoped Classical
noncomputable section

private theorem increasing : Monotone Q18.reference.W := by
  apply monotone_nat_of_le_succ
  intro j
  exact (le_mul_of_one_le_left (Q18.reference.hW j).le Q18.reference_beta.le).trans
    (Q18.reference_ratio j)

def resets {α : Type} (s : List α) (hs : ResetShape s) :
    ResetPrices Q18.ratio 13 rate13 (net Q18.reference Q22.book) s := by
  let C := Q22.cost rfl rfl Q18.reference_prefix increasing Q18.reference_sound hs 17
  refine PriceSum.sharpPrices hs C PriceRows.cost (PriceTrie.lift 17 (PriceRows.stored 2) s)
    TailExec.rem (PriceRows.bounds PriceRows.checked hs) ?_ (by decide) ?_ ?_
  · intro a y h ha hy hg hh
    exact PriceSupport.tail (H:=17) (Q22.checked rfl rfl Q18.reference_prefix 18)
      (by norm_num [PriceSupport.beta]) (show 13 ≤ Q18.reference.cut from by decide)
      increasing Q18.reference_sound hs a y h ha hy hg (by decide) hh
  · intro i hi hi'
    exact TailExec.verified hs.size hi hi'
  · intro i z
    exact PriceSum.sharpTable_bound PriceSum.test PriceSum.L PriceSum.F TailExec.rem s.length
      (words_nodup Q22.mass _) (fun u _ z hg => PriceSum.test_ok u z hg) 17 i z

def certificate (α : Type) : Certificate.Data α Row where
  scales := Q18.reference
  beta := Q18.ratio
  beta_gt := Q18.reference_beta
  growth := Q18.reference_ratio
  M := Transport.cap Q18.reference Q22.book
  Mnonneg := Transport.cap_nonneg _ _
  prices := resets
  table := tables
  state := fun u => index.id (read 13 u)

theorem ready (hc : QueryBatch.Covered store simple width 10) (α : Type) :
    Certificate.Checks (certificate α) := by
  apply Graph.Match.checks index Q22.book (RowCost.filtered PriceRows.tariff)
  refine ⟨Q18.reference_sound,numeric (pairs hc RowCost.catalog_valid),?_,
    fun _ => rfl,fun _ => rfl⟩
  exact RowCost.filtered_priced
    (PriceRows.priced PriceRows.checked _ (show 16 ≤ 22 by decide) rfl (fun _ _ => rfl) (fun _ _ => rfl))

open OMA.S_square_free_words_from_three_letter_lists

theorem result (hc : QueryBatch.Covered store simple width 10) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (α : Type) (L : Fin n → Finset α),
      (∀ i, (L i).card = 3) → ternaryCount n ≤ listCount L :=
  Certificate.comparison (ι:=Row) (fun α => ⟨certificate α, ready hc α⟩)

end
end SquareFreeLists.Actual
