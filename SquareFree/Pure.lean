module

public import SquareFree.Core
public import SquareFree.PureWindow
public import SquareFree.PureFront

@[expose] public section

namespace SquareFreeLists.Q18
open Reversal Scaling

theorem reference_growth : GrowthInput :=
  growth_input cap_bound front_bound growth_check

theorem reference_correction : CorrectionInput :=
  correction_input cap_bound front_bound reference_growth signedCheck

noncomputable abbrev reference := scales reference_growth

theorem reference_attested : Canonical.Q18.Attested reference Canonical.Q18.input :=
  attest reference_growth reference_correction

theorem reference_sound : Transport.Sound reference PriceSupport.Q22.book :=
  Canonical.Q18.price_sound reference_attested

theorem reference_early (j : ℕ) (hj : j < reference.cut) :
    F ([0,1,0] : List Letter) j ≤ F ([0,1,2] : List Letter) j :=
  Canonical.Q18.early reference_attested j hj

theorem reference_gap : PriceSupport.Q22.book.hi [0,1,0] ≤ PriceSupport.Q22.book.lo [0,1,2] :=
  Canonical.Q18.price_gap

theorem reference_initial (j : ℕ) :
    F ([0,1,0] : List Letter) j ≤ F ([0,1,2] : List Letter) j :=
  Canonical.Q18.price_initial reference_attested j

theorem reference_prefix (j : ℕ) (hj : j < 22) :
    (PriceSupport.Q22.W j : ℝ) = 270964795978980 * reference.W j :=
  weight_prefix reference_growth j hj

theorem reference_units (j : ℕ) :
    weightUnits reference j = feeUnits j ∧ num reference j = stepNum j ∧
      den reference j = stepDen j :=
  scales_units reference_growth j

theorem reference_ratio (j : ℕ) : ratio * reference.W j ≤ reference.W (j+1) :=
  (weight_growth reference_growth j).2.1

theorem reference_beta : 1 < ratio := by norm_num [ratio]

end SquareFreeLists.Q18
