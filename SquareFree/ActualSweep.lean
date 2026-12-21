module

public import SquareFree.Core

@[expose] public section

namespace SquareFreeLists.Actual
open Scaling
noncomputable section

/-- A pointwise lower witness survives the relaxation sweep in any order. -/
theorem unchanged {ι : Type} [DecidableEq ι] (step : (ι → ℕ) → ι → ℕ)
    (v : ι → ℕ) (h : ∀ i, v i ≤ step v i) (order : List ι) :
    sweep step order v = v := by
  induction order with
  | nil => rfl
  | cons i rest ih =>
    have e : relax step v i = v := by
      funext j
      by_cases he : j=i
      · subst j
        simp only [relax,if_true,min_eq_left (h i)]
      · rw [relax,if_neg he]
    change sweep step rest (relax step v i) = v
    rw [e]
    exact ih

theorem by_rows {n : ℕ} (s : Scales) (v c : ℕ → Fin n → ℕ)
    (h0 : ∀ i, v 0 i = s.L 0)
    (hstep : ∀ k, k < s.cut → ∀ i, v (k+1) i * den s k ≤ c k i * num s k)
    (hend : ∀ i, v s.cut i * den s s.cut ≤ c s.cut i * num s s.cut) :
    Verified s (⟨v,v,fun k _ i => c k i, List.finRange n,0⟩ : Tables (Fin n)) := by
  refine ⟨h0, ?_, ?_, ?_⟩
  · intro k hk i
    rw [offer,min_eq_left (show k+1 ≤ s.cut from hk),min_eq_left hk.le,clipped]
    exact le_min le_rfl ((Nat.le_div_iff_mul_le (den_pos s k)).mpr (hstep k hk i))
  · intro i
    exact List.mem_finRange i
  · apply unchanged
    intro i
    rw [offer,min_eq_right (Nat.le_succ s.cut),min_self,clipped]
    exact le_min le_rfl ((Nat.le_div_iff_mul_le (den_pos s s.cut)).mpr (hend i))

end
end SquareFreeLists.Actual
