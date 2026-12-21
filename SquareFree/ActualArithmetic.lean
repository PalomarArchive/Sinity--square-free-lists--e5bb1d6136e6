module

public import SquareFree.ActualStep

@[expose] public section

namespace SquareFreeLists.Actual
open Graph Scaling Bank
noncomputable section

private theorem multiply (x a b c d t : ℕ) (h : a*b ≤ t*c*d) :
    x*a*b ≤ t*x*c*d := by
  rw [Nat.mul_comm t x,Nat.mul_assoc x, Nat.mul_assoc x, Nat.mul_assoc x]
  exact Nat.mul_le_mul_left x h

theorem finite_ratio (k : ℕ) (hk : k < 22) (w : ℕ) :
    lane w (k+1) * grid (k+1) * den Q18.reference k ≤
      Orientation.laneTotal w 0 k * grid k * num Q18.reference k := by
  rw [(Q18.reference_units k).2.2,(Q18.reference_units k).2.1]
  simp only [Orientation.laneTotal,if_pos hk,Nat.mul_zero,Nat.zero_add,lane]
  exact multiply _ _ _ _ _ _ (ratios ⟨k,hk⟩)

private theorem rounding (n g a d r de nu q : ℕ) (hd : 0 < d)
    (hr : d-1 = r) (he : de = a) (hu : nu = d) (hq : q = ((a*n+r)/d)) :
    n * g * de ≤ q * g * nu := by
  rw [hq,he,hu,←hr]
  have h := roundFee_ge a n hd
  unfold roundFee at h
  rw [Nat.add_sub_assoc hd] at h
  calc
    _ = a * n * g := by ac_rfl
    _ ≤ _ := (Nat.mul_le_mul_right g h).trans_eq (Nat.mul_right_comm _ _ _)

theorem final_ratio (w : ℕ) :
    lane w 22 * grid 22 * den Q18.reference 22 ≤
      Orientation.laneTotal w 0 22 * grid 22 * num Q18.reference 22 :=
  rounding (Packed.readSlot 16 (23*0+22) w) (grid 22) 1302861 1000000 999999
    (den Q18.reference 22) (num Q18.reference 22) (Orientation.laneTotal w 0 22) (by decide) rfl
    (Q18.reference_units 22).2.2 (Q18.reference_units 22).2.1
    (if_neg (show ¬(22:ℕ) < 22 by decide))

end
end SquareFreeLists.Actual

