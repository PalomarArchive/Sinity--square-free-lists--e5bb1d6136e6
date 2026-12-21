module

public import SquareFree.Orientation
public import SquareFree.Pure
public import SquareFree.MixedCap0
public import SquareFree.MixedCap1
public import SquareFree.MixedCap2
public import SquareFree.MixedCap3
public import SquareFree.MixedCap4
public import SquareFree.MixedCap5
public import SquareFree.MixedCap6
public import SquareFree.MixedCap7
public import SquareFree.MixedCap8
public import SquareFree.MixedCap9
public import SquareFree.MixedCap10
public import SquareFree.MixedCap11
public import SquareFree.MixedCap12
public import SquareFree.MixedCap13
public import SquareFree.MixedCap14
public import SquareFree.MixedCap15

@[expose] public section

namespace SquareFreeLists.Bank
open Packed Graph GraphDag Scaling

private theorem mixed_pages : Pages mixedTest 0 16221 :=
  (pages_join (pages_join (pages_join (pages_join mixedGroup0
  mixedGroup1)
  (pages_join mixedGroup2
  mixedGroup3))
  (pages_join (pages_join mixedGroup4
  mixedGroup5)
  (pages_join mixedGroup6
  mixedGroup7)))
  (pages_join (pages_join (pages_join mixedGroup8
  mixedGroup9)
  (pages_join mixedGroup10
  mixedGroup11))
  (pages_join (pages_join mixedGroup12
  mixedGroup13)
  (pages_join mixedGroup14
  mixedGroup15))))

/-- Every lane of each mixed state is bounded by the corresponding
entry of the certified window ceiling. -/
theorem values_le_upper {i k : ℕ} (hi : i < 2076168) (hk : k < 23) :
    lane (row values i) k ≤ lane (RowCap.upper i) k := by
  let b := i/128
  let s := 128*b
  let n := pageCount b
  let j := i%128
  have hn : n ≤ 128 := min_le_left _ _
  have hs : s+n ≤ 2076168 := by unfold n s b pageCount; omega
  have hj : j < n := by unfold j n pageCount b; omega
  have he : s+j=i := Nat.div_add_mod _ _
  have hp : Lanes.check 15 (n*23) (values s n) (RowCap.reader s n) = true := by
    have hh := mixed_pages.valid b (by unfold b; omega)
    rw [Nat.zero_add] at hh
    exact hh
  have h : readSlot 16 (23*j+k) (values s n) ≤ readSlot 16 (23*j+k) (RowCap.reader s n) :=
    Lanes.read_le hp (show 23*j+k < n*23 by omega)
  rw [Orientation.nested _ _ _ hk,Orientation.nested _ _ _ hk,
    (values_coherent s n hn hs).2 j hj,(RowCap.coherent s n hn hs).2 j hj,he] at h
  exact h

theorem mixed_ceiling (s : State 13) (hs : simple.contains s) (k : ℕ) (hk : k < 23) :
    lane (row values (gid s).val) k * grid k ≤
      Transport.upper Q18.reference PriceSupport.Q22.book (rowKey s) k :=
  (Nat.mul_le_mul_right _ (values_le_upper (gid s).isLt hk)).trans
    (RowCap.ceiling Q18.reference_growth s hs k (by omega))

end SquareFreeLists.Bank
