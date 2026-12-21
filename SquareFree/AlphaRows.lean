module

public import SquareFree.AlphaSetup

@[expose] public section

namespace SquareFreeLists.Bank
open Packed

def OnRow (i : ℕ) : Prop := ∃ s n j, n ≤ 128 ∧ s+n ≤ 2076168 ∧ j < n ∧ s+j=i ∧
  Orientation.check n (values s n) (oriented s n) = true ∧
  lane (row values i) 0 = 1024 ∧
  ∃ p < 13, row pivot i = 2^(16*p+15)

theorem onRow_of_pages (checked : Pages alphaTest 0 16221)
    {i : ℕ} (hi : i < 2076168) : OnRow i := by
  let b := i/128
  let s := 128*b
  let n := pageCount b
  let j := i%128
  have hn : n ≤ 128 := min_le_left _ _
  have hs : s+n ≤ 2076168 := by unfold n s b pageCount; omega
  have hj : j < n := by unfold j n pageCount b; omega
  have he : s+j=i := Nat.div_add_mod _ _
  have hp := checked.valid b (by unfold b; omega)
  simp only [Nat.zero_add,alphaTest,Bool.and_eq_true] at hp
  refine ⟨s,n,j,hn,hs,hj,he,hp.1.1,?_,?_⟩
  · have hh := seedTest_spec hp.1.2 hj
    rw [(values_coherent s n hn hs).2 _ hj,he] at hh
    exact hh
  · have hh := pivotTest_spec hp.2 hj
    rw [(pivot_coherent s n hn hs).2 _ hj,he] at hh
    exact hh

theorem pivot_onRow {i : ℕ} (hi : OnRow i) :
    pivotAt i < 13 ∧ row pivot i = 2^(16*pivotAt i+15) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,p,hp,he⟩ := hi
  have hv : pivotAt i = p := by rw [pivotAt,he,Nat.log2_two_pow]; omega
  rw [hv]
  exact ⟨hp,he⟩

theorem alpha_coherent : Coherent alpha := by
  intro s n hn hs
  obtain ⟨hl,hc⟩ := oriented_coherent s n hn hs
  constructor
  · exact lt_of_le_of_lt Nat.and_le_left hl
  intro j hj
  unfold alpha Orientation.alpha
  rw [Pivot.read_clear hj,hc j hj]
  rfl

theorem alpha_eq {i k : ℕ} (_hi : i < 2076168) (hk : k < 23) :
    lane (row alpha i) k = alphaAt i k := by
  unfold row alpha Orientation.alpha lane
  rw [Pivot.read_clear_lane hk]
  rfl

end SquareFreeLists.Bank
