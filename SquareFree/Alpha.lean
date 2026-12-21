module

public import SquareFree.AlphaRows
public import SquareFree.AlphaChecked
public import SquareFree.Orientation

@[expose] public section

namespace SquareFreeLists.Bank
open Packed
set_option exponentiation.threshold 512

variable {i k s n j : ℕ}

theorem values_zero (hi : i < 2076168) : lane (row values i) 0 = 1024 := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := onRow_of_pages allAlpha hi
  exact h

theorem pivotAt_lt (hi : i < 2076168) : pivotAt i < 13 :=
  (pivot_onRow (onRow_of_pages allAlpha hi)).1

theorem pivot_eq (hi : i < 2076168) : row pivot i = 2^(16*pivotAt i+15) :=
  (pivot_onRow (onRow_of_pages allAlpha hi)).2

private theorem lane_read {f : Reader} (hf : Coherent f) (hn : n ≤ 128)
    (hs : s+n ≤ 2076168) (hj : j < n) (hk : k < 23) :
    readSlot 16 (23*j+k) (f s n) = lane (row f (s+j)) k := by
  rw [Orientation.nested _ _ _ hk,(hf _ _ hn hs).2 _ hj]
  rfl

private theorem target_read (hn : n ≤ 128) (hs : s+n ≤ 2076168)
    (hj : j < n) (hk : k < 23) :
    Orientation.laneTotal (values s n) j k = targetAt (s+j) k := by
  unfold targetAt Orientation.laneTotal
  split
  · rw [lane_read values_coherent hn hs hj (show k+1 < 23 by omega)]
    simp only [lane,Nat.mul_zero,Nat.zero_add]
  · rw [lane_read values_coherent hn hs hj (show 22 < 23 by decide)]
    rfl

theorem alpha_valid (hi : i < 2076168) (hk : k < 23) :
    lane (row values i) k < 8192 ∧ alphaAt i k ≤ targetAt i k := by
  obtain ⟨s,n,j,hn,hs,hj,rfl,h,_⟩ := onRow_of_pages allAlpha hi
  have h' := (Orientation.check_iff (values_coherent _ _ hn hs).1
    (oriented_coherent _ _ hn hs).1).mp h j hj k hk
  rw [lane_read values_coherent hn hs hj hk,lane_read oriented_coherent hn hs hj hk,
    target_read hn hs hj hk] at h'
  exact h'

theorem alpha_beta (hi : i < 2076168) (hk : k < 23) :
    alphaAt i k + betaAt i k = targetAt i k :=
  Nat.add_sub_of_le (alpha_valid hi hk).2

theorem orientation_check (hn : n ≤ 128) (hs : s+n ≤ 2076168) :
    Orientation.check n (values s n) (oriented s n) = true := by
  rw [Orientation.check_iff (values_coherent _ _ hn hs).1 (oriented_coherent _ _ hn hs).1]
  intro j hj k hk
  rw [lane_read values_coherent hn hs hj hk,lane_read oriented_coherent hn hs hj hk,
    target_read hn hs hj hk]
  exact alpha_valid (by omega) hk

theorem higher_lt (hi : i < 2076168) (hk : k < 23) : higherAt i k < 16384 := by
  have h : targetAt i k < 16384 := by
    unfold targetAt Orientation.laneTotal
    simp only [Nat.mul_zero,Nat.zero_add]
    split
    · have hh := (alpha_valid hi (show k+1 < 23 by omega)).1
      unfold lane at hh
      split <;> omega
    · have hh := (alpha_valid hi (show 22 < 23 by decide)).1
      unfold lane at hh
      omega
  have hsum := alpha_beta hi hk
  unfold higherAt
  omega

private theorem coherent_of_lanes (f : Reader) (g : ℕ → ℕ → ℕ)
    (width : ∀ s n, n ≤ 128 → s+n ≤ 2076168 → f s n < 2^(368*n))
    (reads : ∀ s n, n ≤ 128 → s+n ≤ 2076168 → ∀ j < n, ∀ k < 23,
      readSlot 16 (23*j+k) (f s n) = g (s+j) k) : Coherent f := by
  intro s n hn hs
  refine ⟨width _ _ hn hs,?_⟩
  intro j hj
  have h1 : readSlot 368 j (f s n) < (2^16)^23 := by
    rw [readSlot_eq,← pow_mul]
    exact Nat.mod_lt _ (by decide)
  have h2 : row f (s+j) < (2^16)^23 := by
    rw [row,← pow_mul]
    exact width _ _ (by decide) (by omega)
  rw [← Lanes.unpack (by decide) h1,← Lanes.unpack (by decide) h2]
  refine Signed.pack_congr fun k hk => ?_
  rw [← readSlot_eq,← readSlot_eq,← Orientation.nested _ _ _ hk,reads _ _ hn hs _ hj _ hk]
  have hh := reads (s+j) 1 (by decide) (by omega) 0 (by decide) k hk
  simpa only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,row] using hh.symm

private theorem beta_read (hn : n ≤ 128) (hs : s+n ≤ 2076168) (hj : j < n) (hk : k < 23) :
    readSlot 16 (23*j+k) (Orientation.beta n (values s n) (oriented s n)) = betaAt (s+j) k := by
  rw [Orientation.read_beta (orientation_check hn hs) hj hk,target_read hn hs hj hk,
    Orientation.read_alpha _ hj hk,lane_read oriented_coherent hn hs hj hk]
  rfl

private theorem higher_read (hn : n ≤ 128) (hs : s+n ≤ 2076168) (hj : j < n) (hk : k < 23) :
    readSlot 16 (23*j+k) (Orientation.high n (values s n) (oriented s n)) = higherAt (s+j) k := by
  rw [Orientation.read_high (orientation_check hn hs) hj hk,beta_read hn hs hj hk,
    Orientation.read_alpha _ hj hk,lane_read oriented_coherent hn hs hj hk]
  rfl

theorem higher_coherent : Coherent higher :=
  coherent_of_lanes higher higherAt
    (fun _ _ hn hs => Orientation.high_lt (orientation_check hn hs))
    (fun _ _ hn hs _ hj _ hk => higher_read hn hs hj hk)

theorem higher_eq (hi : i < 2076168) (hk : k < 23) :
    lane (row higher i) k = higherAt i k := by
  have h := higher_read (s:=i) (n:=1) (by decide) (by omega) (j:=0) (by decide) hk
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.zero_add,lane,row,higher] using h

private theorem one_read (hn : n ≤ 128) (hs : s+n ≤ 2076168) (hj : j < n) (hk : k < 23) :
    readSlot 16 (23*j+k) (needOne s n) =
      if firstHigh (s+j) k then higherAt (s+j) k else betaAt (s+j) k := by
  rw [needOne,Orientation.read_old1 (orientation_check hn hs) hj hk,
    higher_read hn hs hj hk,beta_read hn hs hj hk,lane_read oriented_coherent hn hs hj hk]

private theorem two_read (hn : n ≤ 128) (hs : s+n ≤ 2076168) (hj : j < n) (hk : k < 23) :
    readSlot 16 (23*j+k) (needTwo s n) =
      if firstHigh (s+j) k then betaAt (s+j) k else higherAt (s+j) k := by
  rw [needTwo,Orientation.read_old2 (orientation_check hn hs) hj hk,
    higher_read hn hs hj hk,beta_read hn hs hj hk,lane_read oriented_coherent hn hs hj hk]

theorem needOne_coherent : Coherent needOne :=
  coherent_of_lanes needOne (fun i k => if firstHigh i k then higherAt i k else betaAt i k)
    (fun _ _ hn hs => Orientation.old1_lt (orientation_check hn hs))
    (fun _ _ hn hs _ hj _ hk => one_read hn hs hj hk)

theorem needTwo_coherent : Coherent needTwo :=
  coherent_of_lanes needTwo (fun i k => if firstHigh i k then betaAt i k else higherAt i k)
    (fun _ _ hn hs => Orientation.old2_lt (orientation_check hn hs))
    (fun _ _ hn hs _ hj _ hk => two_read hn hs hj hk)

theorem needOne_eq (hi : i < 2076168) (hk : k < 23) :
    lane (row needOne i) k = if firstHigh i k then higherAt i k else betaAt i k := by
  have h := one_read (s:=i) (n:=1) (by decide) (by omega) (j:=0) (by decide) hk
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.zero_add,row,lane] using h

theorem needTwo_eq (hi : i < 2076168) (hk : k < 23) :
    lane (row needTwo i) k = if firstHigh i k then betaAt i k else higherAt i k := by
  have h := two_read (s:=i) (n:=1) (by decide) (by omega) (j:=0) (by decide) hk
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.zero_add,row,lane] using h

theorem alpha_lt (hi : i < 2076168) (hk : k < 23) : alphaAt i k < 16384 :=
  lt_of_le_of_lt (le_max_left _ _) (higher_lt hi hk)

end SquareFreeLists.Bank
