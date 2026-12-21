module

public import SquareFree.Blocks

@[expose] public section

namespace SquareFreeLists.Bank
open Packed

/-- Low-endian groups of 128 rows. Only the first 47104 bits of each
entry are used, even for reads straddling two groups. -/
def blocks (table : ℕ → ℕ) : Reader := fun start len =>
  let i := start / 128
  let a := start % 128
  let data := if a+len ≤ 128 then table i else
    (table i &&& ((1 <<< 47104)-1)) ||| (table (i+1) <<< 47104)
  (data >>> (368*a)) &&& ((1 <<< (368*len))-1)

private theorem low_bit (m z j : ℕ) :
    (z &&& ((1 <<< m)-1)).testBit j = (z.testBit j && decide (j < m)) := by
  rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

private theorem blocks_bit (t : ℕ → ℕ) (a k j : ℕ) (hk : k ≤ 128) (hj : j < 368*k) :
    (blocks t a k).testBit j =
      (t ((368*a+j)/47104)).testBit ((368*a+j)%47104) := by
  unfold blocks
  rw [low_bit, decide_eq_true hj, Bool.and_true, Nat.testBit_shiftRight]
  by_cases h : 368*(a%128)+j < 47104
  · have he : (368*a+j)/47104 = a/128 := by omega
    have hr : (368*a+j)%47104 = 368*(a%128)+j := by omega
    rw [he,hr]
    split
    · rfl
    · rw [Nat.testBit_or, low_bit, Nat.testBit_shiftLeft,decide_eq_true h,
        decide_eq_false (show ¬ 368*(a%128)+j ≥ 47104 by omega)]
      simp
  · have he : (368*a+j)/47104 = a/128+1 := by omega
    have hr : (368*a+j)%47104 = 368*(a%128)+j-47104 := by omega
    rw [if_neg (show ¬ a%128+k ≤ 128 by omega), Nat.testBit_or,low_bit,
      Nat.testBit_shiftLeft,decide_eq_false h,
      decide_eq_true (show 368*(a%128)+j ≥ 47104 by omega), he,hr]
    simp

theorem blocks_coherent (table : ℕ → ℕ) : Coherent (blocks table) := by
  intro start len hlen _
  constructor
  · unfold blocks
    rw [Nat.shiftLeft_eq 1 (368*len),Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  intro i hi
  apply Nat.eq_of_testBit_eq
  intro j
  rw [readSlot,low_bit,row]
  by_cases hj : j < 368
  · rw [decide_eq_true hj,Bool.and_true,Nat.testBit_shiftRight,
      blocks_bit table start len _ hlen (by omega),
      blocks_bit table (start+i) 1 j (by decide) (by omega)]
    rw [show 368*start+(368*i+j) = 368*(start+i)+j by omega]
  · rw [decide_eq_false hj,Bool.and_false,blocks,low_bit,
      decide_eq_false (show ¬ j < 368*1 by omega),Bool.and_false]

def demandMask : ℕ :=
  ((1 <<< 367)-1) * (((1 <<< 47104)-1) / ((1 <<< 368)-1))

def demands (table : ℕ → ℕ) : Reader :=
  blocks (fun i => table i &&& demandMask)

theorem demands_coherent (table : ℕ → ℕ) : Coherent (demands table) :=
  blocks_coherent _

private theorem mask_small : ∀ j : Fin 128, readSlot 368 j.val demandMask < 2^367 := by
  decide +kernel

theorem demands_small (table : ℕ → ℕ) (i : ℕ) : row (demands table) i < 2^367 := by
  have h : i%128 < 128 := Nat.mod_lt _ (by decide)
  apply lt_of_le_of_lt _ (mask_small ⟨i%128,h⟩)
  change row (demands table) i ≤ readSlot 368 (i%128) demandMask
  unfold row demands blocks readSlot
  dsimp only
  rw [if_pos (show i%128+1 ≤ 128 from h), Nat.shiftRight_and_distrib, Nat.and_assoc]
  exact Nat.and_le_right

end SquareFreeLists.Bank
