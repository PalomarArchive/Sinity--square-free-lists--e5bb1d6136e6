module

public import SquareFree.Blocks

@[expose] public section

set_option maxHeartbeats 85000
namespace SquareFreeLists.FastPivot
open Packed
def copies := 0x1000200040008001000200040008001000200040008001
def pick := 0x1000100010001000100010001000100010001000100010001
def spread (mask : ℕ) := ((mask % 8192 * copies) &&& pick) <<< 15
private theorem copy_bit (mask p : ℕ) (hp : p < 13) :
    (mask % 8192 * copies).testBit (16*p) = mask.testBit p := by
  have h : copies = pack (2^15) 13 (fun _ => 1) := by decide +kernel
  have he : digit (2^15) p (mask % 8192 * copies) = mask % 8192 := by
    rw [h,← Signed.pack_mul,digit_pack _ hp,Nat.mul_one]
    intro _ _
    rw [Nat.mul_one]
    omega
  have hb := congrArg (fun x : ℕ => x.testBit p) he
  change (digit (2^15) p (mask % 8192 * copies)).testBit p = (mask % 2^13).testBit p at hb
  rw [digit,Nat.testBit_mod_two_pow,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow,show 15*p+p=16*p by omega] at hb
  simpa [hp,show p < 15 by omega] using hb
private theorem pick_eq (mask : ℕ) :
    (mask % 8192 * copies) &&& pick =
      pack (2^16) 13 (fun i => if mask.testBit i then 1 else 0) := by
  have h : pick = pack (2^16) 13 (fun _ => 1) := by decide +kernel
  have hl : (mask % 8192 * copies) &&& pick < (2^16)^13 :=
    lt_of_le_of_lt Nat.and_le_right (by decide +kernel)
  rw [← Lanes.unpack (by decide : 0 < 2^16) hl]
  apply Signed.pack_congr
  intro p hp
  rw [Lanes.digit_and,h,digit_pack (fun _ _ => by decide) hp]
  let x := mask % 8192 * copies
  have he : (digit (2^16) p x).testBit 0 = mask.testBit p := by
    rw [digit,Nat.testBit_mod_two_pow,← pow_mul,← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight,Nat.add_zero]
    simp [x,copy_bit mask p hp]
  change digit (2^16) p x &&& 2^0 = _
  rw [Nat.and_two_pow,he]
  cases mask.testBit p <;> rfl
theorem spread_eq (mask : ℕ) : spread mask = Pivot.spread mask := by
  rw [spread,pick_eq,Nat.shiftLeft_eq,Nat.mul_comm,← Signed.pack_mul,Pivot.spread]
  apply Signed.pack_congr
  intro i _
  cases mask.testBit i <;> simp
def mux (n mask low high : ℕ) : ℕ :=
  let m := (high &&& Pivot.broadcast n (spread mask)) + Pivot.broadcast n ((1 <<< 367)-1)
  Lanes.mux 367 n m low high
theorem mux_eq (n mask low high : ℕ) : mux n mask low high = Pivot.mux n mask low high := by
  simp only [mux,spread_eq,Pivot.mux,Pivot.marks]
end SquareFreeLists.FastPivot
