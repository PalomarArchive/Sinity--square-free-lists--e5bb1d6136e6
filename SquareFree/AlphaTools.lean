module

import all Init.Data.Nat.Power2.Basic
public import SquareFree.Reader

@[expose] public section

namespace SquareFreeLists.Bank
open Packed
set_option exponentiation.threshold 1024

def pivotTest (n P : ℕ) : Bool :=
  let u := Pivot.broadcast n 1
  Lanes.check 367 n u P && (P &&& (P-u) == 0) &&
    (P &&& Pivot.broadcast n (Pivot.spread 8191) == P)

theorem pivotTest_spec {n P j : ℕ} (h : pivotTest n P = true) (hj : j < n) :
    ∃ p < 13, readSlot 368 j P = 2^(16*p+15) := by
  simp only [pivotTest,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hc,hp⟩,hm⟩ := h
  have hr (i : ℕ) (hi : i < n) : 1 ≤ digit (2^368) i P := by
    have hl := Lanes.check_le hc hi
    rw [Pivot.broadcast_eq,digit_pack (fun _ _ => by decide) hi] at hl
    exact hl
  have hs : digit (2^368) j (P-Pivot.broadcast n 1) = digit (2^368) j P - 1 := by
    have hh := Signed.pack_sub (2^368) n (fun i => digit (2^368) i P) (fun _ => 1) hr
    rw [Lanes.unpack (by decide) (Lanes.fits_lt (Lanes.check_right hc))] at hh
    rw [Pivot.broadcast_eq,← hh,digit_pack _ hj]
    intro i _
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by decide))
  have hn : digit (2^368) j P ≠ 0 := Nat.ne_of_gt (hr j hj)
  have he := congrArg (digit (2^368) j) hp
  rw [Lanes.digit_and,hs] at he
  have hz : digit (2^368) j 0 = 0 := by simp [digit]
  rw [hz] at he
  obtain ⟨k,hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hn).mp he
  have ha := congrArg (digit (2^368) j) hm
  rw [Lanes.digit_and,Pivot.broadcast_eq,digit_pack (fun _ _ => by decide +kernel) hj] at ha
  have ht : Pivot.hit 8191 (digit (2^368) j P) = true := by
    rw [Pivot.hit,ha,bne_iff_ne]
    exact hn
  obtain ⟨p,hp,_,ht⟩ := (Pivot.hit_iff _ _).mp ht
  rw [hk,Nat.testBit_two_pow,decide_eq_true_eq] at ht
  exact ⟨p,hp,by rw [readSlot_eq,hk,ht]⟩

def seedTest (n V : ℕ) : Bool :=
  (V &&& Pivot.broadcast n 65535) == Pivot.broadcast n 1024

theorem seedTest_spec {n V j : ℕ} (h : seedTest n V = true) (hj : j < n) :
    lane (readSlot 368 j V) 0 = 1024 := by
  rw [seedTest,beq_iff_eq] at h
  have he := congrArg (digit (2^368) j) h
  rw [Lanes.digit_and,Pivot.broadcast_eq,Pivot.broadcast_eq,
    digit_pack (fun _ _ => by decide) hj,digit_pack (fun _ _ => by decide) hj] at he
  rw [lane,readSlot_eq 368]
  rw [readSlot,Nat.mul_zero,Nat.shiftRight_zero,show (1 : ℕ) <<< 16 - 1 = 65535 by decide]
  exact he

def pageCount (b : ℕ) := min 128 (2076168-128*b)
def pageRun (test : ℕ → Bool) (b : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => pageRun test b n && test (b+n)

structure Pages (test : ℕ → Bool) (b n : ℕ) : Prop where
  valid : ∀ j < n, test (b+j) = true

theorem pages_of_run {test : ℕ → Bool} {b n : ℕ} (h : pageRun test b n = true) : Pages test b n := by
  induction n with
  | zero => exact ⟨by intro j hj; omega⟩
  | succ n ih =>
    rw [pageRun,Bool.and_eq_true] at h
    refine ⟨fun j hj => ?_⟩
    by_cases e : j = n
    · exact e.symm ▸ h.2
    exact (ih h.1).valid j (by omega)

theorem pages_join {test : ℕ → Bool} {b n m : ℕ}
    (a : Pages test b n) (c : Pages test (b+n) m) : Pages test b (n+m) := by
  refine ⟨fun j hj => ?_⟩
  by_cases h : j < n
  · exact a.valid j h
  rw [show b+j=b+n+(j-n) by omega]
  exact c.valid _ (by omega)

end SquareFreeLists.Bank
