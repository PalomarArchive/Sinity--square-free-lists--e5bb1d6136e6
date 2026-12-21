module

public import SquareFree.OrientationDefs

@[expose] public section

set_option exponentiation.threshold 512
set_option maxRecDepth 4096

namespace SquareFreeLists.Orientation
open Packed Pivot
variable {n V A i k : ℕ}

theorem nested (X i k : ℕ) (hk : k < 23) :
    readSlot 16 (23*i+k) X = readSlot 16 k (readSlot 368 i X) := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [readSlot_eq,digit,Nat.testBit_mod_two_pow,← pow_mul,
    ← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]
  by_cases ht : t < 16
  · simp [ht,show 16*k+t < 368 by omega,show 16*(23*i+k)+t=368*i+(16*k+t) by omega]
  · simp [ht]

theorem read_alpha (A : ℕ) (hi : i < n) (hk : k < 23) :
    readSlot 16 (23*i+k) (alpha n A) = readSlot 16 (23*i+k) A % 32768 := by
  rw [nested _ _ _ hk,alpha,read_clear hi,read_clear_lane hk,← nested _ _ _ hk]
  rfl

private theorem slot_and (w j X Y : ℕ) :
    readSlot w j (X &&& Y) = readSlot w j X &&& readSlot w j Y := by
  simp only [readSlot_eq,Lanes.digit_and]

private theorem slot_broadcast {p : ℕ} (hp : p < 2^368) (hi : i < n) :
    readSlot 368 i (broadcast n p) = p := by
  rw [broadcast_eq,readSlot_eq,digit_pack (fun _ _ => hp) hi]

private theorem slot_mask (s X : ℕ) (hs : s + 16 ≤ 368) (hi : i < n) :
    readSlot 368 i ((X >>> s) &&& broadcast n 65535) =
      (readSlot 368 i X >>> s) % 2^16 := by
  rw [slot_and,slot_broadcast (by decide) hi,show 65535=2^16-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [readSlot_eq,digit,Nat.testBit_mod_two_pow,← pow_mul,
    ← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]
  by_cases ht : t < 16
  · simp [ht,show t < 368 by omega,show s+t < 368 by omega,
      show s+(368*i+t)=368*i+(s+t) by omega]
  · simp [ht]

private theorem scalar {x : ℕ} (hx : x < 8192) :
    (89531926179 * x + 68719476735) / 2^36 = (1302861*x+999999)/1000000 := by
  omega

private theorem rep {X : ℕ} {f : ℕ → ℕ}
    (hb : X < (2^368)^n) (he : ∀ j < n, readSlot 368 j X = f j) :
    X = pack (2^368) n f := by
  rw [← Lanes.unpack (by decide : 0 < 2^368) hb]
  apply Signed.pack_congr
  intro j hj
  rw [← readSlot_eq,he j hj]

private theorem broad_lt {p : ℕ} (n : ℕ) (hp : p < 2^368) :
    broadcast n p < (2^368)^n := by
  rw [broadcast_eq]
  exact pack_lt (fun _ _ => hp)

def Small (n V : ℕ) := ∀ i < n, ∀ k < 23, readSlot 16 (23*i+k) V < 8192

def lastVal (V j : ℕ) := readSlot 16 (23*j+22) V
def numerator (V j : ℕ) := 89531926179 * lastVal V j + 68719476735

private theorem hx (V n : ℕ) : (V >>> 352) &&& broadcast n 65535 =
    pack (2^368) n (lastVal V) := by
    apply rep (lt_of_le_of_lt Nat.and_le_right (broad_lt n (by decide)))
    intro j hj
    rw [slot_mask _ _ (by decide) hj]
    unfold lastVal
    rw [nested _ _ _ (by decide),readSlot_eq 16,digit,← pow_mul,← Nat.shiftRight_eq_div_pow,
      show 16 * 22 = 352 by decide]

private theorem hz (hv : Small n V) :
    (pack (2^368) n (numerator V) >>> 36) &&& broadcast n 65535 =
      pack (2^368) n (fun j => laneTotal V j 22) := by
  have hy : ∀ j < n, numerator V j < 2^368 := by
    intro j hj
    have : lastVal V j < 8192 := hv _ hj _ (by decide)
    unfold numerator
    omega
  apply rep (lt_of_le_of_lt Nat.and_le_right (broad_lt n (by decide)))
  intro j hj
  rw [slot_mask _ _ (by decide) hj,readSlot_eq,digit_pack hy hj,Nat.shiftRight_eq_div_pow]
  have h : lastVal V j < 8192 := hv _ hj _ (by decide)
  unfold numerator
  rw [scalar h,Nat.mod_eq_of_lt (by omega)]
  simp only [laneTotal,show ¬(22:ℕ)<22 by decide,↓reduceIte,lastVal]

private theorem H (V n : ℕ) : 89531926179 * pack (2^368) n (lastVal V) +
    broadcast n 68719476735 = pack (2^368) n (numerator V) := by
    unfold numerator
    rw [pack_add,Signed.pack_mul,broadcast_eq]

private theorem term_eq (hv : Small n V) :
    terminal n V = pack (2^368) n (fun j => 2^352 * laneTotal V j 22) := by
  have e := congrArg (fun a : ℕ => (89531926179 * a + broadcast n 68719476735)) (hx V n)
  have q := (congrArg (fun a : ℕ => (a >>> 36) &&& broadcast n 65535) (e.trans (H V n))).trans (hz hv)
  refine (congrArg (fun a : ℕ => a <<< 352) q).trans ?_
  rw [Nat.shiftLeft_eq,Nat.mul_comm _ (2^352),← Signed.pack_mul]

theorem laneTotal_lt (hv : Small n V) (hi : i < n) (hk : k < 23) :
    laneTotal V i k < 32768 := by
  unfold laneTotal
  split
  · have := hv i hi (k+1) (by omega)
    split <;> omega
  · have := hv i hi 22 (by decide)
    omega

private theorem term_lt (hv : Small n V) :
    ∀ j < n, 2^352 * laneTotal V j 22 < 2^368 := by
  intro j hj
  have := laneTotal_lt hv hj (by decide : 22 < 23)
  omega

private theorem read_term (hv : Small n V) (hi : i < n) (hk : k < 23) :
    readSlot 16 (23*i+k) (terminal n V) = if k < 22 then 0 else laneTotal V i k := by
  rw [nested _ _ _ hk,term_eq hv,readSlot_eq 368,digit_pack (term_lt hv) hi,
    readSlot_eq,digit,← pow_mul]
  split
  · have hd : 2^(16*k+16) ∣ 2^352 * laneTotal V i 22 :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
    rw [pow_add] at hd
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_div_of_mul_dvd hd)
  · have he : k = 22 := by omega
    rw [he,show 16*22=352 by decide,Nat.mul_div_cancel_left _ (by decide),
      Nat.mod_eq_of_lt (lt_trans (laneTotal_lt hv hi (by decide)) (by decide))]

private theorem read_first (V : ℕ) (hi : i < n) (hk : k < 23) :
    readSlot 16 (23*i+k) (first n V) =
      if k < 22 then readSlot 16 (23*i+(k+1)) V else 0 := by
  have hm : ∀ t : Fin 23, readSlot 16 t.val ((1 <<< 352)-1) =
      if t.val < 22 then 65535 else 0 := by decide +kernel
  rw [first,slot_and,nested (broadcast _ _) _ _ hk,slot_broadcast (by decide) hi,hm ⟨k,hk⟩]
  split
  · rw [show 65535 = 2^16-1 by decide,Nat.and_two_pow_sub_one_eq_mod,readSlot_eq,
      digit,Nat.mod_mod,← pow_mul,← Nat.shiftRight_eq_div_pow,← Nat.shiftRight_add,
      show 16+16*(23*i+k)=16*(23*i+(k+1)) by omega,readSlot_eq,digit,← pow_mul,
      Nat.shiftRight_eq_div_pow]
    
  · simp [*]

private theorem summed (hv : Small n V) (hi : i < n) (hk : k < 23) :
    readSlot 16 (23*i+k) (first n V) +
    readSlot 16 (23*i+k) (first n V &&& broadcast n twiceMask) +
    readSlot 16 (23*i+k) (terminal n V) = laneTotal V i k := by
  have hm : ∀ t : Fin 23, readSlot 16 t.val twiceMask =
      if twice t.val then 65535 else 0 := by decide +kernel
  rw [slot_and,nested (broadcast _ _) _ _ hk,slot_broadcast (by decide +kernel) hi,hm ⟨k,hk⟩,
    read_first V hi hk,read_term hv hi hk]
  by_cases h : k < 22
  · have hx := hv i hi (k+1) (by omega)
    cases ht : twice k <;>
      simp only [ht,h,laneTotal,↓reduceIte,Bool.false_eq_true,Nat.and_zero,show 65535=2^16-1 by decide,Nat.and_two_pow_sub_one_eq_mod] <;> omega
  · simp [h]

private theorem widths (n : ℕ) : (2^16)^(n*23) = (2^368)^n := by
  rw [← pow_mul,← pow_mul,show 16*(n*23)=368*n by omega]

private theorem flat {P : ℕ → Prop} (h : ∀ i < n, ∀ k < 23, P (23*i+k)) :
    ∀ j < n*23, P j := by
  intro j hj
  simpa only [Nat.div_add_mod] using h (j/23) (by omega) (j%23) (by omega)

def sums (n V j : ℕ) :=
  readSlot 16 j (first n V) + readSlot 16 j (first n V &&& broadcast n twiceMask) +
    readSlot 16 j (terminal n V)

private theorem sums_bound (hv : Small n V) :
    ∀ j < n*23, sums n V j < 32768 := by
  apply flat
  intro i hi k hk
  rw [sums,summed hv hi hk]
  exact laneTotal_lt hv hi hk

private theorem total_eq (hv : Small n V) :
    total n V = pack (2^16) (n*23) (sums n V) := by
  have hx : first n V < (2^16)^(n*23) := by
    rw [widths]
    exact lt_of_le_of_lt Nat.and_le_right (broad_lt n (by decide))
  have hy : first n V &&& broadcast n twiceMask < (2^16)^(n*23) := lt_of_le_of_lt Nat.and_le_left hx
  have hz : terminal n V < (2^16)^(n*23) := by
    rw [widths,term_eq hv]
    exact pack_lt (term_lt hv)
  unfold sums
  simp only [total,readSlot_eq,pack_add,Lanes.unpack (by decide : 0 < 2^16) hx,
    Lanes.unpack (by decide : 0 < 2^16) hy,Lanes.unpack (by decide : 0 < 2^16) hz]

theorem read_total (hv : Small n V) (hi : i < n) (hk : k < 23) :
    readSlot 16 (23*i+k) (total n V) = laneTotal V i k := by
  rw [total_eq hv,readSlot_eq,digit_pack (fun j hj => lt_trans (sums_bound hv j hj)
    (by decide : 32768 < 2^16)) (by omega),sums,summed hv hi hk]

private theorem masked (V : ℕ) (hi : i < n) (hk : k < 23) :
    readSlot 16 (23*i+k) (V &&& broadcast n valueMask) =
      readSlot 16 (23*i+k) V % 8192 := by
  have hm : ∀ t : Fin 23, readSlot 16 t.val valueMask = 2^13-1 := by decide +kernel
  rw [slot_and,nested (broadcast _ _) _ _ hk,slot_broadcast (by decide +kernel) hi,
    hm ⟨k,hk⟩,Nat.and_two_pow_sub_one_eq_mod]

private theorem mask_small (h : V &&& broadcast n valueMask = V) : Small n V := by
  intro i hi k hk
  have he := masked V hi hk
  rw [h] at he
  exact he.symm ▸ Nat.mod_lt _ (by decide : 0 < 8192)

private theorem mask_eq (hv : V < 2^(368*n)) (h : Small n V) :
    V &&& broadcast n valueMask = V := by
  have hv' : V < (2^16)^(n*23) := by rw [widths,← pow_mul]; exact hv
  have hu : V &&& broadcast n valueMask < (2^16)^(n*23) :=
    lt_of_le_of_lt Nat.and_le_left hv'
  refine (Lanes.unpack (by decide) hu).symm.trans (Eq.trans ?_ (Lanes.unpack (by decide) hv'))
  apply Signed.pack_congr
  apply flat
  intro i hi k hk
  rw [← readSlot_eq,← readSlot_eq,masked V hi hk,Nat.mod_eq_of_lt (h i hi k hk)]

theorem small (h : check n V A = true) : Small n V := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  exact mask_small h.1.1

theorem checked (h : check n V A = true) :
    Lanes.check 15 (n*23) (alpha n A) (total n V) = true := by
  simp only [check,Bool.and_eq_true] at h
  exact h.2

theorem check_iff (hv : V < 2^(368*n)) (ha : A < 2^(368*n)) :
    check n V A = true ↔ ∀ i < n, ∀ k < 23, readSlot 16 (23*i+k) V < 8192 ∧
      readSlot 16 (23*i+k) A % 32768 ≤ laneTotal V i k := by
  constructor
  · intro h i hi k hk
    refine ⟨small h i hi k hk,?_⟩
    rw [← read_alpha A hi hk,← read_total (small h) hi hk]
    exact Lanes.read_le (checked h) (by omega)
  intro h
  have hs : Small n V := fun i hi k hk => (h i hi k hk).1
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Nat.shiftLeft_eq,Nat.one_mul]
  refine ⟨⟨mask_eq hv hs,ha⟩,Lanes.check_of ?_ ?_ ?_⟩
  · apply Lanes.fits_of
    · change alpha n A < (2^16)^(n*23)
      rw [widths,← pow_mul]
      exact lt_of_le_of_lt Nat.and_le_left ha
    · apply flat
      intro i hi k hk
      change digit (2^16) _ _ < 32768
      rw [← readSlot_eq,read_alpha A hi hk]
      exact Nat.mod_lt _ (by decide)
  · rw [total_eq hs]
    exact Lanes.fits_pack (sums_bound hs)
  · apply flat
    intro i hi k hk
    change digit (2^16) _ _ ≤ digit (2^16) _ _
    rw [← readSlot_eq,← readSlot_eq,read_alpha A hi hk,read_total hs hi hk]
    exact (h i hi k hk).2

private theorem beta_eq (h : check n V A = true) :
    beta n V A = Signed.clip 15 (n*23) (total n V) (alpha n A) := by
  have hx := Lanes.check_left (checked h)
  have hy := Lanes.check_right (checked h)
  rw [Lanes.clip_eq hy hx,Signed.pack_sub _ _ _ _ (fun _ hj => Lanes.check_le (checked h) hj),
    Lanes.unpack (by decide) (Lanes.fits_lt hy),Lanes.unpack (by decide) (Lanes.fits_lt hx)]
  rfl

theorem fits_beta (h : check n V A = true) :
    Lanes.fits 15 (n*23) (beta n V A) = true := by
  rw [beta_eq h]
  exact Lanes.fits_clip (Lanes.check_right (checked h)) (Lanes.check_left (checked h))

theorem fits_high (h : check n V A = true) :
    Lanes.fits 15 (n*23) (high n V A) = true :=
  Lanes.fits_vmax (Lanes.check_left (checked h)) (fits_beta h)

theorem fits_old1 (h : check n V A = true) :
    Lanes.fits 15 (n*23) (old1 n V A) = true :=
  Lanes.fits_mux (fits_high h) (fits_beta h) A

theorem fits_old2 (h : check n V A = true) :
    Lanes.fits 15 (n*23) (old2 n V A) = true :=
  Lanes.fits_mux (fits_beta h) (fits_high h) A

private theorem bound {X : ℕ} (h : Lanes.fits 15 (n*23) X = true) : X < 2^(368*n) := by
  rw [pow_mul,← widths]
  exact Lanes.fits_lt h

theorem alpha_lt (h : check n V A = true) : alpha n A < 2^(368*n) :=
  bound (Lanes.check_left (checked h))

theorem beta_lt (h : check n V A = true) : beta n V A < 2^(368*n) := bound (fits_beta h)
theorem high_lt (h : check n V A = true) : high n V A < 2^(368*n) := bound (fits_high h)
theorem old1_lt (h : check n V A = true) : old1 n V A < 2^(368*n) := bound (fits_old1 h)
theorem old2_lt (h : check n V A = true) : old2 n V A < 2^(368*n) := bound (fits_old2 h)

theorem read_beta (h : check n V A = true) (hi : i < n) (hk : k < 23) :
    readSlot 16 (23*i+k) (beta n V A) = laneTotal V i k - readSlot 16 (23*i+k) (alpha n A) := by
  rw [beta_eq h,← read_total (small h) hi hk,readSlot_eq,readSlot_eq,readSlot_eq]
  exact Lanes.digit_clip (Lanes.check_right (checked h)) (Lanes.check_left (checked h)) (by omega)

theorem read_high (h : check n V A = true) (hi : i < n) (hk : k < 23) :
    readSlot 16 (23*i+k) (high n V A) =
      max (readSlot 16 (23*i+k) (alpha n A)) (readSlot 16 (23*i+k) (beta n V A)) := by
  simp only [readSlot_eq]
  exact Lanes.digit_vmax (Lanes.check_left (checked h)) (fits_beta h) (by omega)

private theorem read_mux {X Y j : ℕ} (hx : Lanes.fits 15 n X = true)
    (hy : Lanes.fits 15 n Y = true) (hj : j < n) :
    readSlot 16 j (Lanes.mux 15 n A X Y) =
      if 32768 ≤ readSlot 16 j A then readSlot 16 j X else readSlot 16 j Y := by
  simp only [readSlot_eq]
  exact (Lanes.digit_mux (S := A) hx hy hj).trans (if_congr (Lanes.selected_iff 15 A j) rfl rfl)

theorem read_old1 (h : check n V A = true) (hi : i < n) (hk : k < 23) :
    readSlot 16 (23*i+k) (old1 n V A) =
      if 32768 ≤ readSlot 16 (23*i+k) A then readSlot 16 (23*i+k) (high n V A)
      else readSlot 16 (23*i+k) (beta n V A) :=
  read_mux (fits_high h) (fits_beta h) (by omega)

theorem read_old2 (h : check n V A = true) (hi : i < n) (hk : k < 23) :
    readSlot 16 (23*i+k) (old2 n V A) =
      if 32768 ≤ readSlot 16 (23*i+k) A then readSlot 16 (23*i+k) (beta n V A)
      else readSlot 16 (23*i+k) (high n V A) :=
  read_mux (fits_beta h) (fits_high h) (by omega)

end SquareFreeLists.Orientation
