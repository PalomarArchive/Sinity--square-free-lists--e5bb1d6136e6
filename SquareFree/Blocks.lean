module

public import SquareFree.Core

@[expose] public section

namespace SquareFreeLists.Bank
open Packed

/-- A block reader supplies count consecutive mixed rows starting at start.
Rows are low to high, with 23 unsigned 16-bit entries per row. -/
abbrev Reader := ℕ → ℕ → ℕ
def grid (k : ℕ) := if k < 22 then 32768 else 26618

def row (f : Reader) (i : ℕ) := f i 1

def lane (x k : ℕ) := readSlot 16 k x

def Coherent (f : Reader) : Prop :=
  ∀ (start len : ℕ), len ≤ 128 → start + len ≤ 2076168 →
    f start len < 2^(368*len) ∧
    ∀ i < len, readSlot 368 i (f start len) = row f (start+i)

/-- High demand carries the pivot using the first 13 guard bits.
The price of a pure destination is indexed by its 26-bit rank window. -/
structure Store where
  demandLow : Reader
  demandHigh : Reader
  creditOld : Reader
  creditFresh : Reader
  demandOld1 : Reader
  demandOld2 : Reader
  creditPure : ℕ → ℕ

structure Valid (S : Store) : Prop where
  low : Coherent S.demandLow
  high : Coherent S.demandHigh
  old : Coherent S.creditOld
  fresh : Coherent S.creditFresh
  one : Coherent S.demandOld1
  two : Coherent S.demandOld2
  lowSmall : ∀ i < 2076168, row S.demandLow i < 2^367
  highSmall : ∀ i < 2076168, row S.demandHigh i < 2^367

end SquareFreeLists.Bank

namespace SquareFreeLists.Lanes
open Packed Signed

variable {w n X Y i S : ℕ}

/-- Check the total width and that all guard bits are zero. -/
def fits (w n X : ℕ) : Bool :=
  X < 1 <<< ((w+1)*n) && (X &&& guard w n) == 0

/-- Check both inputs and every unsigned lane comparison, with a constant
number of big integer operations independent of the lane count. -/
def check (w n X Y : ℕ) : Bool :=
  let H := guard w n
  fits w n X && fits w n Y && ((Y + H - X) &&& H) == H

theorem unpack {B : ℕ} (hB : 0 < B) (h : X < B^n) :
    pack B n (fun i => digit B i X) = X := by
  induction n generalizing X with
  | zero => simp only [pow_zero] at h; rw [pack]; omega
  | succ n ih =>
    have hd : X / B < B^n := (Nat.div_lt_iff_lt_mul hB).mpr (by rwa [← pow_succ])
    rw [pack,show (fun i => digit B (i+1) X) = (fun i => digit B i (X / B)) by
      ext i; rw [digit,digit,pow_succ',Nat.div_div_eq_div_mul], ih hd]
    simp [digit,Nat.mod_add_div]

private theorem half_lt (w : ℕ) : 2^w < 2^(w+1) := by
  have : 0 < 2^w := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega

theorem digit_and (w i X Y : ℕ) :
    digit (2^w) i (X &&& Y) = digit (2^w) i X &&& digit (2^w) i Y := by
  simp only [digit,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

private theorem bit {x : ℕ} (h : x < 2^(w+1)) :
    x &&& 2^w = if 2^w ≤ x then 2^w else 0 := by
  have hp : 0 < 2^w := Nat.pow_pos (by decide)
  rw [← Nat.mod_add_div (x &&& 2^w) (2^w),Nat.and_mod_two_pow,Nat.and_div_two_pow,
    Nat.mod_self,Nat.and_zero,Nat.zero_add,Nat.div_self hp]
  split
  · rw [pow_succ] at h
    have he : x = x-2^w+2^w * 1 := by omega
    rw [he,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (by omega)]
    simp
  · rw [Nat.div_eq_of_lt (by omega)]
    simp

private theorem digit_guard (w : ℕ) (hi : i < n) :
    digit (2^(w+1)) i (guard w n) = 2^w := by
  rw [guard_eq]
  exact digit_pack (fun _ _ => half_lt w) hi

private theorem guard_lt (w n : ℕ) : guard w n < (2^(w+1))^n := by
  rw [guard_eq]
  exact pack_lt (fun _ _ => half_lt w)

private theorem digit_lt (w i X : ℕ) : digit (2^w) i X < 2^w :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem fits_lt (h : fits w n X = true) : X < (2^(w+1))^n := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul] at h
  exact h.1

theorem fits_small (h : fits w n X = true) (hi : i < n) : digit (2^(w+1)) i X < 2^w := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq] at h
  have e := congrArg (digit (2^(w+1)) i) h.2
  rw [digit_and,digit_guard w hi,bit (digit_lt _ _ _)] at e
  by_contra! hx
  rw [if_pos hx] at e
  simp [digit] at e

theorem fits_of (h : X < (2^(w+1))^n) (hs : ∀ i < n, digit (2^(w+1)) i X < 2^w) :
    fits w n X = true := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul,
    beq_iff_eq]
  refine ⟨h,?_⟩
  rw [← unpack (Nat.pow_pos (by decide : 0 < 2)) h,guard_eq,
    ← pack_and _ _ _ _ (fun i _ => digit_lt _ _ _) (fun _ _ => half_lt _),
    ← pack_zero (2^(w+1)) n]
  apply pack_congr
  intro j hj
  rw [bit (digit_lt _ _ _),if_neg (not_le.mpr (hs j hj))]

theorem fits_pack {x : ℕ → ℕ} (h : ∀ i < n, x i < 2^w) :
    fits w n (pack (2^(w+1)) n x) = true := by
  have h' (j) (hj : j < n) := (h j hj).trans (half_lt w)
  exact fits_of (pack_lt h') fun j hj => by rw [digit_pack h' hj]; exact h j hj

theorem check_left (h : check w n X Y = true) : fits w n X = true := by
  simp only [check,Bool.and_eq_true] at h
  exact h.1.1

theorem check_right (h : check w n X Y = true) : fits w n Y = true := by
  simp only [check,Bool.and_eq_true] at h
  exact h.1.2

theorem comparison (hx : fits w n X = true) (hy : fits w n Y = true) :
    ((Y + guard w n - X) &&& guard w n) = pack (2^(w+1)) n
      (fun i => if digit (2^(w+1)) i X ≤ digit (2^(w+1)) i Y then 2^w else 0) := by
  let d := fun i => digit (2^(w+1)) i Y + 2^w - digit (2^(w+1)) i X
  have he : Y + guard w n - X = pack (2^(w+1)) n d := by
    unfold d
    rw [pack_sub,pack_add,unpack (Nat.pow_pos (by decide)) (fits_lt hy),
      unpack (Nat.pow_pos (by decide)) (fits_lt hx),guard_eq]
    intro i hi
    have := fits_small hx hi
    omega
  have hd (j) (hj : j < n) : d j < 2^(w+1) := by
    unfold d
    have := fits_small hy hj
    conv_rhs => rw [pow_succ]
    omega
  rw [he,guard_eq,← pack_and _ _ _ _ hd (fun _ _ => half_lt w)]
  apply pack_congr
  intro j hj
  rw [bit (hd j hj)]
  have := fits_small hx hj
  unfold d
  split_ifs <;> omega

theorem check_le (h : check w n X Y = true) (hi : i < n) :
    digit (2^(w+1)) i X ≤ digit (2^(w+1)) i Y := by
  have he := comparison (check_left h) (check_right h)
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  rw [h.2] at he
  have e := congrArg (digit (2^(w+1)) i) he
  rw [digit_guard w hi, digit_pack _ hi] at e
  · split at e
    · assumption
    · have := Nat.pow_pos (by decide : 0 < 2) (n:=w)
      omega
  · intro j _
    split
    · exact half_lt w
    · exact Nat.pow_pos (by decide)

theorem check_of (hx : fits w n X = true) (hy : fits w n Y = true)
    (hle : ∀ i < n, digit (2^(w+1)) i X ≤ digit (2^(w+1)) i Y) :
    check w n X Y = true := by
  simp only [check,hx,hy,Bool.true_and,beq_iff_eq,comparison hx hy]
  rw [guard_eq]
  exact pack_congr fun j hj => if_pos (hle j hj)

/-- Scalar form for callers using the shift-and-mask accessor. -/
theorem read_le (h : check w n X Y = true) (hi : i < n) :
    readSlot (w+1) i X ≤ readSlot (w+1) i Y := by
  rw [readSlot_eq,readSlot_eq]
  exact check_le h hi

def vmin (w n X Y : ℕ) := X - clip w n X Y
def vmax (w n X Y : ℕ) := Y + clip w n X Y

theorem clip_eq (hx : fits w n X = true) (hy : fits w n Y = true) :
    clip w n X Y = pack (2^(w+1)) n
      (fun i => digit (2^(w+1)) i X - digit (2^(w+1)) i Y) := by
  rw [← clip_pack w n _ _ (fun _ hi => fits_small hx hi) (fun _ hi => fits_small hy hi),
    unpack (Nat.pow_pos (by decide)) (fits_lt hx),unpack (Nat.pow_pos (by decide)) (fits_lt hy)]

theorem digit_clip (hx : fits w n X = true) (hy : fits w n Y = true) (hi : i < n) :
    digit (2^(w+1)) i (clip w n X Y) = digit (2^(w+1)) i X - digit (2^(w+1)) i Y := by
  rw [clip_eq hx hy]
  exact digit_pack (fun _ hj => lt_of_le_of_lt (Nat.sub_le _ _) ((fits_small hx hj).trans (half_lt w))) hi

theorem vmin_eq (hx : fits w n X = true) (hy : fits w n Y = true) :
    vmin w n X Y = pack (2^(w+1)) n
      (fun i => min (digit (2^(w+1)) i X) (digit (2^(w+1)) i Y)) := by
  rw [vmin,clip_eq hx hy]
  conv_lhs => lhs; rw [← unpack (Nat.pow_pos (by decide)) (fits_lt hx)]
  rw [← pack_sub _ _ _ _ (fun _ _ => Nat.sub_le _ _)]
  exact pack_congr fun _ _ => by omega

theorem vmax_eq (hx : fits w n X = true) (hy : fits w n Y = true) :
    vmax w n X Y = pack (2^(w+1)) n
      (fun i => max (digit (2^(w+1)) i X) (digit (2^(w+1)) i Y)) := by
  rw [vmax,clip_eq hx hy]
  conv_lhs => lhs; rw [← unpack (Nat.pow_pos (by decide)) (fits_lt hy)]
  rw [← pack_add]
  exact pack_congr fun _ _ => by omega

theorem digit_vmin (hx : fits w n X = true) (hy : fits w n Y = true) (hi : i < n) :
    digit (2^(w+1)) i (vmin w n X Y) = min (digit (2^(w+1)) i X) (digit (2^(w+1)) i Y) := by
  rw [vmin_eq hx hy]
  exact digit_pack (fun _ hj => (min_le_left _ _).trans_lt ((fits_small hx hj).trans (half_lt w))) hi

theorem digit_vmax (hx : fits w n X = true) (hy : fits w n Y = true) (hi : i < n) :
    digit (2^(w+1)) i (vmax w n X Y) = max (digit (2^(w+1)) i X) (digit (2^(w+1)) i Y) := by
  rw [vmax_eq hx hy]
  exact digit_pack (fun _ hj => (max_lt (fits_small hx hj) (fits_small hy hj)).trans (half_lt w)) hi

theorem fits_clip (hx : fits w n X = true) (hy : fits w n Y = true) :
    fits w n (clip w n X Y) = true := by
  rw [clip_eq hx hy]
  exact fits_pack fun _ hj => (Nat.sub_le _ _).trans_lt (fits_small hx hj)

theorem fits_vmin (hx : fits w n X = true) (hy : fits w n Y = true) :
    fits w n (vmin w n X Y) = true := by
  rw [vmin_eq hx hy]
  exact fits_pack fun _ hj => (min_le_left _ _).trans_lt (fits_small hx hj)

theorem fits_vmax (hx : fits w n X = true) (hy : fits w n Y = true) :
    fits w n (vmax w n X Y) = true := by
  rw [vmax_eq hx hy]
  exact fits_pack fun _ hj => max_lt (fits_small hx hj) (fits_small hy hj)

/-- Expand each high selector bit into the w lower bits of its own lane. -/
def expand (w n S : ℕ) :=
  let K := S &&& guard w n
  K - (K >>> w)

/-- In a lane with selector bit set, return X, otherwise return Y.
The other bits in S are ignored, including bits above the entire vector. -/
def mux (w n S X Y : ℕ) :=
  let M := expand w n S
  (X &&& M) + (Y - (Y &&& M))

def selected (w S i : ℕ) : Bool := S.testBit ((w+1)*i+w)

theorem selected_iff (w S i : ℕ) :
    selected w S i = true ↔ 2^w ≤ digit (2^(w+1)) i S := by
  have he : (digit (2^(w+1)) i S).testBit w = selected w S i := by
    unfold digit selected
    rw [Nat.testBit_mod_two_pow,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]
    simp
  rw [← he,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  have h := digit_lt (w+1) i S
  conv_rhs at h => rw [pow_succ]
  by_cases hge : 2^w ≤ digit (2^(w+1)) i S
  · have e : digit (2^(w+1)) i S / 2^w = 1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    rw [e]
    simp [hge]
  · rw [Nat.div_eq_of_lt (by omega)]
    simp [hge]

theorem expand_eq (w n S : ℕ) :
    expand w n S = pack (2^(w+1)) n (fun i => if selected w S i then 2^w-1 else 0) := by
  let f := fun i => if selected w S i then 1 else 0
  have hp : 0 < 2^w := Nat.pow_pos (by decide)
  have h : S &&& guard w n = 2^w * pack (2^(w+1)) n f := by
    have ht : S &&& guard w n < (2^(w+1))^n := lt_of_le_of_lt Nat.and_le_right (guard_lt w n)
    rw [← unpack (Nat.pow_pos (by decide)) ht,← pack_mul]
    apply pack_congr
    intro j hj
    rw [digit_and,digit_guard w hj,bit (digit_lt _ _ _)]
    simp only [← selected_iff]
    unfold f
    split <;> simp
  simp only [expand,h,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ hp]
  rw [show 2^w * pack (2^(w+1)) n f - pack (2^(w+1)) n f =
    (2^w-1) * pack (2^(w+1)) n f by rw [Nat.sub_mul,Nat.one_mul],← pack_mul]
  apply pack_congr
  intro j _
  unfold f
  split <;> simp

private theorem mask_eq (hx : fits w n X = true) (S : ℕ) :
    X &&& expand w n S = pack (2^(w+1)) n
      (fun i => if selected w S i then digit (2^(w+1)) i X else 0) := by
  have hm (j : ℕ) (_hj : j < n) : (if selected w S j then 2^w-1 else 0) < 2^(w+1) := by
    have := half_lt w
    split <;> omega
  rw [expand_eq]
  conv_lhs => lhs; rw [← unpack (Nat.pow_pos (by decide)) (fits_lt hx)]
  rw [← pack_and _ _ _ _ (fun _ _ => digit_lt _ _ _) hm]
  apply pack_congr
  intro j hj
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (fits_small hx hj)]
  · exact Nat.and_zero _

theorem mux_eq (hx : fits w n X = true) (hy : fits w n Y = true) (S : ℕ) :
    mux w n S X Y = pack (2^(w+1)) n
      (fun i => if selected w S i then digit (2^(w+1)) i X else digit (2^(w+1)) i Y) := by
  simp only [mux,mask_eq hx S,mask_eq hy S]
  conv_lhs => rhs; lhs; rw [← unpack (Nat.pow_pos (by decide)) (fits_lt hy)]
  rw [← pack_sub _ _ _ _ (fun j _ => by split <;> omega),← pack_add]
  apply pack_congr
  intro j _
  split <;> omega

theorem digit_mux (hx : fits w n X = true) (hy : fits w n Y = true) (hi : i < n) :
    digit (2^(w+1)) i (mux w n S X Y) =
      if selected w S i then digit (2^(w+1)) i X else digit (2^(w+1)) i Y := by
  rw [mux_eq hx hy S]
  exact digit_pack (fun _ _ => by split <;> apply digit_lt) hi

theorem fits_mux (hx : fits w n X = true) (hy : fits w n Y = true) (S : ℕ) :
    fits w n (mux w n S X Y) = true := by
  rw [mux_eq hx hy S]
  exact fits_pack fun _ hj => by split; exact fits_small hx hj; exact fits_small hy hj

theorem fits_iff :
    fits w n X = true ↔ X < (2^(w+1))^n ∧ ∀ i < n, digit (2^(w+1)) i X < 2^w :=
  ⟨fun h => ⟨fits_lt h, fun _ hi => fits_small h hi⟩, fun h => fits_of h.1 h.2⟩

theorem check_iff :
    check w n X Y = true ↔ fits w n X = true ∧ fits w n Y = true ∧
      ∀ i < n, digit (2^(w+1)) i X ≤ digit (2^(w+1)) i Y :=
  ⟨fun h => ⟨check_left h,check_right h,fun _ hi => check_le h hi⟩,
    fun h => check_of h.1 h.2.1 h.2.2⟩

end SquareFreeLists.Lanes

namespace SquareFreeLists.Pivot
open Packed
set_option exponentiation.threshold 1024

variable {n i X low high : ℕ}

/-- Repeat a 368-bit pattern over n consecutive states without recursion. -/
def broadcast (n pattern : ℕ) :=
  pattern * (((1 <<< (368*n))-1) / ((1 <<< 368)-1))

/-- Encode the first thirteen membership bits in the corresponding
16-bit guards. The guard of the last lane remains available. -/
def spread (mask : ℕ) : ℕ :=
  pack (2^16) 13 (fun p => if mask.testBit p then 2^15 else 0)

def hit (mask v : ℕ) : Bool := (v &&& spread mask) != 0

def marks (n mask high : ℕ) :=
  (high &&& broadcast n (spread mask)) + broadcast n ((1 <<< 367)-1)

/-- Select the entire low state on a pivot hit, retaining the high state
and its pivot metadata on a miss. Neither price is assumed larger. -/
def mux (n mask low high : ℕ) : ℕ := Lanes.mux 367 n (marks n mask high) low high

def clear (n X : ℕ) : ℕ :=
  let H := Signed.guard 15 23
  X &&& broadcast n (H - (H >>> 15))

theorem fits_of (hx : X < 1 <<< (368*n)) (h : ∀ i < n, readSlot 368 i X < 2^367) :
    Lanes.fits 367 n X = true := by
  apply Lanes.fits_of
  · simpa only [Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul] using hx
  · intro j hj
    simpa only [readSlot_eq] using h j hj

theorem broadcast_eq (n pattern : ℕ) :
    broadcast n pattern = pack (2^368) n (fun _ => pattern) := by
  simp only [broadcast,Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul,
    ← Signed.pack_ones (by decide : 1 < 2^368),← Signed.pack_mul,Nat.mul_one]

private theorem spread_lt (mask : ℕ) : spread mask < (2^16)^13 := by
  apply pack_lt
  intro p _
  split <;> decide

private theorem hit_digit (mask v p : ℕ) (hp : p < 13) :
    digit (2^16) p (v &&& spread mask) =
      if mask.testBit p && v.testBit (16*p+15) then 2^15 else 0 := by
  have he : (digit (2^16) p v).testBit 15 = v.testBit (16*p+15) := by
    rw [digit,Nat.testBit_mod_two_pow,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]
    rfl
  rw [Lanes.digit_and,spread,digit_pack (fun _ _ => by split <;> decide) hp]
  cases mask.testBit p <;> simp only [Bool.false_eq_true,if_false,if_true,
    Bool.false_and,Bool.true_and,Nat.and_zero,Nat.and_two_pow,he]
  cases v.testBit (16*p+15) <;> rfl

theorem hit_iff (mask v : ℕ) :
    hit mask v = true ↔ ∃ p < 13, mask.testBit p = true ∧ v.testBit (16*p+15) = true := by
  rw [hit,bne_iff_ne]
  constructor
  · intro h
    by_contra! hn
    apply h
    have ht : v &&& spread mask < (2^16)^13 := lt_of_le_of_lt Nat.and_le_right (spread_lt mask)
    rw [← Lanes.unpack (by decide : 0 < 2^16) ht,← pack_zero (2^16) 13]
    refine Signed.pack_congr fun p hp => ?_
    rw [hit_digit mask v p hp]
    cases hm : mask.testBit p
    · rfl
    · simp [hn p hp hm]
  · rintro ⟨p,hp,hm,hv⟩ h
    have he := hit_digit mask v p hp
    simp [h,hm,hv,digit] at he

private theorem spread_small (mask : ℕ) : spread mask < 2^367 :=
  (spread_lt mask).trans (by decide)

private theorem marks_eq (n mask high : ℕ) :
    marks n mask high = pack (2^368) n
      (fun j => (digit (2^368) j high &&& spread mask) + (2^367-1)) := by
  have he : high &&& broadcast n (spread mask) < (2^368)^n := by
    apply lt_of_le_of_lt Nat.and_le_right
    rw [broadcast_eq]
    exact pack_lt fun _ _ => (spread_small mask).trans (by decide)
  unfold marks
  rw [← Lanes.unpack (by decide : 0 < 2^368) he,broadcast_eq,broadcast_eq,
    ← pack_add]
  apply Signed.pack_congr
  intro j hj
  rw [Lanes.digit_and,digit_pack (fun _ _ => (spread_small mask).trans (by decide)) hj]
  rfl

theorem selected_eq (mask high : ℕ) (hi : i < n) :
    Lanes.selected 367 (marks n mask high) i = hit mask (readSlot 368 i high) := by
  have hb (j : ℕ) (_ : j < n) :
      (digit (2^368) j high &&& spread mask) + (2^367-1) < 2^368 := by
    have ht : digit (2^368) j high &&& spread mask < 2^367 := lt_of_le_of_lt Nat.and_le_right (spread_small mask)
    omega
  apply Bool.eq_iff_iff.mpr
  rw [Lanes.selected_iff,marks_eq,readSlot_eq,hit,bne_iff_ne]
  change 2^367 ≤ digit (2^368) i _ ↔ _
  rw [digit_pack hb hi]
  omega

theorem read_mux (mask : ℕ) (hl : Lanes.fits 367 n low = true)
    (hh : Lanes.fits 367 n high = true) (hi : i < n) :
    readSlot 368 i (mux n mask low high) =
      if hit mask (readSlot 368 i high) then readSlot 368 i low else readSlot 368 i high := by
  have h := Lanes.digit_mux (S := marks n mask high) hl hh hi
  rw [selected_eq mask high hi] at h
  simpa only [mux,readSlot_eq] using h

theorem fits_mux (mask : ℕ) (hl : Lanes.fits 367 n low = true)
    (hh : Lanes.fits 367 n high = true) : Lanes.fits 367 n (mux n mask low high) = true :=
  Lanes.fits_mux hl hh _

private theorem pattern_eq :
    Signed.guard 15 23 - (Signed.guard 15 23 >>> 15) =
      pack (2^16) 23 (fun _ => 2^15 - 1) := by decide +kernel

theorem read_clear (hi : i < n) :
    readSlot 368 i (clear n X) = clear 1 (readSlot 368 i X) := by
  have h : Signed.guard 15 23 - (Signed.guard 15 23 >>> 15) < 2^368 := by decide +kernel
  simp only [readSlot_eq,clear,broadcast_eq,Lanes.digit_and,
    digit_pack (fun _ _ => h) hi]
  rw [pack,pack,Nat.mul_zero,Nat.add_zero]

theorem read_clear_lane {j : ℕ} (hj : j < 23) :
    readSlot 16 j (clear 1 X) = readSlot 16 j X % 2^15 := by
  simp only [readSlot_eq,clear,broadcast_eq,pattern_eq]
  rw [pack,pack,Nat.mul_zero,Nat.add_zero,Lanes.digit_and,
    digit_pack (fun _ _ => by decide) hj,Nat.and_two_pow_sub_one_eq_mod]

/-- Sequential prefix and suffix selection. Even if the low word carries
metadata, a second hit still selects that same low word. -/
theorem read_twice (a b : ℕ) (hl : Lanes.fits 367 n low = true)
    (hh : Lanes.fits 367 n high = true) (hi : i < n) :
    readSlot 368 i (mux n b low (mux n a low high)) =
      if hit a (readSlot 368 i high) || hit b (readSlot 368 i high)
      then readSlot 368 i low else readSlot 368 i high := by
  rw [read_mux b hl (fits_mux a hl hh) hi,read_mux a hl hh hi]
  cases hit a (readSlot 368 i high) <;> simp

end SquareFreeLists.Pivot
