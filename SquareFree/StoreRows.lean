module

public import SquareFree.Store
public import SquareFree.EchoProof
public import SquareFree.Alpha

@[expose] public section

namespace SquareFreeLists.Bank
open Packed
noncomputable section

/-- An exact description of every 16-bit lane in every admissible read. -/
structure PackedRows (f : Reader) (g : ℕ → ℕ → ℕ) : Prop where
  small : ∀ i < 2076168, ∀ k < 23, g i k < 2^16
  flat : ∀ s n, n ≤ 128 → s+n ≤ 2076168 →
    f s n = pack (2^16) (n*23) (fun t => g (s+t/23) (t%23))

variable {f : Reader} {g : ℕ → ℕ → ℕ} {i k s n : ℕ}

theorem of_coherent (hf : Coherent f)
    (he : ∀ i < 2076168, ∀ k < 23, lane (row f i) k = g i k) :
    PackedRows f g := by
  constructor
  · intro i hi k hk
    rw [← he i hi k hk,lane,readSlot_eq]
    exact Nat.mod_lt _ (by decide)
  intro s n hn hs
  obtain ⟨hl,hr⟩ := hf s n hn hs
  have hl' : f s n < (2^16)^(n*23) := by
    rw [← pow_mul,show 16*(n*23) = 368*n by omega]
    exact hl
  rw [← Lanes.unpack (by decide) hl']
  refine Signed.pack_congr fun t ht => ?_
  have hm : t%23 < 23 := by omega
  have hd : t/23 < n := by omega
  rw [← readSlot_eq,← he (s+t/23) (by omega) (t%23) hm,lane,← hr _ hd,
      ← Orientation.nested _ _ _ hm,Nat.div_add_mod]

theorem PackedRows.block (h : PackedRows f g) (hn : n ≤ 128) (hs : s+n ≤ 2076168) :
    f s n = pack (2^368) n (fun j => pack (2^16) 23 (g (s+j))) := by
  rw [h.flat s n hn hs]
  exact (Signed.flatten (2^16) 23 n (by decide) (fun j => g (s+j))).symm

theorem PackedRows.row_eq (h : PackedRows f g) (hi : i < 2076168) :
    row f i = pack (2^16) 23 (g i) := by
  rw [row,h.block (by decide) (by omega),pack,pack]
  simp only [Nat.add_zero,Nat.mul_zero]

theorem PackedRows.read (h : PackedRows f g) (hi : i < 2076168) (hk : k < 23) :
    lane (row f i) k = g i k := by
  rw [lane,h.row_eq hi,readSlot_eq,digit_pack (h.small _ hi) hk]

theorem PackedRows.coherent (h : PackedRows f g) : Coherent f := by
  intro s n hn hs
  have hj (j : ℕ) (hj : j < n) : pack (2^16) 23 (g (s+j)) < 2^368 :=
    pack_lt (h.small _ (by omega))
  rw [h.block hn hs,pow_mul]
  refine ⟨pack_lt hj,fun j hj' => ?_⟩
  rw [readSlot_eq,digit_pack hj hj',h.row_eq (by omega)]

theorem PackedRows.top (h : PackedRows f g) (hi : i < 2076168) (hk : g i 22 < 32768) :
    row f i < 2^367 := by
  have hl : row f i < (2^16)^23 := by
    rw [h.row_eq hi]
    exact pack_lt (h.small _ hi)
  have he := h.read hi (show 22 < 23 by decide)
  rw [lane,readSlot_eq,digit] at he
  have hm : row f i / (2^16)^22 < 2^16 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ']
    exact hl
  rw [Nat.mod_eq_of_lt hm] at he
  exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < ((2:ℕ)^16)^22)).mp
    (he.trans_lt hk)

theorem mark_eq (n : ℕ) : mark n = pack (2^16) (n*23) (fun _ => 32767) := by
  unfold mark
  change 32767 * (((1 <<< (16*(n*23))) - 1) / (2^16 - 1)) = _
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul,
    ← Signed.pack_ones (by decide : 1 < 2^16),← Signed.pack_mul]

theorem pivot_rows : PackedRows pivot
    (fun i k => if k = pivotAt i then 32768 else 0) := by
  apply of_coherent pivot_coherent
  intro i hi k hk
  have he : row pivot i =
      pack (2^16) 23 (fun k => (2:ℕ)^15 * (if k = pivotAt i then 1 else 0)) := by
    rw [pivot_eq hi,Signed.pack_mul,pack_single,
      if_pos ((pivotAt_lt hi).trans (by decide)),pow_add,pow_mul,mul_comm]
  rw [lane,he,readSlot_eq,digit_pack (fun _ _ => by split <;> decide) hk]
  split <;> decide

theorem charged_pack (n : ℕ) (x y : ℕ → ℕ)
    (hx : ∀ j < n*23, x j < 16384) (hy : ∀ j < n*23, y j < 512) :
    pack (2^16) (n*23) x +
      Lanes.mux 15 (n*23) (pack (2^16) (n*23) x + mark n) (pack (2^16) (n*23) y) 0 =
    pack (2^16) (n*23) (fun j => if 0 < x j then x j + y j else 0) := by
  have ha : Lanes.fits 15 (n*23) (pack (2^16) (n*23) y) = true :=
    Lanes.fits_pack (fun j hj => (hy j hj).trans (by decide))
  have hz : Lanes.fits 15 (n*23) 0 = true := by
    simpa only [pack_zero] using Lanes.fits_pack (w := 15) (n := n*23)
      (x := fun _ => 0) (fun _ _ => by decide)
  rw [Lanes.mux_eq ha hz,show 15+1=16 by decide,← pack_add]
  apply Signed.pack_congr
  intro j hj
  have hsel : Lanes.selected 15 (pack (2^16) (n*23) x + mark n) j = true ↔ 0 < x j := by
    rw [Lanes.selected_iff,mark_eq,← pack_add,show 15+1=16 by decide,
      digit_pack (fun i hi => by have := hx i hi; omega) hj]
    omega
  rw [if_congr hsel rfl rfl,
    digit_pack (fun i hi => (hy i hi).trans (by decide)) hj]
  split
  · rfl
  · simp only [digit,Nat.zero_div,Nat.zero_mod]
    omega

def withFee (g : ℕ → ℕ → ℕ) (i k : ℕ) :=
  if 0 < g i k then g i k + Echo.fee i k else 0

theorem withFee_lt (hg : g i k < 16384) (hk : k < 23) : withFee g i k < 32768 := by
  have hf := Echo.small i hk
  unfold withFee
  split <;> omega

theorem raised_rows (h : PackedRows f g)
    (hg : ∀ i < 2076168, ∀ k < 23, g i k < 16384) :
    PackedRows (raised f) (withFee g) := by
  constructor
  · exact fun i hi k hk => (withFee_lt (hg i hi k hk) hk).trans (by decide)
  intro s n hn hs
  have he : PackedRows Echo.charges Echo.fee :=
    of_coherent Echo.coherent (fun _ hi _ hk => Echo.lane_eq hi hk)
  unfold raised
  rw [h.flat _ _ hn hs,he.flat _ _ hn hs]
  exact charged_pack n _ _ (fun j hj => hg _ (by omega) _ (by omega))
    (fun j hj => Echo.small _ (by omega))

end
end SquareFreeLists.Bank

