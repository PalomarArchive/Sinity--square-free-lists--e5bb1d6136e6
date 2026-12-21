module

public import SquareFree.Blocks
public import SquareFree.Cut
public import SquareFree.DAGProof

@[expose] public section

namespace SquareFreeLists.Route
open Packed

variable {n w i j k a p b d r c x y : ℕ}

/-- Repeat a bit pattern by doubling. -/
def tile : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | k+1, pitch, a => tile k (pitch+pitch) (a ||| (a <<< pitch))

theorem double_bit (h : ∀ i, a.testBit i = true → i < p) :
    (a ||| (a <<< p)).testBit i = true ↔ i < p+p ∧ a.testBit (i%p) = true := by
  simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq]
  by_cases hi : i < p
  · rw [Nat.mod_eq_of_lt hi]
    simp [show i < p+p by omega,show ¬i ≥ p by omega]
  · by_cases he : i < p+p
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (show i-p < p by omega)]
      simp [he,show i ≥ p by omega,mt (h i) hi]
    · have hn : ¬a.testBit (i-p) = true := mt (h _) (by omega)
      simp [he,hn,mt (h i) hi]

theorem bit_tile (h : ∀ i, a.testBit i = true → i < p) :
    (tile k p a).testBit i = true ↔ i < p * 2^k ∧ a.testBit (i%p) = true := by
  induction k generalizing p a with
  | zero =>
    rw [tile,pow_zero,Nat.mul_one]
    exact ⟨fun e => ⟨h _ e,by rwa [Nat.mod_eq_of_lt (h _ e)]⟩,
      fun ⟨hi,he⟩ => by rwa [Nat.mod_eq_of_lt hi] at he⟩
  | succ k ih =>
    rw [tile,ih (fun _ e => ((double_bit h).mp e).1),double_bit h,
      Nat.mod_mod_of_dvd _ (show p ∣ p+p from ⟨2,by omega⟩),
      show (p+p)*2^k = p*2^(k+1) by ring]
    by_cases hp : p = 0
    · simp [hp]
    · simp [Nat.mod_lt i (show 0 < p+p by omega)]

def stripe (w n d : ℕ) :=
  let p := w <<< d
  tile (n-d-1) (p+p) (((1 <<< p)-1) <<< p)

theorem stripe_bit (hd : d < n) (hi : i < 2^n) (hb : b < w) :
    (stripe w n d).testBit (i*w+b) = i.testBit d := by
  let t := w*2^d
  have hw : 0 < w := by omega
  have ht : 0 < t := Nat.mul_pos hw (Nat.pow_pos (by decide))
  have hb' : ∀ j, ((2^t-1) <<< t).testBit j = true ↔ t ≤ j ∧ j < t+t := by
    intro j
    simp only [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
      decide_eq_true_eq]
    omega
  have e : stripe w n d = tile (n-d-1) (t+t) ((2^t-1) <<< t) := by
    simp [stripe,t,Nat.shiftLeft_eq]
  have eu : i*w+b < (t+t) * 2^(n-d-1) := by
    have et : (t+t) * 2^(n-d-1) = 2^n * w := by
      rw [show t+t = w*2^(d+1) by dsimp [t]; ring,Nat.mul_assoc,← pow_add,
        show d+1+(n-d-1) = n by omega,Nat.mul_comm]
    rw [et]
    have := Nat.mul_le_mul_right w (show i+1 ≤ 2^n by omega)
    rw [Nat.succ_mul] at this
    omega
  have em := Nat.mod_lt (i*w+b) (show 0 < t+t by omega)
  rw [e,Bool.eq_iff_iff,bit_tile (fun j h => ((hb' j).mp h).2),hb',Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq,and_iff_right eu,and_iff_left em]
  have ed : (i*w+b) % (t+t) / t = i / 2^d % 2 := by
    rw [show t+t = t*2 by omega,Nat.mod_mul_right_div_self]
    unfold t
    rw [← Nat.div_div_eq_div_mul,Nat.add_comm,Nat.mul_comm i,
      Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt hb,zero_add]
  rw [← ed]
  have el := (Nat.div_lt_iff_lt_mul ht).mpr (show (i*w+b)%(t+t) < 2*t by omega)
  have eh : 1 ≤ (i*w+b)%(t+t)/t ↔ 1*t ≤ (i*w+b)%(t+t) := Nat.le_div_iff_mul_le ht
  rw [Nat.one_mul] at eh
  omega

def swap (w k d x : ℕ) :=
  let jump := ((1 <<< k)-1)*(w <<< d)
  let cols := stripe w (k+k) d
  let rows := stripe w (k+k) (k+d)
  let active := cols ^^^ rows
  x ^^^ (((x ^^^ (x >>> jump)) &&& cols) &&& active) ^^^
    (((x ^^^ (x <<< jump)) &&& rows) &&& active)

def mix (x y d : ℕ) := x - x % 2^d + y % 2^d

theorem mix_low (x y d : ℕ) :
    mix x y d / 2^d = x / 2^d := by
  have he := Nat.mod_add_div x (2^d)
  have hp := Nat.pow_pos (a:=2) (n:=d) (by decide)
  rw [mix,show x-x%2^d = 2^d*(x / 2^d) by omega,Nat.add_comm,
    Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (Nat.mod_lt _ hp),Nat.zero_add]

theorem mix_bound (hx : x < 2^k) (hd : d ≤ k) : mix x y d < 2^k := by
  have hp := Nat.pow_pos (a:=2) (n:=d) (by decide)
  have he : 2^k = 2^(k-d) * 2^d := by rw [←pow_add,Nat.sub_add_cancel hd]
  rw [he,←Nat.div_lt_iff_lt_mul hp,mix_low,Nat.div_lt_iff_lt_mul hp,←he]
  exact hx

theorem mix_step (x y d : ℕ) :
    mix x y (d+1) + (if x.testBit d then 2^d else 0) =
    mix x y d + (if y.testBit d then 2^d else 0) := by
  have u := Nat.mod_le x (2^(d+1))
  have v := Nat.mod_le x (2^d)
  have ex := Nat.mod_lt (x/2^d) (show 0 < 2 by decide)
  have ey := Nat.mod_lt (y/2^d) (show 0 < 2 by decide)
  rw [Nat.mod_pow_succ] at u
  simp only [mix,Nat.mod_pow_succ,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  rcases (show x/2^d%2=0 ∨ x/2^d%2=1 by omega) with e|e <;>
    rcases (show y/2^d%2=0 ∨ y/2^d%2=1 by omega) with f|f <;>
    simp [e,f] at * <;> omega

def pos (w k r c b : ℕ) := (r*2^k+c)*w+b

theorem swap_bit (hr : r < 2^k) (hc : c < 2^k) (hb : b < w) (hd : d < k) :
    (swap w k d x).testBit (pos w k (mix r c d) (mix c r d) b) =
    x.testBit (pos w k (mix r c (d+1)) (mix c r (d+1)) b) := by
  let i := mix r c d * 2^k + mix c r d
  have hr' := mix_bound (y:=c) hr hd.le
  have hc' := mix_bound (y:=r) hc hd.le
  have hi : i < 2^(k+k) := by
    rw [pow_add]
    have := Nat.mul_le_mul_right (2^k) (show mix r c d + 1 ≤ 2^k by omega)
    rw [Nat.succ_mul] at this
    unfold i
    omega
  have ec : i.testBit d = c.testBit d := by
    have em : i % 2^k = mix c r d := by
      unfold i
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc']
    have et := Nat.testBit_mod_two_pow i k d
    rw [em,decide_eq_true hd,Bool.true_and] at et
    rw [← et,Nat.testBit_eq_decide_div_mod_eq,mix_low,Nat.testBit_eq_decide_div_mod_eq]
  have er : i.testBit (k+d) = r.testBit d := by
    rw [← Nat.testBit_shiftRight,Nat.shiftRight_eq_div_pow]
    unfold i
    rw [Nat.add_comm,Nat.mul_comm (mix r c d),Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt hc',Nat.zero_add,Nat.testBit_eq_decide_div_mod_eq,mix_low,
      Nat.testBit_eq_decide_div_mod_eq]
  let j := ((1 <<< k)-1)*(w <<< d)
  have hj : j + w * 2^d = 2^k * (w * 2^d) := by
    have hp : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
    simp only [j,Nat.shiftLeft_eq,Nat.one_mul]
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hp]
  have hm := mix_step r c d
  have hn := mix_step c r d
  change (swap w k d x).testBit (i*w+b) = _
  simp only [swap,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft,stripe_bit (show d < k+k by omega) hi hb,
    stripe_bit (show k+d < k+k by omega) hi hb,ec,er]
  cases h1 : r.testBit d <;> cases h2 : c.testBit d <;>
    simp only [h1,h2,Bool.false_eq_true,if_false,if_true] at hm hn
  · simp only [Nat.add_zero] at hm hn; rw [hm,hn]; simp [i,pos]
  · have he : j+(i*w+b) = pos w k (mix r c (d+1)) (mix c r (d+1)) b := by
      simp only [Nat.add_zero] at hm hn
      rw [pos, hm]
      unfold i
      rw [← hn]
      ring_nf at hj ⊢
      omega
    rw [←he]; simp [j]
  · have he : i*w+b = j+pos w k (mix r c (d+1)) (mix c r (d+1)) b := by
      simp only [Nat.add_zero] at hm hn
      unfold i
      rw [pos, hn,←hm]
      ring_nf at hj ⊢
      omega
    rw [he]
    simp [j]
  · have h₁ := Nat.add_right_cancel hm
    have h₂ := Nat.add_right_cancel hn
    rw [h₁,h₂]; simp [i,pos]

/-- In stage d exchange the d-th row and column index bits. The coordinates
move by a constant displacement, so all exchanges fit in two shifts. -/
def pass (w k x : ℕ) : ℕ → ℕ
  | 0 => x
  | d+1 => pass w k (swap w k d x) d

def transpose (w k x : ℕ) := pass w k x k

theorem pass_bit (hr : r < 2^k) (hc : c < 2^k) (hb : b < w) (hd : d ≤ k) :
    (pass w k x d).testBit (pos w k r c b) =
    x.testBit (pos w k (mix r c d) (mix c r d) b) := by
  induction d generalizing x with
  | zero => simp [pass,mix,Nat.mod_one]
  | succ d ih =>
    rw [pass,ih (by omega),swap_bit hr hc hb hd]

theorem transpose_bit (hr : r < 2^k) (hc : c < 2^k) (hb : b < w) :
    (transpose w k x).testBit (pos w k r c b) =
    x.testBit (pos w k c r b) := by
  simpa [transpose,mix,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hc] using
    pass_bit (x:=x) hr hc hb (Nat.le_refl k)

theorem slot_bit (w i x b : ℕ) :
    (readSlot w i x).testBit b = (x.testBit (w*i+b) && decide (b < w)) := by
  simp [readSlot,Nat.testBit_shiftRight,Nat.shiftLeft_eq,
    Bool.and_comm]

theorem transpose_read (w x : ℕ) (hr : r < 2^k) (hc : c < 2^k) :
    readSlot w (r*2^k+c) (transpose w k x) = readSlot w (c*2^k+r) x := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [slot_bit,slot_bit]
  by_cases hb : b < w
  · simpa [pos,hb,Nat.mul_comm w] using transpose_bit (x:=x) hr hc hb
  · simp [hb]

end SquareFreeLists.Route
namespace SquareFreeLists.Route
open Bank

def demand (S : Store) (r i mask : ℕ) :=
  if r = 3 then
    let high := row S.demandHigh i
    Pivot.clear 1 (if Pivot.hit mask high then row S.demandLow i else high)
  else if r = 1 then row S.demandOld1 i else row S.demandOld2 i

def credit (S : Store) (r i win : ℕ) (ok mixed : Bool) :=
  if ok then
    if mixed then
      if r = 3 then row S.creditFresh i else row S.creditOld i
    else S.creditPure win
  else 0

end SquareFreeLists.Route
namespace SquareFreeLists.Route
open Packed Bank GraphDag.Cut

variable {s n w k i j b x : ℕ}

/-- Read a cell of a block whose rows each contain n cells. -/
theorem read_nested (hj : j < n) :
    readSlot w j (readSlot (w*n) i x) = readSlot w (i*n+j) x := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [slot_bit,slot_bit,slot_bit]
  by_cases hb : b < w
  · have h : w*j+b < w*n := by
      have := Nat.mul_le_mul_left w hj
      rw [Nat.mul_succ] at this
      omega
    rw [show w*n*i+(w*j+b) = w*(i*n+j)+b by ring]
    simp [h,hb]
  · simp [hb]

def assemble (pitch : ℕ) (f : Row → ℕ) : List Row → ℕ
  | [] => 0
  | z::zs => (f z &&& ((1 <<< pitch)-1)) ||| (assemble pitch f zs <<< pitch)

theorem assemble_bit {zs : List Row} {f : Row → ℕ} (hi : i < zs.length) (hb : b < w) :
    (assemble w f zs).testBit (w*i+b) = (f zs[i]).testBit b := by
  induction zs generalizing i with
  | nil => simp at hi
  | cons z zs ih =>
    rw [assemble,Nat.testBit_or,show 1 <<< w = 2^w by simp [Nat.shiftLeft_eq],
      Nat.and_two_pow_sub_one_eq_mod,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [hb,not_le.mpr hb]
    | succ i =>
      have he : w ≤ w*(i+1)+b := by rw [Nat.mul_succ]; omega
      simp [Nat.not_lt.mpr he,he,show w*(i+1)+b-w=w*i+b by rw [Nat.mul_succ]; omega,
        ih (show i < zs.length by simpa using hi)]

theorem read_assemble {zs : List Row} {f : Row → ℕ} (hi : i < zs.length) :
    readSlot w i (assemble w f zs) = readSlot w 0 (f zs[i]) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [slot_bit,slot_bit]
  by_cases hb : b < w
  · simp [assemble_bit hi hb]
  · simp [hb]

/-- Make the same closed expression for all lookups in a tile. -/
def cache : ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, f, i => f i
  | k+1, f, i =>
    if i = 0 then f 0 else if i%2 = 0 then cache k (fun j => f (j*2)) (i/2)
    else cache k (fun j => f (j*2+1)) (i/2)

theorem cache_eq (k : ℕ) (f : ℕ → ℕ) (i : ℕ) : cache k f i = f i := by
  induction k generalizing f i with
  | zero => rfl
  | succ k ih =>
    rw [cache]; split
    · subst i; rfl
    · split <;> rw [ih] <;> congr 1 <;> omega

def logSize (n : ℕ) :=
  if n ≤ 4 then 2 else if n ≤ 8 then 3 else if n ≤ 16 then 4 else
  if n ≤ 32 then 5 else if n ≤ 64 then 6 else 7

def size (zs : List Row) := 2^(logSize zs.length)

theorem size_bound {zs : List Row} (h : zs.length ≤ 128) :
    zs.length ≤ size zs ∧ size zs ≤ 128 := by
  unfold size logSize
  split_ifs <;> omega

def matrix (zs : List Row) (f : Row → ℕ → ℕ → ℕ) (t : ℕ) :=
  transpose 368 (logSize zs.length)
    (assemble (368*size zs) (fun z => f z (t*size zs) (size zs)) zs)

def column (zs : List Row) (f : Row → ℕ → ℕ → ℕ) (j : ℕ) :=
  readSlot (368*size zs) (j % size zs) (cache 12 (matrix zs f) (j / size zs))

theorem read_column {zs : List Row} (f : Row → ℕ → ℕ → ℕ)
    (hl : zs.length ≤ 128) (hi : i < zs.length) (j : ℕ) :
    readSlot 368 i (column zs f j) =
      readSlot 368 (j % size zs) (f zs[i] (j / size zs * size zs) (size zs)) := by
  have hu := hi.trans_le (size_bound hl).1
  have hj := Nat.mod_lt j (show 0 < size zs by omega)
  erw [column,cache_eq,read_nested hu,matrix,transpose_read 368 _ hj hu,← read_nested hj,
    read_assemble hi,read_nested hj]
  simp


def count (start len : ℕ) := min len (2076168-start)
def fetch (f : Reader) (start len : ℕ) := f start (count start len)

theorem fetch_fits {f : Reader} (hf : Coherent f) (hs : ∀ i < 2076168, row f i < 2^367)
    (he : s ≤ 2076168) (hn : n ≤ 128) :
    Lanes.fits 367 (count s n) (fetch f s n) = true := by
  have hc := hf s (count s n) (by unfold count; omega) (by unfold count; omega)
  apply Pivot.fits_of
  · simpa [Nat.shiftLeft_eq,fetch] using hc.1
  intro t ht
  rw [fetch,hc.2 _ ht]
  exact hs _ (by unfold count at ht; omega)

def blockStart (zs : List Row) (j : ℕ) := j / size zs * size zs

theorem offset_eq (zs : List Row) (j : ℕ) :
    blockStart zs j + j%size zs = j := by
  rw [blockStart,Nat.mul_comm,Nat.div_add_mod]

theorem valid_offset {zs : List Row} (_hl : zs.length ≤ 128) (hs : s+j < 2076168) :
    j % size zs < count (s+blockStart zs j) (size zs) := by
  have hp : 0 < size zs := Nat.pow_pos (by decide)
  have := offset_eq zs j
  unfold count
  exact lt_min (Nat.mod_lt _ hp) (by omega)

theorem read_fetch {f : Reader} (hf : Coherent f) {zs : List Row} (hl : zs.length ≤ 128)
    (hs : s+j < 2076168) :
    readSlot 368 (j%size zs) (fetch f (s+blockStart zs j) (size zs)) = row f (s+j) := by
  have he := offset_eq zs j
  have := (size_bound hl).2
  rw [fetch,(hf _ _ (by unfold count; omega) (by unfold count; omega)).2 _ (valid_offset hl hs),
    Nat.add_assoc,he]

def source (f : Reader) (z : Row) (base n : ℕ) := fetch f (z.src+base) n
def dest (f : Reader) (z : Row) (base n : ℕ) := fetch f (z.dst+base) n

def marked (S : Store) (z : Row) (base n : ℕ) :=
  Pivot.mux (count (z.src+base) n) z.mask (source S.demandLow z base n)
    (source S.demandHigh z base n)

def left (S : Store) (r : ℕ) (zs : List Row) (q : Query) :=
  if r = 3 then
    let low := column zs (source S.demandLow) q.r.src
    let high := column zs (marked S) q.r.src
    Pivot.clear (size zs) (Pivot.mux (size zs) q.r.mask low high)
  else column zs (source (if r = 1 then S.demandOld1 else S.demandOld2)) q.r.src

def right (S : Store) (r : ℕ) (zs : List Row) (q : Query) :=
  if q.ok then
    if q.mixed then column zs (dest (if r = 3 then S.creditFresh else S.creditOld)) q.r.dst
    else assemble 368 (fun z => S.creditPure (z.win+q.r.win)) zs
  else 0

def ready (S : Store) (r : ℕ) (zs : List Row) (q : Query) :=
  if r = 3 then
    Lanes.fits 367 (size zs) (column zs (source S.demandLow) q.r.src) &&
    Lanes.fits 367 (size zs) (column zs (marked S) q.r.src)
  else true

def check (S : Store) (r : ℕ) (zs : List Row) (q : Query) :=
  ready S r zs q && Lanes.check 15 (23 * size zs) (left S r zs q) (right S r zs q)

variable {S : Store} {zs : List Row} {r : ℕ} {q : Query}

theorem read_source {f : Reader} (hf : Coherent f) (hl : zs.length ≤ 128)
    (hi : i < zs.length) (hs : zs[i].src+j < 2076168) :
    readSlot 368 i (column zs (source f) j) = row f (zs[i].src+j) := by
  rw [read_column _ hl hi]
  exact read_fetch hf hl hs

theorem read_marked (hv : Valid S) (hl : zs.length ≤ 128) (hi : i < zs.length)
    (hs : zs[i].src+j < 2076168) :
    readSlot 368 i (column zs (marked S) j) =
      if Pivot.hit zs[i].mask (row S.demandHigh (zs[i].src+j))
      then row S.demandLow (zs[i].src+j) else row S.demandHigh (zs[i].src+j) := by
  have he := offset_eq zs j
  have ht := (size_bound hl).2
  have hb : zs[i].src + blockStart zs j ≤ 2076168 := by omega
  have h₁ := fetch_fits hv.low hv.lowSmall hb ht
  have h₂ := fetch_fits hv.high hv.highSmall hb ht
  rw [read_column _ hl hi,marked,source,source]
  erw [Pivot.read_mux _ h₁ h₂ (valid_offset hl hs),read_fetch hv.low hl hs,read_fetch hv.high hl hs]

theorem hit_or (x y v : ℕ) : Pivot.hit (x ||| y) v = (Pivot.hit x v || Pivot.hit y v) := by
  rw [Bool.eq_iff_iff,Bool.or_eq_true]
  simp only [Pivot.hit_iff,Nat.testBit_or,Bool.or_eq_true]
  constructor
  · rintro ⟨p,hp,h|h,hv⟩
    · exact .inl ⟨p,hp,h,hv⟩
    · exact .inr ⟨p,hp,h,hv⟩
  · rintro (⟨p,hp,h,hv⟩|⟨p,hp,h,hv⟩)
    · exact ⟨p,hp,.inl h,hv⟩
    · exact ⟨p,hp,.inr h,hv⟩

theorem read_left (hv : Valid S) (hl : zs.length ≤ 128) (h : ready S r zs q = true)
    (hi : i < zs.length) (hs : zs[i].src+q.r.src < 2076168) :
    readSlot 368 i (left S r zs q) =
      demand S r (zs[i].src+q.r.src) (zs[i].mask ||| q.r.mask) := by
  by_cases hr : r = 3
  · have hu := hi.trans_le (size_bound hl).1
    simp only [ready,hr,if_true,Bool.and_eq_true] at h
    simp only [left,demand,hr,if_true,Pivot.read_clear hu,Pivot.read_mux _ h.1 h.2 hu,
      read_marked hv hl hi hs,read_source hv.low hl hi hs,hit_or]
    cases Pivot.hit zs[i].mask (row S.demandHigh (zs[i].src+q.r.src)) <;> simp
  · simp only [left,demand,if_neg hr]
    split
    · exact read_source hv.one hl hi hs
    · exact read_source hv.two hl hi hs

theorem read_right (hv : Valid S) (hl : zs.length ≤ 128)
    (hi : i < zs.length) (ht : q.ok = true → q.mixed = true → zs[i].dst+q.r.dst < 2076168)
    (k : ℕ) (hk : k < 23) :
    lane (readSlot 368 i (right S r zs q)) k =
      lane (credit S r (zs[i].dst+q.r.dst) (zs[i].win+q.r.win) q.ok q.mixed) k := by
  simp only [right,credit,lane]
  split
  next he =>
    split
    next hm =>
      rw [read_column _ hl hi]
      split
      · exact congrArg (readSlot 16 k) (read_fetch hv.fresh hl (ht he hm))
      · exact congrArg (readSlot 16 k) (read_fetch hv.old hl (ht he hm))
    · rw [read_assemble hi]
      erw [read_nested (w:=16) hk]
      simp
  · simp [readSlot]

theorem check_sound {rows : List Row} (hv : Valid S) (hl : rows.length ≤ 128)
    (h : check S r rows q = true) {z : Row} (hz : z ∈ rows)
    (hs : z.src+q.r.src < 2076168)
    (ht : q.ok = true → q.mixed = true → z.dst+q.r.dst < 2076168)
    (k : ℕ) (hk : k < 23) :
    lane (demand S r (z.src+q.r.src) (z.mask ||| q.r.mask)) k ≤
      lane (credit S r (z.dst+q.r.dst) (z.win+q.r.win) q.ok q.mixed) k := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
  simp only [check,Bool.and_eq_true] at h
  rw [← read_left hv hl h.1 hi hs,← read_right hv hl hi ht k hk,lane,lane]
  erw [read_nested (w:=16) hk,read_nested (w:=16) hk]
  exact Lanes.read_le h.2 (by have := (size_bound hl).1; omega)

end SquareFreeLists.Route
namespace SquareFreeLists.QueryBatch
open GraphDag GraphDag.Cut

structure Group where
  f : Frame
  rows : List Row

/-- Sorting only improves batching. Even a collision cannot merge two
different frames since the actual merge compares all six fields. -/
def key (f : Frame) : ℕ :=
  ((((f.src * 4096 + f.dst) * 4 + f.choice) * 8 + f.incoming) * 16 +
    f.remaining) * 2 + f.saw.toNat

def gather : List Prefix → List Group
  | [] => []
  | p :: ps =>
    match gather ps with
    | [] => [⟨p.f,[p.r]⟩]
    | g :: gs =>
      if p.f.same g.f then ⟨g.f,p.r :: g.rows⟩ :: gs
      else ⟨p.f,[p.r]⟩ :: g :: gs

/-- Structural radix splitting keeps the sort reducible in the kernel.
A uniform bucket is returned immediately and needs no further passes. -/
def order : ℕ → List Prefix → List Prefix
  | 0, ps => ps
  | n+1, ps =>
    match ps with
    | [] => []
    | p :: tail =>
      if tail.all (fun t => t.f.same p.f) then ps else
        let pair := ps.partition (fun z => (key z.f).testBit n)
        order n pair.2 ++ order n pair.1

private theorem order_mem {p : Prefix} {ps : List Prefix} (hp : p ∈ ps) (n : ℕ) :
    p ∈ order n ps := by
  induction n generalizing ps with
  | zero => exact hp
  | succ n ih =>
    cases ps with
    | nil => simp at hp
    | cons a tail =>
      rw [order]
      dsimp only
      split
      · exact hp
      · apply List.mem_append.mpr
        rcases (List.mem_partition (p := fun z => (key z.f).testBit n)).mp hp with h|h
        · exact Or.inr (ih h)
        · exact Or.inl (ih h)

def groups (ps : List Prefix) : List Group :=
  gather (order 36 ps)

private theorem gather_mem {p : Prefix} {ps : List Prefix} (hp : p ∈ ps) :
    ∃ g ∈ gather ps, g.f = p.f ∧ p.r ∈ g.rows := by
  induction ps with
  | nil => simp at hp
  | cons a l ih =>
    rw [gather]
    rcases List.mem_cons.mp hp with he|hp
    · subst a
      cases h : gather l with
      | nil => exact ⟨_,List.mem_cons_self,rfl,List.mem_cons_self⟩
      | cons g gs =>
        dsimp only
        split
        · rename_i hh
          exact ⟨_,List.mem_cons_self,(same_eq hh).symm,List.mem_cons_self⟩
        · exact ⟨_,List.mem_cons_self,rfl,List.mem_cons_self⟩
    · obtain ⟨g,hg,he,hr⟩ := ih hp
      cases h : gather l with
      | nil => simp [h] at hg
      | cons t ts =>
        rw [h] at hg
        dsimp only
        split
        · rcases List.mem_cons.mp hg with rfl|h'
          · exact ⟨_,List.mem_cons_self,he,List.mem_cons_of_mem _ hr⟩
          · exact ⟨_,List.mem_cons_of_mem _ h',he,hr⟩
        · exact ⟨_,List.mem_cons_of_mem _ hg,he,hr⟩

theorem groups_mem {p : Prefix} {ps : List Prefix} (hp : p ∈ ps) :
    ∃ g ∈ groups ps, g.f = p.f ∧ p.r ∈ g.rows :=
  gather_mem (order_mem hp 36)

def chunks (rs : List Row) : List (List Row) :=
  (List.range ((rs.length+127)/128)).map fun i => (rs.drop (128*i)).take 128

theorem chunk_small {rs l : List Row} (hl : l ∈ chunks rs) : l.length ≤ 128 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  simp

theorem chunk_mem {rs : List Row} {z : Row} (hz : z ∈ rs) :
    ∃ l ∈ chunks rs, z ∈ l := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
  refine ⟨_, List.mem_map.mpr ⟨i/128,List.mem_range.mpr (by omega),rfl⟩,?_⟩
  refine List.mem_iff_getElem.mpr ⟨i%128,?_,?_⟩
  · simp only [List.length_take,List.length_drop]; omega
  · rw [List.getElem_take,List.getElem_drop]
    congr 1
    omega

/-- Keep all suffix checks on a given chunk together so they share the
same prefix data, including their 128-row block reads. -/
def batch (S : Bank.Store) (D : Dag) (w : ℕ → ℕ) (q : ℕ) (g : Group) :=
  (chunks g.rows).all fun l => (queries D w q g.f).all (SquareFreeLists.Route.check S g.f.choice l)

def all (S : Bank.Store) (D : Dag) (w : ℕ → ℕ) (q : ℕ) :=
  (groups (layer D w (q-2))).all (batch S D w q)

variable {S : Bank.Store} {D : Dag} {w : ℕ → ℕ} {q : ℕ}

/-- A prefix may be placed in any checked chunk of at most 128 rows of
the same frame. Membership need not be unique. -/
def Covered (S : Bank.Store) (D : Dag) (w : ℕ → ℕ) (q : ℕ) : Prop :=
  ∀ p ∈ layer D w (q-2), ∃ l : List Row, l.length ≤ 128 ∧ p.r ∈ l ∧
    (queries D w q p.f).all (SquareFreeLists.Route.check S p.f.choice l) = true

theorem covered_of_all (hc : all S D w q = true) : Covered S D w q := by
  intro p hp
  obtain ⟨g,hg,hf,hr⟩ := groups_mem hp
  obtain ⟨l,hl,hz⟩ := chunk_mem hr
  have ha := List.all_eq_true.mp (List.all_eq_true.mp hc g hg) l hl
  rw [hf] at ha
  exact ⟨l,chunk_small hl,hz,ha⟩

theorem query_le (hv : Bank.Valid S) (hc : Covered S D w q)
    {p : Prefix} (hp : p ∈ layer D w (q-2))
    {u : Query} (hu : u ∈ queries D w q p.f)
    (hs : p.r.src+u.r.src < 2076168)
    (ht : u.ok = true → u.mixed = true → p.r.dst+u.r.dst < 2076168)
    (k : ℕ) (hk : k < 23) :
    Bank.lane (SquareFreeLists.Route.demand S p.f.choice (p.r.src+u.r.src)
      (p.r.mask ||| u.r.mask)) k ≤
    Bank.lane (SquareFreeLists.Route.credit S p.f.choice (p.r.dst+u.r.dst)
      (p.r.win+u.r.win) u.ok u.mixed) k := by
  obtain ⟨l,hl,hz,ha⟩ := hc p hp
  exact SquareFreeLists.Route.check_sound hv hl (List.all_eq_true.mp ha u hu)
    hz hs ht k hk

open Graph
open scoped Classical

/-- Pure transitions use their packed window only. The destination offset
is used, and therefore needs a bound, only for accepted mixed transitions. -/
theorem sound_covered (hv : Bank.Valid S) (hq : 2 ≤ q) (hl : q ≤ 13)
    (hc : Covered S simple width q) {s : State 13} {a : Action}
    (hs : simple.contains s) (ha : Allowed s a) (k : ℕ) (hk : k < 23) :
    Bank.lane (SquareFreeLists.Route.demand S a.1 (gid s).val (MaskExec.bits 13 (marked s a))) k ≤
    Bank.lane (SquareFreeLists.Route.credit S a.1 (gid (go s a)).val
      (Packed.pack 4 13 (GraphExec.extend (go s a).win))
      (decide (Mask.Accepted s.ov a.2)) (decide (depth (go s a) < 13))) k := by
  obtain ⟨p,hp,u,hu,hr⟩ := Cut.route width hs (loose ha) hq hl
  have he := hr.src.trans (gid_correct hs).1.symm
  have hd (ho : u.ok = true) (hm : u.mixed = true) :
      p.r.dst + u.r.dst = (gid (go s a)).val := by
    have h := hr.ok.mp ho
    have ht := GraphDag.next simple_verified hs (loose ha) h ((hr.mixed h).mp hm)
    exact (hr.dst h).trans (gid_correct ht).1.symm
  have h := query_le hv hc hp hu (he.trans_lt (gid s).isLt)
    (fun ho hm => (hd ho hm).trans_lt (gid (go s a)).isLt) k hk
  rw [hr.choice,he,hr.mask] at h
  by_cases ho : u.ok = true
  · have hac := hr.ok.mp ho
    rw [hr.win hac] at h
    by_cases hm : u.mixed = true
    · rw [hd ho hm] at h
      simpa only [ho,hm,decide_eq_true hac,decide_eq_true ((hr.mixed hac).mp hm)] using h
    · have hn := mt (hr.mixed hac).mpr hm
      simpa only [SquareFreeLists.Route.credit,ho,hm,if_true,if_false,decide_eq_true hac,
        decide_eq_false hn,Bool.false_eq_true] using h
  · have hn := mt hr.ok.mpr ho
    simpa only [SquareFreeLists.Route.credit,ho,if_false,decide_eq_false hn,
      Bool.false_eq_true] using h

theorem sound (hv : Bank.Valid S) (hq : 2 ≤ q) (hl : q ≤ 13)
    (hc : all S simple width q = true) {s : State 13} {a : Action}
    (hs : simple.contains s) (ha : Allowed s a) (k : ℕ) (hk : k < 23) :
    Bank.lane (SquareFreeLists.Route.demand S a.1 (gid s).val (MaskExec.bits 13 (marked s a))) k ≤
    Bank.lane (SquareFreeLists.Route.credit S a.1 (gid (go s a)).val
      (Packed.pack 4 13 (GraphExec.extend (go s a).win))
      (decide (Mask.Accepted s.ov a.2)) (decide (depth (go s a) < 13))) k :=
  sound_covered hv hq hl (covered_of_all hc) hs ha k hk

end SquareFreeLists.QueryBatch
