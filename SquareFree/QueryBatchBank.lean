module

public import SquareFree.QueryBatch

@[expose] public section

namespace SquareFreeLists.QueryBatch
open GraphDag GraphDag.Cut Packed

/-- All prefixes arriving in a frame. Each column has one 32-bit slot per
prefix. The pointer for each outgoing arc names a consecutive slice of the
next bucket, in the same row order. -/
structure Bucket where
  f : Frame
  n : ℕ
  src : ℕ
  dst : ℕ
  mask : ℕ
  win : ℕ
  ptr : ℕ

def Bucket.row (b : Bucket) (i : ℕ) : Row :=
  ⟨readSlot 32 i b.src,readSlot 32 i b.dst,readSlot 32 i b.mask,readSlot 32 i b.win⟩

def Bucket.rows (b : Bucket) (j : ℕ) : List Row :=
  (List.range' (128*j) (min 128 (b.n-128*j))).map b.row

structure Level where
  n : ℕ
  get : ℕ → Bucket

def slice (x o n : ℕ) := (x >>> (32*o)) &&& ((1 <<< (32*n))-1)

def spread (n d : ℕ) := d * (((1 <<< (32*n))-1)/4294967295)

def Bucket.ok (b : Bucket) :=
  Lanes.fits 31 b.n b.src && Lanes.fits 31 b.n b.dst && Lanes.fits 31 b.n b.win

def edge (L : Level) (b : Bucket) (p : Prefix) (h : ℕ) :=
  let i := h % 65536
  let o := (h >>> 16) % 65536
  let t := L.get i
  i < L.n && o + b.n ≤ t.n && p.f.same t.f &&
    p.r.src < 2147483648 && p.r.dst < 2147483648 && p.r.win < 2147483648 &&
    p.r.mask < 4294967296 &&
    b.src + spread b.n p.r.src == slice t.src o b.n &&
    b.dst + spread b.n p.r.dst == slice t.dst o b.n &&
    b.win + spread b.n p.r.win == slice t.win o b.n &&
    (b.mask ||| spread b.n p.r.mask) == slice t.mask o b.n

def edges (L : Level) (b : Bucket) : List Prefix → ℕ → Bool
  | [],_ => true
  | p :: ps,h => edge L b p h && edges L b ps (h >>> 32)

def test (L U : Level) (q i : ℕ) :=
  let b := L.get i
  b.ok && edges U b (steps simple width q b.f) b.ptr

def Located (L : Level) (p : Prefix) :=
  ∃ i < L.n, ∃ j < (L.get i).n, (L.get i).f = p.f ∧ (L.get i).row j = p.r

def Covers (L : Level) (k : ℕ) := ∀ p ∈ layer simple width k, Located L p

private theorem read_slice (x o n i : ℕ) (hi : i < n) :
    readSlot 32 i (slice x o n) = readSlot 32 (o+i) x := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [SquareFreeLists.Route.slot_bit,SquareFreeLists.Route.slot_bit,slice,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
  by_cases h : k < 32
  · simp [h,show 32*i+k < 32*n by omega,show 32*o+(32*i+k) = 32*(o+i)+k by omega]
  · simp [h]

private theorem spread_eq (n d : ℕ) :
    spread n d = pack (2^32) n (fun _ => d) := by
  simp only [spread,Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul]
  change d * (((2^32)^n-1)/(2^32-1)) = _
  rw [← Signed.pack_ones (by decide : 1 < (2:ℕ)^32),← Signed.pack_mul]
  simp

private theorem read_plus {x d n i : ℕ} (hx : Lanes.fits 31 n x = true)
    (hd : d < 2147483648) (hi : i < n) :
    readSlot 32 i (x + spread n d) = readSlot 32 i x + d := by
  rw [readSlot_eq,readSlot_eq,spread_eq]
  have h := Lanes.unpack (by decide) (Lanes.fits_lt hx)
  have he : pack (2^32) n (fun j => digit (2^32) j x + d) =
      x + pack (2^32) n (fun _ => d) := by
    rw [pack_add _ _ (fun j => digit (2^32) j x) (fun _ => d),h]
  rw [← he]
  apply digit_pack _ hi
  intro j hj
  have hs : digit (2^32) j x < 2^31 := Lanes.fits_small hx hj
  omega

private theorem read_mask {x d n i : ℕ} (hd : d < 4294967296) (hi : i < n) :
    readSlot 32 i (x ||| spread n d) = readSlot 32 i x ||| d := by
  have he : readSlot 32 i (spread n d) = d := by
    rw [readSlot_eq,spread_eq,digit_pack (B:=2^32) (fun _ _ => hd) hi]
  apply Nat.eq_of_testBit_eq
  intro k
  have hh := congrArg (fun v => Nat.testBit v k) he
  simp only [SquareFreeLists.Route.slot_bit] at hh
  rw [Nat.testBit_or,SquareFreeLists.Route.slot_bit,Nat.testBit_or,
    SquareFreeLists.Route.slot_bit,← hh]
  cases decide (k < 32) <;> simp

private theorem edge_ok {L : Level} {b : Bucket} {p : Prefix} {h j : ℕ}
    (hb : b.ok = true) (he : edge L b p h = true) (hj : j < b.n) :
    Located L ⟨p.f,(b.row j).add p.r⟩ := by
  simp only [edge,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at he
  simp only [Bucket.ok,Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi,ho⟩,hf⟩,hs⟩,hd⟩,hw⟩,hm⟩,es⟩,ed⟩,ew⟩,em⟩ := he
  refine ⟨_,hi,(h >>> 16)%65536+j,by omega,(same_eq hf).symm,?_⟩
  simp only [Bucket.row,Row.add,← read_slice _ _ _ _ hj,← es,← ed,← ew,← em,
    read_plus hb.1.1 hs hj,read_plus hb.1.2 hd hj,read_plus hb.2 hw hj,read_mask hm hj]

private theorem edges_ok {L : Level} {b : Bucket} {p : Prefix} {h j : ℕ} {ps : List Prefix}
    (hb : b.ok = true) (he : edges L b ps h = true) (hp : p ∈ ps) (hj : j < b.n) :
    Located L ⟨p.f,(b.row j).add p.r⟩ := by
  induction ps generalizing h with
  | nil => simp at hp
  | cons t ts ih =>
    rw [edges,Bool.and_eq_true] at he
    rcases List.mem_cons.mp hp with rfl|hm
    · exact edge_ok hb he.1 hj
    · exact ih he.2 hm

def starts (L : Level) : List Prefix → ℕ → Bool
  | [],_ => true
  | p :: ps,i =>
    let b := L.get i
    i < L.n && 0 < b.n && b.f.same p.f &&
    (b.row 0).src == p.r.src && (b.row 0).dst == p.r.dst &&
    (b.row 0).mask == p.r.mask && (b.row 0).win == p.r.win && starts L ps (i+1)

private theorem starts_ok {L : Level} {ps : List Prefix} {p : Prefix} {i : ℕ}
    (ht : starts L ps i = true) (hp : p ∈ ps) : Located L p := by
  induction ps generalizing i with
  | nil => simp at hp
  | cons t ts ih =>
    simp only [starts,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
    rcases List.mem_cons.mp hp with rfl|hm
    · obtain ⟨⟨⟨⟨⟨⟨⟨hi,hn⟩,hf⟩,hs⟩,hd⟩,hm⟩,hw⟩,_⟩ := ht
      refine ⟨_,hi,0,hn,same_eq hf,?_⟩
      have aux (x y : Row) (h₁ : x.src = y.src) (h₂ : x.dst = y.dst)
          (h₃ : x.mask = y.mask) (h₄ : x.win = y.win) : x = y := by
        cases x; cases y; rw [Row.mk.injEq]; exact ⟨h₁,h₂,h₃,h₄⟩
      exact aux _ _ hs hd hm hw
    · exact ih ht.2 hm

theorem initial {L : Level} (h : starts L (init simple width) 0 = true) : Covers L 0 :=
  fun _ hp => starts_ok h hp

def Tests (L U : Level) (q a n : ℕ) :=
  ∀ i, a ≤ i → i < a+n → test L U q i = true

theorem Tests.prove {L U : Level} {q a n : ℕ}
    (h : (List.range' a n).all (test L U q) = true) : Tests L U q a n := by
  intro i hi hj
  exact List.all_eq_true.mp h i (List.mem_range'.mpr ⟨i-a,by omega,by omega⟩)

theorem Tests.join {L U : Level} {q a m n : ℕ}
    (h : Tests L U q a m) (g : Tests L U q (a+m) n) : Tests L U q a (m+n) := by
  intro i hi hj
  by_cases hk : i < a+m
  · exact h i hi hk
  · exact g i (by omega) (by omega)

theorem promote {L U : Level} {k : ℕ} (h : Covers L k)
    (ht : Tests L U (k+2) 0 L.n) : Covers U (k+1) := by
  intro p hp
  obtain ⟨x,hx,htx⟩ := List.mem_flatMap.mp hp
  obtain ⟨t,ht',rfl⟩ := List.mem_map.mp htx
  obtain ⟨i,hi,j,hj,hf,hr⟩ := h x hx
  have hs := ht i (by omega) (by omega)
  simp only [test,Bool.and_eq_true] at hs
  rw [← hf] at ht'
  rw [← hr]
  exact edges_ok hs.1 hs.2 ht' hj

def Passed (S : Bank.Store) (L : Level) (q : ℕ) : Prop :=
  ∀ i < L.n, ∀ j < ((L.get i).n+127)/128,
    (queries simple width q (L.get i).f).all
      (SquareFreeLists.Route.check S (L.get i).f.choice ((L.get i).rows j)) = true

theorem checked {S : Bank.Store} {L : Level} {q : ℕ}
    (hc : Covers L (q-2)) (hp : Passed S L q) : Covered S simple width q := by
  intro p hm
  obtain ⟨i,hi,j,hj,hf,hr⟩ := hc p hm
  have h := hp i hi (j/128) (by omega)
  rw [hf] at h
  refine ⟨_,?_,?_,h⟩
  · simp [Bucket.rows]
  · exact List.mem_map.mpr ⟨j,List.mem_range'.mpr
      ⟨j%128,by omega,by omega⟩,hr⟩

def unitB (h src dst mask win ptr _i : ℕ) : Bucket :=
  ⟨⟨h%4096,(h >>> 12)%4096,(h >>> 24)%4,(h >>> 26)%8,(h >>> 29)%16,h.testBit 33⟩,
    h >>> 34,src,dst,mask,win,ptr⟩

def forkB (k : ℕ) (l r : ℕ → Bucket) (i : ℕ) := if i < k then l i else r i
end SquareFreeLists.QueryBatch
