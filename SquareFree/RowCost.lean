module

public import SquareFree.Reader
public import SquareFree.DAG

@[expose] public section

namespace SquareFreeLists.RowCost
open Graph GraphDag PriceCode Bank Packed

/-- The next DAG digit is q. Shape 0 means undecided, 9 means no initial
price. For a live shape, add stores the cost of the closed blocks. -/
structure Scan where
  q : ℕ
  n : ℕ
  c : ℕ
  a : ℕ
  y : List ℕ
  add : ℕ
  deriving DecidableEq

def start : Scan := ⟨1,0,0,0,[],0⟩

def advance (F : Tariff) (t : Scan) (d : ℕ) : Scan :=
  let x := rankOf d
  if t.c = 0 then
    if t.q = 1 then ⟨2,d,0,0,[],0⟩ else
    if t.q = 2 then ⟨3,t.n,if x = 0 then 9 else 0,0,[],0⟩ else
    if t.q = 3 then
      if x = 3 then ⟨4,t.n,3,3,[],0⟩ else ⟨4,t.n,if x = 1 then 0 else 9,0,[],0⟩
    else if x = 3 then ⟨5,t.n,4,4,[],0⟩ else ⟨5,t.n,9,0,[],0⟩
  else if x = 3 then
    ⟨t.q+1,t.n,t.c,t.a+(t.y.length+1),[],t.add + F.d t.c t.a t.y⟩
  else ⟨t.q+1,t.n,t.c,t.a,symbol t.c x :: t.y,t.add⟩

def letter (s : State 13) (c i : ℕ) :=
  if h : i < 13 then
    let x := s.win ⟨i,h⟩
    if x = 3 then none else some (symbol c x)
  else none

def remWord (s : State 13) (n c q : ℕ) :=
  (List.range' q (n-q)).map (letter s c)

theorem rem_start (s : State 13) (n c : ℕ) :
    remWord s n c (c+1) = visible c n s.win := by
  rw [remWord,visible,List.range'_eq_map_range,List.map_map]
  rfl

def last (F : Tariff) (n c : ℕ) := if n = 13 then F.r c else F.d c
def beginCost (F : Tariff) (s : State 13) (n c : ℕ) :=
  scanNat (F.d c) (last F n c) c [] (remWord s n c (c+1))

def value (F : Tariff) (s : State 13) (t : Scan) : ℕ :=
  if t.c = 9 then 0 else
  if t.c ≠ 0 then
    t.add + scanNat (F.d t.c) (last F t.n t.c) t.a t.y (remWord s t.n t.c t.q)
  else if t.q = 1 then tag F.d F.r s.n s.win
  else if t.q = 2 then tag F.d F.r t.n s.win
  else if t.q = 3 then
    if s.win 3 = 3 then beginCost F s t.n 3 else
      if s.win 3 = 1 ∧ s.win 4 = 3 then beginCost F s t.n 4 else 0
  else if s.win 4 = 3 then beginCost F s t.n 4 else 0

def terminal (F : Tariff) (t : Scan) := t.add + last F t.n t.c t.a t.y

variable {s : State 13} {t : Scan} {F : Tariff}

private theorem rank (hs : Shape s) {q : ℕ} (hl : 2 ≤ q) (hh : q < 13) :
    rankOf (key s q) = s.win ⟨q,hh⟩ := by
  rw [key,if_neg (by omega),rank_digit hs hl hh]
  simp [W,hh]

theorem value_end (h : t.c ≠ 0) (h' : t.c ≠ 9) (hn : t.n ≤ t.q) :
    value F s t = terminal F t := by
  simp [value,h,h',remWord,Nat.sub_eq_zero_of_le hn,terminal,scanNat]

theorem value_step (hs : Shape s) (h : t.c ≠ 9) (h₁ : 1 ≤ t.q) (h₂ : t.q < 13)
    (hh : if t.c = 0 then t.q ≤ 4 else 2 ≤ t.q ∧ t.q < t.n) :
    value F s t = value F s (advance F t (key s t.q)) := by
  by_cases hc : t.c = 0
  · rw [if_pos hc] at hh
    rcases (show t.q = 1 ∨ t.q = 2 ∨ t.q = 3 ∨ t.q = 4 by omega) with he|he|he|he
    · simp [advance,hc,he,value,key]
    · have h2 : rankOf (key s 2) = s.win 2 := rank hs (by decide) (by decide)
      simp only [advance,hc,he,h2]
      by_cases e : s.win 2 = 0
      · simp [e,value,hc,he,tag,shape]
      simp [value,hc,he,e,tag,shape,beginCost,rem_start,last]
      split_ifs <;> simp_all
    · have h3 : rankOf (key s 3) = s.win 3 := rank hs (by decide) (by decide)
      simp [value,advance,hc,he,h3,beginCost]
      split_ifs <;> simp_all
    · have h4 : rankOf (key s 4) = s.win 4 := rank hs (by decide) (by decide)
      simp [value,advance,hc,he,h4,beginCost]
      split_ifs <;> simp_all
  rw [if_neg hc] at hh
  have hr := rank hs (show 2 ≤ t.q by omega) h₂
  have hu : remWord s t.n t.c t.q = letter s t.c t.q :: remWord s t.n t.c (t.q+1) := by
    rw [remWord,show t.n-t.q = t.n-(t.q+1)+1 by omega,List.range'_succ,List.map_cons]
    rfl
  rw [value,if_neg h,if_pos hc,hu,advance]
  simp only [hc,if_false,hr,letter,dif_pos h₂]
  split <;> simp [value,h,hc,scanNat,Nat.add_assoc]


def rounded (w : ℕ → ℕ) (p k : ℕ) :=
  if 14 ≤ k then (p * w k + 1000000 * grid k - 1) / (1000000 * grid k) else 0

def charges (w : ℕ → ℕ) (p : ℕ) := pack (2^16) 23 (rounded w p)

structure Entry where
  node : ℕ
  scan : Scan
  pos : ℕ
  targets : ℕ

structure Catalog where
  count : ℕ
  get : ℕ → Entry
  cost : Reader
  w : ℕ → ℕ

variable {A : Catalog} {e : Entry} {u i j : ℕ}

/-- Reuse a previously priced subtree only if the entire block is identical. -/
def sameBlock (f : Reader) (u v n : ℕ) : Bool :=
  u == v || (n ≤ 128 && u+n ≤ 2076168 && v+n ≤ 2076168 && f u n == f v n)

def link (F : Tariff) (A : Catalog) (e : Entry) (edge : ℕ × ℕ) : Bool :=
  let id := readSlot 16 edge.1 e.targets
  let a := A.get id
  id < A.count && a.node == edge.2 && decide (a.scan = advance F e.scan edge.1) &&
    sameBlock A.cost a.pos (e.pos + before width edge.1 (simple.links e.node)) (width edge.2)

def check (F : Tariff) (A : Catalog) (e : Entry) : Bool :=
  let t := e.scan
  if t.c = 9 then true else
  if t.c ≠ 0 ∧ t.n ≤ t.q then
    let p := terminal F t
    let m := width e.node
    p ≤ 1000000 && m ≤ 128 && e.pos+m ≤ 2076168 &&
      A.cost e.pos m == Pivot.broadcast m (charges A.w p)
  else
    decide (1 ≤ t.q ∧ t.q < 13 ∧ (if t.c = 0 then t.q ≤ 4 else 2 ≤ t.q ∧ t.q < t.n)) &&
      (simple.links e.node).all (link F A e)

def Valid (F : Tariff) (A : Catalog) := ∀ i < A.count, check F A (A.get i) = true

private theorem sameBlock_row {f : Reader} {v n : ℕ} (hf : Coherent f)
    (h : sameBlock f u v n = true) (hi : i < n) : row f (u+i) = row f (v+i) := by
  simp only [sameBlock,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨⟨hn,hu⟩,hv⟩,he⟩
  · rfl
  rw [← (hf u n hn hu).2 i hi,← (hf v n hn hv).2 i hi,he]

private theorem rounded_lt {w : ℕ → ℕ} {p k : ℕ} (hp : p ≤ 1000000)
    (hw : ∀ k < 23, w k ≤ 10^8) (hk : k < 23) : rounded w p k < 2^15 := by
  have h := Nat.mul_le_mul hp (hw k hk)
  unfold rounded grid
  split_ifs <;> omega

set_option exponentiation.threshold 512 in
private theorem terminal_lane (hc : Coherent A.cost) (hw : ∀ k < 23, A.w k ≤ 10^8)
    {p k : ℕ} (hk : k < 23) (hp : p ≤ 1000000) (hm : width e.node ≤ 128)
    (hu : e.pos + width e.node ≤ 2076168)
    (he : A.cost e.pos (width e.node) = Pivot.broadcast (width e.node) (charges A.w p))
    (hi : i < width e.node) :
    lane (row A.cost (e.pos+i)) k = rounded A.w p k := by
  have hb : charges A.w p < 2^368 := by
    rw [show (368:ℕ) = 16*23 by decide,pow_mul]
    exact pack_lt fun _ h => (rounded_lt hp hw h).trans (by decide)
  rw [← (hc e.pos _ hm hu).2 i hi,he,Pivot.broadcast_eq,readSlot_eq,
    digit_pack (fun _ _ => hb) hi,lane,readSlot_eq,charges,digit_pack (fun _ h => (rounded_lt hp hw h).trans (by decide)) hk]

private theorem rank_in {ds : List ℕ} {i : ℕ} (hi : i < 2449) (h : simple.walk i ds = 1) :
    simple.offset width i ds < width i :=
  (walk_unrank sizes (by rfl) (by decide) hi ds h).1

private theorem path_step {s : State 13} {q : ℕ} {ds : List ℕ}
    (h : ds = (keys s 13).drop (q-1)) (hl : 1 ≤ q) (hu : q < 13) :
    ds = key s q :: (keys s 13).drop q := by
  have hh : (keys s 13)[q-1]? = some (key s q) := by
    simp only [keys,List.getElem?_map,List.getElem?_range' (show q-1 < 13 by omega),
      Nat.one_mul,show 1+(q-1) = q by omega]
    rfl
  rw [h,List.drop_eq_getElem_cons (by simp [keys]; omega)]
  rw [List.getElem?_eq_getElem (by simp [keys]; omega)] at hh
  rw [Option.some.inj hh,show q-1+1=q by omega]


private theorem next_q {d : ℕ} (h₁ : 1 ≤ t.q)
    (hh : if t.c = 0 then t.q ≤ 4 else 2 ≤ t.q ∧ t.q < t.n) :
    (advance F t d).q = t.q + 1 := by
  simp only [advance]
  split_ifs at * <;> simp <;> omega

private theorem walk_live {ds : List ℕ} {i : ℕ} (hw : simple.walk i ds = 1) : i ≠ 0 := by
  rintro rfl
  have h : simple.walk 0 ds = 0 := by
    clear hw
    induction ds with
    | nil => rfl
    | cons d ds ih => rw [Dag.walk,show simple.child 0 d = 0 by rfl,ih]
  omega

private theorem fee_path (hc : Coherent A.cost) (hw : ∀ k < 23, A.w k ≤ 10^8)
    (hv : Valid F A) (hs : Shape s) {k : ℕ} (hk : k < 23)
    (ds : List ℕ) (he : check F A e = true) (hn : e.node < 2449)
    (ha : simple.walk e.node ds = 1) (hd : ds = (keys s 13).drop (e.scan.q-1)) :
    rounded A.w (value F s e.scan) k ≤
      lane (row A.cost (e.pos + simple.offset width e.node ds)) k % 2^15 := by
  induction ds using (measure List.length).wf.induction generalizing e with
  | h ds ih =>
    simp only [check] at he
    split at he
    · rename_i h
      have hz : rounded A.w 0 k = 0 := by unfold rounded grid; split_ifs <;> simp
      rw [value,if_pos h,hz]
      exact Nat.zero_le _
    split at he
    · rename_i h h'
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at he
      obtain ⟨⟨⟨hp,hm⟩,hu⟩,hx⟩ := he
      rw [value_end h'.1 h h'.2,terminal_lane hc hw hk hp hm hu hx (rank_in hn ha),
        Nat.mod_eq_of_lt (rounded_lt hp hw hk)]
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at he
    obtain ⟨⟨h₁,h₂,hh⟩,hl⟩ := he
    have hp := path_step hd h₁ h₂
    rename_i h _
    let q := e.scan.q
    let d := key s q
    let l := (keys s 13).drop q
    let j := simple.child e.node d
    rw [hp,Dag.walk] at ha
    change simple.walk j l = 1 at ha
    have hm : (d,j) ∈ simple.links e.node := by
      have hj := walk_live ha
      unfold j at *
      rw [child_eq] at hj ⊢
      exact follow_mem hj
    have size := List.all_eq_true.mp sizes e.node (List.mem_range.mpr hn)
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at size
    have hj : j < 2449 := size.2 _ hm
    have hc' := hl _ hm
    simp only [link,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc'
    obtain ⟨⟨⟨hid,hn'⟩,hs'⟩,hb⟩ := hc'
    let ix := readSlot 16 d e.targets
    have ht : l.length < ds.length := by rw [hp]; exact Nat.lt_succ_self _
    have hx := ih l ht (hv ix hid) (hn'.trans_lt hj)
      (by rw [hn']; exact ha)
      (by rw [hs',next_q h₁ hh,Nat.add_sub_cancel])
    rw [hs',hn',sameBlock_row hc hb (rank_in hj ha)] at hx
    rw [hp,Dag.offset,← Nat.add_assoc,value_step hs h h₁ h₂ hh]
    exact hx

theorem rounded_bound (hc : Coherent A.cost) (hw : ∀ k < 23, A.w k ≤ 10^8)
    (hv : Valid F A) (hr : check F A ⟨simple.root,start,0,u⟩ = true)
    (hs : simple.contains s) {k : ℕ} (hk : k < 23) :
    rounded A.w (tag F.d F.r s.n s.win) k ≤ lane (row A.cost (gid s).val) k % 2^15 := by
  rw [(gid_correct hs).1]
  have he := fee_path hc hw hv hs.1 hk (keys s 13) hr (show simple.root < 2449 by decide)
    ((walk_keys _ _ _).trans hs.2) rfl
  rw [Nat.zero_add] at he
  exact he


def filteredTable (f : Table) : Table :=
  fun c a y => if PriceSupport.good y then f c a y else 0

def filtered (F : Tariff) : Tariff := ⟨filteredTable F.d, filteredTable F.r⟩

theorem filtered_priced {α ι : Type} {D : Certificate.Data α ι}
    (h : Graph.Priced D F) : Graph.Priced D (filtered F) := by
  refine ⟨h.cut,?_,?_⟩
  · intro v hs a ha y hg hy hl
    simpa only [filtered,filteredTable,if_pos ((PriceSupport.good_iff _).mpr
      (PriceSupport.good_map hs hy hg))] using h.d v hs a ha y hg hy hl
  · intro v hs a ha y hg hy hl
    simpa only [filtered,filteredTable,if_pos ((PriceSupport.good_iff _).mpr
      (PriceSupport.good_map hs hy hg))] using h.r v hs a ha y hg hy hl

end SquareFreeLists.RowCost
namespace SquareFreeLists.RowCost
open Bank Packed Signed

def lowMask := ((1 <<< 15)-1) * (((1 <<< (16*2944))-1) / ((1 <<< 16)-1))
def fresh (V C : ℕ → ℕ) : Reader :=
  blocks (fun i => clip 15 2944 (V i &&& lowMask) (C i &&& lowMask))

private theorem lowMask_eq : lowMask = pack (2^16) 2944 (fun _ => 2^15-1) := by
  simp only [lowMask,Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul,
    ← pack_ones (by decide : 1 < 2^16),← pack_mul,Nat.mul_one]

private theorem payload (x i : ℕ) (hi : i < 2944) :
    digit (2^16) i (x &&& lowMask) = digit (2^16) i x % 2^15 := by
  rw [Lanes.digit_and,lowMask_eq,digit_pack (fun _ _ => by decide) hi,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem payload_fits (x : ℕ) : Lanes.fits 15 2944 (x &&& lowMask) = true := by
  apply Lanes.fits_of
  · apply lt_of_le_of_lt Nat.and_le_right
    rw [lowMask_eq]
    exact pack_lt fun _ _ => by decide
  · intro i hi
    rw [show 15+1=16 by decide,payload x i hi]
    exact Nat.mod_lt _ (by decide)

private theorem bank_lane (x : ℕ → ℕ) (i k : ℕ) (hk : k < 23) :
    lane (row (blocks x) i) k = digit (2^16) (i%128*23+k) (x (i/128)) := by
  have h : i%128 < 128 := Nat.mod_lt _ (by decide)
  have hr : row (blocks x) i = readSlot (16*23) (i%128) (x (i/128)) := by
    unfold row Bank.blocks readSlot
    dsimp only
    rw [if_pos (show i%128+1 ≤ 128 from h)]
  rw [lane,hr,readLane,digit,digit,digit]
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hk),
    pow_succ _ k,Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,← pow_mul,← pow_add,mul_comm 23]

theorem fresh_lane (V C : ℕ → ℕ) (i k : ℕ) (hk : k < 23) :
    lane (row (fresh V C) i) k =
      lane (row (blocks V) i) k % 2^15 - lane (row (blocks C) i) k % 2^15 := by
  have hi : i%128*23+k < 2944 := by omega
  rw [fresh,bank_lane _ _ _ hk,bank_lane V _ _ hk,bank_lane C _ _ hk,
    Lanes.digit_clip (payload_fits _) (payload_fits _) hi,payload _ _ hi,payload _ _ hi]


private theorem units_le (w : ℕ → ℕ) (p k : ℕ) :
    Graph.units (w k) (if 14 ≤ k then p else 0) ≤ rounded w p k * grid k := by
  unfold Graph.units Scaling.roundFee rounded
  split
  · have h := PriceTrie.up_bound (p * w k) (1000000 * grid k)
      (by unfold grid; split <;> decide)
    have hu : p * w k ≤ PriceTrie.up (p * w k) (1000000 * grid k) * (1000000 * grid k) := by
      exact_mod_cast h
    rw [PriceTrie.up,show (1000000:ℕ)*grid k = grid k * 1000000 from Nat.mul_comm _ _,
      ← Nat.mul_assoc] at hu
    rw [Nat.mul_comm 1000000 (grid k)]
    omega
  · simp

open Graph GraphDag PriceCode

theorem credit {A : Catalog} {F : Tariff} {s : State 13} {u : ℕ} (V C : ℕ → ℕ)
    (hA : A.cost = Bank.blocks C) (hw : ∀ k < 23, A.w k ≤ 10^8)
    (hv : Valid F A) (hr : check F A ⟨simple.root,start,0,u⟩ = true)
    (hs : simple.contains s) (k : ℕ) (hk : k < 23) :
    lane (row (fresh V C) (gid s).val) k = 0 ∨
    lane (row (fresh V C) (gid s).val) k * grid k +
      units (A.w k) (initial F s k) ≤
      lane (row (Bank.blocks V) (gid s).val) k * grid k := by
  have hc : Coherent A.cost := hA.symm ▸ blocks_coherent C
  have hb := rounded_bound hc hw hv hr hs hk
  rw [hA] at hb
  rw [fresh_lane V C _ _ hk]
  by_cases hz : lane (row (Bank.blocks V) (gid s).val) k % 2^15 ≤
      lane (row (Bank.blocks C) (gid s).val) k % 2^15
  · exact Or.inl (Nat.sub_eq_zero_of_le hz)
  right
  apply le_trans (Nat.add_le_add_left (units_le A.w (tag F.d F.r s.n s.win) k) _)
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  have h := Nat.mod_le (lane (row (Bank.blocks V) (gid s).val) k) (2^15)
  omega

end SquareFreeLists.RowCost
