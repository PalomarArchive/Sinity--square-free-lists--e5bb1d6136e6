module

public import SquareFree.Echo
public import SquareFree.RowCostData
public import SquareFree.Pure

@[expose] public section

namespace SquareFreeLists.Echo
open Bank Graph GraphDag Packed
open RowCap (room probe boundary shared agree constant fork)

def rounded (k : ℕ) :=
  (rate k * RowCost.weights k + 1000000 * grid k - 1) / (1000000 * grid k)

def amount (n t k : ℕ) := if n = 13 ∧ 16 ≤ k + t then rounded k else 0

noncomputable def fee (i k : ℕ) := amount (probe i).n (depth (probe i)) k

theorem weights_eq {k : ℕ} (hk : k < 23) :
    RowCost.weights k = Scaling.weightUnits Q18.reference k := by
  have h : ∀ j : Fin 23, RowCost.weights j.val = Q18.feeUnits j.val := by decide +kernel
  exact (h ⟨k,hk⟩).trans (Q18.reference_units k).1.symm

theorem small (i : ℕ) {k : ℕ} (hk : k < 23) : fee i k < 512 := by
  have h : ∀ j : Fin 23, rounded j.val < 512 := by decide +kernel
  unfold fee amount
  split
  · exact h ⟨k,hk⟩
  · decide

theorem bound (s : State 13) (hs : simple.contains s) (k : ℕ) (hk : k < 23) :
    units (Scaling.weightUnits Q18.reference k) (renewal k (s.n = 13 ∧ 16 ≤ k + depth s))
      ≤ fee (gid s).val k * grid k := by
  rw [← weights_eq hk,fee,show probe (gid s).val = s from state_gid hs]
  unfold amount renewal
  split
  · have h : ∀ j : Fin 23, units (RowCost.weights j.val) (rate j.val) ≤
        rounded j.val * grid j.val := by decide +kernel
    exact h ⟨k,hk⟩
  · simp [units,Scaling.roundFee]

theorem interval {a n j t : ℕ} (h : room t simple.root a n = true)
    (hb : boundary (probe a) t = true) (hp : 0 < t) (hj : j < n) :
    fee (a+j) = amount (probe a).n t := by
  simp only [boundary,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hb
  have ht := hb.1.1
  have hd : depth (probe (a+j)) = t := by
    unfold depth
    rw [← Finset.card_range t]
    congr 1
    ext i
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
    constructor
    · rintro ⟨_,hi⟩
      by_contra! hl
      have hu := hi ⟨t,ht⟩ hl
      have he := agree h hj ht t le_rfl
      rw [hb.1.2,W,dif_pos ht] at he
      omega
    intro hi
    refine ⟨by omega,fun p hp => ?_⟩
    have he := agree h hj ht p.val (by omega)
    have hh := hb.2 p.val (by omega)
    rw [← he,W,dif_pos p.isLt] at hh
    exact hh
  have hn : (probe (a+j)).n = (probe a).n := by
    have he := congrArg (fun z => z[0]?) (shared h hj 13 ht.le)
    simp only [List.getElem?_take,if_pos hp] at he
    simp only [probe,Dag.state,fromKeys,atDigit,Nat.sub_self,he]
  funext k
  rw [fee,hd,hn]

structure Certified (a b : ℕ) (f : Reader) : Prop where
  point : ∀ i, a ≤ i → i < b → row f i = pack (2^16) 23 (fee i)
  block : ∀ s n, a ≤ s → s+n ≤ b → f s n = pack (2^368) n (fun j => row f (s+j))

def test (a b t x : ℕ) :=
  room t simple.root a (b-a) && boundary (probe a) t && decide (0 < t) &&
  decide (x = pack (2^16) 23 (amount (probe a).n t))

theorem of_test {a b t x : ℕ} (h : test a b t x = true) : Certified a b (constant x) := by
  have hr (i : ℕ) : row (constant x) i = x := by
    simp [row,constant,Pivot.broadcast_eq,pack]
  constructor
  · intro i ha hb
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
    have hh := interval h.1.1.1 h.1.1.2 h.1.2 (show i-a < b-a by omega)
    rw [Nat.add_sub_of_le ha] at hh
    rw [hr,hh]
    exact h.2
  · intro s n _ _
    simp only [hr,constant,Pivot.broadcast_eq]

theorem combine {a b c : ℕ} {l r : Reader}
    (hl : Certified a b l) (hr : Certified b c r) : Certified a c (fork b l r) := by
  have left (i : ℕ) (hi : i < b) : row (fork b l r) i = row l i := by
    rw [row,fork,if_pos (by omega)];rfl
  have right (i : ℕ) (hi : b ≤ i) : row (fork b l r) i = row r i := by
    rw [row,fork,if_neg (by omega),if_pos hi];rfl
  constructor
  · intro i ha hc
    rcases lt_or_ge i b with h|h
    · rw [left i h];exact hl.point i ha h
    rw [right i h];exact hr.point i h hc
  · intro s n hs hn
    unfold fork
    split
    next h =>
      rw [hl.block s n hs h]
      exact Signed.pack_congr fun j hj => (left (s+j) (by omega)).symm
    split
    next h =>
      rw [hr.block s n h hn]
      exact Signed.pack_congr fun j hj => (right (s+j) (by omega)).symm
    next h h' =>
      let m := b-s
      have hm : m ≤ n := by unfold m; omega
      let f := fun j => row (fork b l r) (s+j)
      change l s m + (r b (n-m) <<< (368*m)) = pack (2^368) n f
      have hc := Signed.pack_append (2^368) m (n-m) f
      rw [Nat.add_sub_of_le hm] at hc
      rw [hc,hl.block _ _ hs (by unfold m;omega),hr.block _ _ le_rfl (by unfold m;omega),
        Nat.shiftLeft_eq,pow_mul,mul_comm _ (((2:ℕ)^368) ^ m)]
      congr 1
      · exact Signed.pack_congr fun j hj => (left (s+j) (by unfold m at hj; omega)).symm
      · apply congrArg (fun x => (2^368)^m*x)
        apply Signed.pack_congr
        intro j _
        unfold f
        rw [show s+(m+j) = b+j by unfold m;omega,right _ (by omega)]

theorem Certified.coherent {f : Reader} (h : Certified 0 2076168 f) : Coherent f := by
  intro s n _ hn
  have hb (j : ℕ) (hj : j < n) : row f (s+j) < 2^368 := by
    rw [h.point (s+j) (Nat.zero_le _) (by omega)]
    change _ < (2^16)^23
    exact pack_lt (fun k hk => (small _ hk).trans (by decide))
  rw [h.block s n (Nat.zero_le _) hn,pow_mul]
  refine ⟨pack_lt hb,fun j hj => ?_⟩
  rw [readSlot_eq,digit_pack hb hj]

end SquareFreeLists.Echo
