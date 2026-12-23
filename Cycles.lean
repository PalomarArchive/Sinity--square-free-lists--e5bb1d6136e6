module

public import SquareFree
public import CheckChain
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Colouring cycles from lists of four colours

Colour one vertex of the cycle with a colour `a` of its list and delete `a` from the other lists.
They keep three colours, so the theorem on lists of three letters colours the remaining path without
squares. An arc through the first vertex contains `a` only once, so it is no square.

The lists may be revealed one at a time, each depending on the colours chosen so far.
Lists fixed in advance are a special case.
-/

namespace SquareFreeCycles
open Finset OMA.S_square_free_words_from_three_letter_lists
open scoped Classical

/-- A colouring of the cycle on `ZMod n` is nonrepetitive if on every arc of `2 * len ≤ n` vertices
the colours of the two halves differ somewhere. -/
def Nonrepetitive {α : Type} {n : ℕ} (c : ZMod n → α) : Prop :=
  ∀ (start : ZMod n) (len : ℕ), 0 < len → 2 * len ≤ n →
    ∃ j < len, c (start + j) ≠ c (start + len + j)

/-- The colouring of the cycle that starts with the colour `a` and continues with the word `w`. -/
def close {α : Type} {m : ℕ} (a : α) (w : Fin m → α) : ZMod (m + 1) → α :=
  Fin.cons (α := fun _ => α) a w

theorem close_zero {α : Type} {m : ℕ} (a : α) (w : Fin m → α) : close a w 0 = a := rfl

theorem close_injective {α : Type} {m : ℕ} (a : α) :
    Function.Injective (close a : (Fin m → α) → ZMod (m + 1) → α) :=
  Fin.cons_right_injective (α := fun _ => α) a

theorem close_natCast {α : Type} {m : ℕ} (a : α) (w : Fin m → α) {i : ℕ} (hi : i < m) :
    close a w ((i + 1 : ℕ) : ZMod (m + 1)) = w ⟨i, hi⟩ := by
  have h : ((i + 1 : ℕ) : ZMod (m + 1)) = Fin.succ ⟨i, hi⟩ := by
    apply ZMod.val_injective (m + 1)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [h]
  rfl

/-- A colour used once, followed by a square-free word, closes to a nonrepetitive colouring. -/
theorem nonrepetitive_cons {α : Type} {m : ℕ} {a : α} {w : Fin m → α} (hw : SquareFree w)
    (ha : ∀ i, w i ≠ a) :
    Nonrepetitive (close a w) := by
  intro s l hl hlm
  by_contra! hsq
  have at_zero : ∀ x : ZMod (m + 1), close a w x = a → x = 0 := fun x =>
    Fin.cases (motive := fun x : Fin (m + 1) => close a w x = a → x = 0) (fun _ => rfl)
      (fun i h => absurd h (ha i)) x
  have hl0 : (l : ZMod (m + 1)) ≠ 0 := fun h => by
    have := Nat.le_of_dvd hl ((ZMod.natCast_eq_zero_iff l (m + 1)).mp h)
    omega
  -- the first vertex is not on the arc
  have away : ∀ t < 2 * l, s + (t : ZMod (m + 1)) ≠ 0 := by
    intro t ht h
    rcases Nat.lt_or_ge t l with h1 | h1
    · have h2 := hsq t h1
      rw [h, close_zero] at h2
      have h3 := at_zero _ h2.symm
      rw [add_right_comm, h, zero_add] at h3
      exact hl0 h3
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      have h2 := hsq j (by omega)
      rw [Nat.cast_add, ← add_assoc] at h
      rw [h, close_zero] at h2
      have h3 := at_zero _ h2
      rw [add_right_comm, h3, zero_add] at h
      exact hl0 h
  have hs : s.val < m + 1 := ZMod.val_lt s
  have cast_val : ((s.val : ℕ) : ZMod (m + 1)) = s := ZMod.natCast_zmod_val s
  have hs0 : 0 < s.val := Nat.pos_of_ne_zero fun h => away 0 (by omega) (by
    rw [← cast_val, h]; simp)
  have hend : s.val + 2 * l ≤ m + 1 := by
    by_contra hlt
    refine away (m + 1 - s.val) (by omega) ?_
    have h : s + ((m + 1 - s.val : ℕ) : ZMod (m + 1)) = (s.val + (m + 1 - s.val) : ℕ) := by
      rw [Nat.cast_add, cast_val]
    rw [h, Nat.add_sub_cancel' hs.le]
    exact ZMod.natCast_self (m + 1)
  -- so the arc is a block of the word
  have value : ∀ t, (ht : t < 2 * l) →
      close a w (s + (t : ZMod (m + 1))) = w ⟨s.val - 1 + t, by omega⟩ := by
    intro t ht
    rw [← close_natCast a w (by omega), show s.val - 1 + t + 1 = s.val + t by omega,
      Nat.cast_add, cast_val]
  obtain ⟨j, hj⟩ := hw (s.val - 1) l hl (by omega)
  refine hj ?_
  have h1 := value j (by omega)
  have h2 := value (l + j) (by omega)
  rw [Nat.cast_add, ← add_assoc] at h2
  rw [← h1, hsq j j.2, h2]
  congr 2
  omega

/-- The theorem on lists of three letters, where the list of the next letter may depend on the word
written so far. -/
theorem three_letters {α : Type} {m : ℕ} (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < m → 3 ≤ #(choices u)) :
    ∃ W : Finset (Fin m → α), ternaryCount m ≤ #W ∧
      ∀ w ∈ W, SquareFree w ∧ ∀ i : Fin m, w i ∈ choices ((List.ofFn w).take i) := by
  have hsub : ∀ u : List α, ∃ N ⊆ choices u, u.length < m → #N = 3 := fun u => by
    by_cases hu : u.length < m
    · obtain ⟨N, hN, hN3⟩ := exists_subset_card_eq (h u hu)
      exact ⟨N, hN, fun _ => hN3⟩
    · exact ⟨∅, empty_subset _, fun h => absurd h hu⟩
  choose three hsub hthree using hsub
  have mem : ∀ (k : ℕ) (u v : List α), v ∈ SquareFreeLists.Adaptive.continuations three u k →
      v.length = k ∧ ∀ (i : ℕ) (hi : i < v.length), v[i] ∈ choices (u ++ v.take i) := by
    intro k
    induction k with
    | zero =>
      intro u v hv
      obtain rfl : v = [] := mem_singleton.mp hv
      exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ k ih =>
      intro u v hv
      obtain ⟨a, ha, hv⟩ := mem_biUnion.mp hv
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
      obtain ⟨hl, hc⟩ := ih _ _ ht
      refine ⟨by simp [hl], fun i hi => ?_⟩
      cases i with
      | zero => simpa using hsub u ha
      | succ i => simpa using hc i (by simpa using hi)
  refine ⟨((SquareFreeLists.Adaptive.continuations three [] m).filter
    SquareFreeLists.Good).preimage List.ofFn List.ofFn_injective.injOn, ?_, fun w hw => ?_⟩
  · refine (SquareFreeLists.adaptive m three hthree).trans
      (card_le_card_of_surjOn List.ofFn fun v hv => ?_)
    have hv' := (mem_filter.mp (mem_coe.mp hv)).1
    obtain ⟨rfl, -⟩ := mem m [] v hv'
    exact ⟨v.get, by simpa using hv, List.ofFn_get v⟩
  · obtain ⟨hw1, hw2⟩ := mem_filter.mp (mem_preimage.mp hw)
    refine ⟨(OMA.R_square_free_words_from_three_letter_lists_R2.good_ofFn_iff w).mp hw2,
      fun i => ?_⟩
    simpa using (mem m [] _ hw1).2 i (by simp)

/-- **Counting nonrepetitive colourings of a cycle, lists revealed one at a time.** The list
of the next vertex may depend on the colours of all vertices before it. -/
theorem adaptive_count {n : ℕ} [NeZero n] {α : Type} (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → 4 ≤ #(choices u)) :
    ∃ C : Finset (ZMod n → α), 4 * ternaryCount (n - 1) ≤ #C ∧ ∀ c ∈ C, Nonrepetitive c ∧
      ∀ i < n, c i ∈ choices ((List.range i).map fun j : ℕ => c j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨S, hS, hS4⟩ := exists_subset_card_eq (h [] (Nat.succ_pos m))
  have hW := fun a => three_letters (m := m) (fun u => (choices (a :: u)).erase a) fun u hu => by
    have h1 := pred_card_le_card_erase (s := choices (a :: u)) (a := a)
    have h2 := h (a :: u) (by simpa using hu)
    omega
  choose W hcard hW using hW
  refine ⟨S.biUnion fun a => (W a).image (close a), ?_, ?_⟩
  · rw [card_biUnion, Nat.add_sub_cancel, ← hS4, ← smul_eq_mul, ← sum_const]
    · refine sum_le_sum fun a _ => ?_
      rw [card_image_of_injective _ (close_injective a)]
      exact hcard a
    · refine fun a _ b _ hab => disjoint_left.mpr fun c ha hb => hab ?_
      obtain ⟨w, -, rfl⟩ := mem_image.mp ha
      obtain ⟨w', -, h'⟩ := mem_image.mp hb
      exact (congrFun h' 0).symm
  · intro c hc
    obtain ⟨a, ha, hc⟩ := mem_biUnion.mp hc
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hc
    obtain ⟨hsq, hmem⟩ := hW a w hw
    refine ⟨nonrepetitive_cons hsq fun i => (mem_erase.mp (hmem i)).1, fun i hi => ?_⟩
    cases i with
    | zero => simpa [close_zero] using hS ha
    | succ i =>
      have him : i < m := Nat.lt_of_succ_lt_succ hi
      have hlist : (List.range (i + 1)).map (fun j : ℕ => close a w j) =
          a :: (List.ofFn w).take i := by
        refine List.ext_getElem (by simp [him.le]) fun k h1 h2 => ?_
        cases k with
        | zero => simp [close_zero]
        | succ k =>
          have hk : k < i := by simpa using h1
          simp [close_natCast a w (hk.trans him), -Nat.cast_add]
      rw [hlist, close_natCast a w him]
      exact (mem_erase.mp (hmem ⟨i, him⟩)).2

/-- **Counting nonrepetitive colourings of a cycle** from lists fixed in advance. -/
theorem count {n : ℕ} [NeZero n] {α : Type} (L : ZMod n → Finset α) (hL : ∀ v, 4 ≤ #(L v)) :
    4 * ternaryCount (n - 1) ≤ #{c ∈ Fintype.piFinset L | Nonrepetitive c} := by
  obtain ⟨C, hC, h⟩ := adaptive_count (n := n) (fun u => L u.length) fun u _ => hL _
  refine hC.trans (card_le_card fun c hc => mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun v => ?_,
    (h c hc).1⟩)
  simpa using (h c hc).2 v.val (ZMod.val_lt v)

/-- **Every cycle has a nonrepetitive colouring from any lists of four colours.** -/
theorem exists_colouring {n : ℕ} [NeZero n] {α : Type} (L : ZMod n → Finset α)
    (hL : ∀ v, 4 ≤ #(L v)) : ∃ c : ZMod n → α, (∀ v, c v ∈ L v) ∧ Nonrepetitive c := by
  have h1 : 0 < ternaryCount (n - 1) := SquareFreeRigidity.ternaryCount_pos (n - 1)
  obtain ⟨c, hc⟩ := card_pos.mp (lt_of_lt_of_le (by omega) (count L hL))
  obtain ⟨h2, h3⟩ := mem_filter.mp hc
  exact ⟨c, Fintype.mem_piFinset.mp h2, h3⟩

end SquareFreeCycles
