module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Square-free words from three-letter lists

A square is a contiguous block consisting of two consecutive copies of the same
nonempty word. Source: Matthieu Rosenfeld, *Avoiding squares over words with
lists of size three*, Section 8, https://arxiv.org/html/2611.26768v1#S8.

`OMA.solution`: for every sequence of `n ≥ 1` three-element lists, the number of
compatible square-free words is at least the number of square-free words of
length `n` over a fixed three-letter alphabet. The definitions are those of the
Left to Solve statement `square-free-words-from-three-letter-lists`.

`SquareFreeLists.adaptive`: the same bound holds when each list of three letters
may depend on all letters chosen before it. `countFrom choices [] n` counts the
square-free words of length `n` that the rule `choices` permits.

`SquareFreeRigidity.unconditional`: for lists chosen in advance, only constant
lists attain the minimum.

`SquareFreeCycles`: colourings of a cycle with `n` vertices from lists of at least
four colours in which no path repeats its first half as its second half. There
are at least `4 * ternaryCount (n - 1)` of them, also when the lists are revealed
one at a time, and at least one exists for every `n ≥ 1`.
-/

namespace OMA.S_square_free_words_from_three_letter_lists

set_option backward.proofsInPublic true in
/-- In every pair of adjacent, equally long nonempty blocks, at least one
corresponding pair of letters differs. Positions are indexed from zero. -/
def SquareFree {α : Type} {n : ℕ} (w : Fin n → α) : Prop :=
  ∀ (start len : ℕ), 0 < len → (h : start + 2 * len ≤ n) →
    ∃ j : Fin len,
      w ⟨start + j.val, by omega⟩ ≠ w ⟨start + len + j.val, by omega⟩

/-- All words obtained by independently choosing a letter from the list at each
position, filtered to include only the square-free words. Each choice function
corresponds to exactly one compatible word. -/
noncomputable def listCount {α : Type} {n : ℕ} (L : Fin n → Finset α) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun w : (i : Fin n) → ↥(L i) => SquareFree (fun i => (w i).val))).card

/-- The number of square-free words on a fixed alphabet of three letters. -/
noncomputable def ternaryCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Fin n → Fin 3 => SquareFree w)).card


end OMA.S_square_free_words_from_three_letter_lists


namespace SquareFreeLists

variable {α : Type}

/-- A list is square-free if it has no factor of the form `u ++ u` with `u`
nonempty. -/
def Good (w : List α) : Prop :=
  ∀ (x u y : List α), u ≠ [] → w ≠ x ++ u ++ u ++ y

end SquareFreeLists

namespace SquareFreeLists.Adaptive

open Finset
open scoped Classical
noncomputable section
variable {α : Type}

/-- All possible remaining words when the prefix is u. -/
def continuations (choices : List α → Finset α) (u : List α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => (choices u).biUnion fun a =>
      (continuations choices (u ++ [a]) n).image (List.cons a)

/-- Number of completions making the whole path square-free. -/
def countFrom (choices : List α → Finset α) (u : List α) (n : ℕ) : ℕ :=
  ((continuations choices u n).filter fun v => Good (u ++ v)).card

end

end SquareFreeLists.Adaptive

open OMA.S_square_free_words_from_three_letter_lists

theorem OMA.solution :
    ∀ (n : ℕ), 1 ≤ n → ∀ (α : Type) (L : Fin n → Finset α),
      (∀ i, (L i).card = 3) → ternaryCount n ≤ listCount L := by
  sorry

/-- The same bound holds if the next three letters are selected after
observing all letters chosen so far. -/
theorem SquareFreeLists.adaptive {α : Type} (n : ℕ) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = 3) :
    ternaryCount n ≤ SquareFreeLists.Adaptive.countFrom choices [] n := by
  sorry

/-- If fixed three-letter lists leave exactly as many square-free words as one
ternary alphabet does, then all the lists are equal. -/
theorem SquareFreeRigidity.unconditional (n : ℕ) (hn : 1 ≤ n) (α : Type)
    (L : Fin n → Finset α) (hL : ∀ i, (L i).card = 3)
    (heq : listCount L = ternaryCount n) : ∀ i : Fin n, L i = L ⟨0, hn⟩ := by
  sorry

namespace SquareFreeCycles
open Finset
open scoped Classical

/-- A colouring of the cycle on `ZMod n` is nonrepetitive if on every arc of `2 * len ≤ n` vertices
the colours of the two halves differ somewhere. -/
def Nonrepetitive {α : Type} {n : ℕ} (c : ZMod n → α) : Prop :=
  ∀ (start : ZMod n) (len : ℕ), 0 < len → 2 * len ≤ n →
    ∃ j < len, c (start + j) ≠ c (start + len + j)

/-- The list of vertex `i` may depend on the colours of the vertices `0, ..., i - 1`. There are
still at least `4 * ternaryCount (n - 1)` nonrepetitive colourings that follow the lists. -/
theorem adaptive_count {n : ℕ} [NeZero n] {α : Type} (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → 4 ≤ #(choices u)) :
    ∃ C : Finset (ZMod n → α), 4 * ternaryCount (n - 1) ≤ #C ∧ ∀ c ∈ C, Nonrepetitive c ∧
      ∀ i < n, c i ∈ choices ((List.range i).map fun j : ℕ => c j) := by
  sorry

/-- Lists of four colours allow at least `4 * ternaryCount (n - 1)` nonrepetitive colourings. -/
theorem count {n : ℕ} [NeZero n] {α : Type} (L : ZMod n → Finset α) (hL : ∀ v, 4 ≤ #(L v)) :
    4 * ternaryCount (n - 1) ≤ #{c ∈ Fintype.piFinset L | Nonrepetitive c} := by
  sorry

/-- Every cycle has a nonrepetitive colouring from any lists of four colours. -/
theorem exists_colouring {n : ℕ} [NeZero n] {α : Type} (L : ZMod n → Finset α)
    (hL : ∀ v, 4 ≤ #(L v)) : ∃ c : ZMod n → α, (∀ v, c v ∈ L v) ∧ Nonrepetitive c := by
  sorry

end SquareFreeCycles
