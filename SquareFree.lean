module

public import SquareFree.Adaptive
public import SquareFree.Final
public import SquareFree.QueryBatchAll

@[expose] public section

/-!
# Square-free words from three-letter lists

For every finite list assignment with three distinct permitted letters at each
position, the number of compatible square-free words is at least the number
of square-free words on one fixed three-letter alphabet.

Source: Matthieu Rosenfeld, Avoiding squares over words with lists of size
three, section 8. The definitions in SquareFree.Core are those of the
corresponding Left to Solve statement.
-/

open OMA.S_square_free_words_from_three_letter_lists

theorem OMA.solution :
    ∀ (n : ℕ), 1 ≤ n → ∀ (α : Type) (L : Fin n → Finset α),
      (∀ i, (L i).card = 3) → ternaryCount n ≤ listCount L :=
  SquareFreeLists.Actual.result SquareFreeLists.QueryBatch.all10

/-- The same bound holds if the next three letters are selected after
observing all letters chosen so far. -/
theorem SquareFreeLists.adaptive {α : Type} (n : ℕ) (choices : List α → Finset α)
    (h : ∀ u : List α, u.length < n → (choices u).card = 3) :
    ternaryCount n ≤ SquareFreeLists.Adaptive.countFrom choices [] n :=
  SquareFreeLists.Adaptive.comparison choices (SquareFreeLists.Actual.certificate α)
    (SquareFreeLists.Actual.ready SquareFreeLists.QueryBatch.all10 α) n h
