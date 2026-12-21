module

public import SquareFree.QueryBatchCover
public import SquareFree.FastPivot

@[expose] public section

namespace SquareFreeLists.Route

open Bank GraphDag.Cut

def fastMarked (S : Store) (z : Row) (base n : ℕ) :=
  FastPivot.mux (count (z.src+base) n) z.mask (source S.demandLow z base n)
    (source S.demandHigh z base n)

def fastCheck (S : Store) (r : ℕ) (zs : List Row) (q : Query) :=
  if r = 3 then
    let low := column zs (source S.demandLow) q.r.src
    let high := column zs (fastMarked S) q.r.src
    let X := Pivot.clear (size zs) (FastPivot.mux (size zs) q.r.mask low high)
    (Lanes.fits 367 (size zs) low && Lanes.fits 367 (size zs) high) &&
      Lanes.check 15 (23 * size zs) X (right S r zs q)
  else Lanes.check 15 (23 * size zs) (left S r zs q) (right S r zs q)

theorem fastCheck_eq (S : Store) (r : ℕ) (zs : List Row) (q : Query) :
    fastCheck S r zs q = check S r zs q := by
  have h : fastMarked S = marked S := by
    funext z base n
    exact FastPivot.mux_eq _ _ _ _
  by_cases hr : r = 3 <;>
    simp only [fastCheck,check,ready,left,hr,if_true,if_false,h,FastPivot.mux_eq,Bool.true_and]

end SquareFreeLists.Route
namespace SquareFreeLists.QueryBatch
open GraphDag GraphDag.Cut Bank

/-- A suffix of the query stream starting at offset a. Large streams
are checked in consecutive pieces to limit the kernel's working set. -/
def rest (S : Store) (i j a : ℕ) :=
  let b := level10.get i
  ((queries simple width 10 b.f).drop a).all (Route.fastCheck S b.f.choice (b.rows j))

def part (S : Store) (i j a n : ℕ) :=
  let b := level10.get i
  (((queries simple width 10 b.f).drop a).take n).all (Route.fastCheck S b.f.choice (b.rows j))

def tailChecks (S : Store) (i a n : ℕ) :=
  ∀ j, a ≤ j → j < a+n → rest S i j 0 = true

def portion (S : Store) (a n : ℕ) :=
  ∀ i, a ≤ i → i < a+n → tailChecks S i 0 (((level10.get i).n+127)/128)

variable {S : Store} {i j a n m : ℕ}

theorem rest.prepend (h : part S i j a n = true)
    (g : rest S i j (a+n) = true) : rest S i j a = true := by
  unfold part at h
  unfold rest at g ⊢
  dsimp only at h g ⊢
  rw [← List.take_append_drop n ((queries simple width 10 (level10.get i).f).drop a),
    List.all_append, List.drop_drop,h,g]; rfl

theorem tailChecks.one (h : rest S i a 0 = true) : tailChecks S i a 1 := by
  intro z hz ht
  exact (show z = a by omega).symm ▸ h

theorem tailChecks.join (h : tailChecks S i a m) (g : tailChecks S i (a+m) n) :
    tailChecks S i a (m+n) := by
  intro z hz ht
  by_cases he : z < a+m
  · exact h z hz he
  · exact g z (by omega) (by omega)

theorem portion.one (h : tailChecks S i 0 n)
    (hn : ((level10.get i).n+127)/128 = n) : portion S i 1 := by
  intro z hz ht
  rw [show z = i by omega,hn]
  exact h

theorem portion.join (h : portion S a m) (g : portion S (a+m) n) : portion S a (m+n) := by
  intro z hz ht
  by_cases he : z < a+m
  · exact h z hz he
  · exact g z (by omega) (by omega)

theorem portion.done (h : portion S 0 3373) : Passed S level10 10 := by
  intro i hi j hj
  have ht := h i (Nat.zero_le _) hi j (Nat.zero_le _) (by omega)
  unfold rest at ht
  simp only [List.drop_zero, List.all_eq_true,Route.fastCheck_eq] at ht ⊢
  exact ht

end SquareFreeLists.QueryBatch
