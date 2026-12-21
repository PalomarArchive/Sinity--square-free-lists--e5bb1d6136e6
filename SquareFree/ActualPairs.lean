module

public import SquareFree.ActionBound

@[expose] public section

namespace SquareFreeLists.Actual
open Bank Graph GraphDag Scaling
noncomputable section

/-- Only the first three levels of the index are needed to certify that
both of the old ranks have a nonempty occurrence mask. -/
private theorem first_levels :
    (simple.out simple.root).all (fun x =>
      (simple.out x.2).all fun y =>
        (simple.out y.2).all fun z => decide (rankOf y.1 = 2 ∨ rankOf z.1 = 2)) = true := by
  decide +kernel

private theorem rank_two {s : State 13} (hs : simple.contains s) :
    W s 2 = 2 ∨ W s 3 = 2 := by
  have h := node_ne hs (q:=1) (by decide) (by decide)
  rw [Dag.node, Dag.child, if_neg (by decide +kernel : simple.root ≠ 0)] at h
  have h1 := List.all_eq_true.mp first_levels _ (follow_mem h)
  change (simple.out (simple.node s 1)).all _ = true at h1
  have h2 := List.all_eq_true.mp h1 _ (node_mem hs (q:=2) (by decide) (by decide))
  have h3 := List.all_eq_true.mp h2 _ (node_mem hs (q:=3) (by decide) (by decide))
  have h4 : rankOf (digit s 2) = 2 ∨ rankOf (digit s 3) = 2 := of_decide_eq_true h3
  rwa [rank_digit hs.1 (by decide) (by decide), rank_digit hs.1 (by decide) (by decide)] at h4

private theorem rank_separate {s : State 13} (hs : simple.contains s)
    {a b : Action} (hab : Pair s a b) (he : a.1 = b.1) : a.1 = 3 := by
  by_contra hn
  have h := loose hab.1
  have h' := loose hab.2.1
  have hex : ∃ i < 13, W s i = a.1 := by
    rcases h.rank with hr|hr|hr
    · exact ⟨1,by decide,hs.1.one.trans hr.symm⟩
    · rcases rank_two hs with t|t
      · exact ⟨2,by decide,t.trans hr.symm⟩
      · exact ⟨3,by decide,t.trans hr.symm⟩
    · exact (hn hr).elim
  obtain ⟨i,hi,hw⟩ := hex
  exact Finset.disjoint_left.mp hab.2.2 ((h.old hn i hi).mpr hw)
    ((h'.old (he ▸ hn) i hi).mpr (hw.trans he))

private theorem pivot_exclusive {s : State 13} {a b : Action} (hab : Pair s a b)
    (i : ℕ) : Cut.marked s a i = true → Cut.marked s b i ≠ true := by
  intro ha hb
  exact Finset.disjoint_left.mp hab.2.2 (of_decide_eq_true ha).2 (of_decide_eq_true hb).2

def cost (t x : ℕ) (left : Prop) [Decidable left] (r : ℕ) (m : Bool) : ℕ :=
  let y := t - x
  let z := max x y
  if r = 3 then (if m then x else z)
  else if r = 1 then (if left then z else y) else (if left then y else z)

private theorem total_cost (t x : ℕ) (left : Prop) [Decidable left] (r q : ℕ)
    (m d : Bool) (hr : r = 1 ∨ r = 2 ∨ r = 3) (hq : q = 1 ∨ q = 2 ∨ q = 3)
    (hv : r = q → r = 3) (he : m = true → d ≠ true) :
    t ≤ cost t x left r m + cost t x left q d := by
  unfold cost
  dsimp only
  split_ifs <;> first | (exfalso; exact he (by assumption) (by assumption)) | omega

theorem demanded_pair {s : State 13} (hs : simple.contains s)
    {a b : Action} (hab : Pair s a b) (k : ℕ) :
    targetAt (gid s).val k ≤ demanded s a k + demanded s b k := by
  apply total_cost _ (alphaAt (gid s).val k) (firstHigh (gid s).val k) a.1 b.1
    (Cut.marked s a (pivotAt (gid s).val)) (Cut.marked s b (pivotAt (gid s).val))
    (loose hab.1).rank (loose hab.2.1).rank (rank_separate hs hab) (pivot_exclusive hab _)

theorem pairs (hc : QueryBatch.Covered store simple width 10)
    (hv : RowCost.Valid (RowCost.filtered PriceRows.tariff) RowCost.catalog) : Pairs := by
  intro s hs k hk a b hab
  rw [best_eq]
  have h := Nat.mul_le_mul_right (grid k) (demanded_pair hs hab k)
  rw [add_mul] at h
  exact h.trans (Nat.add_le_add (action_bound hc hv hs hab.1 k hk)
    (action_bound hc hv hs hab.2.1 k hk))

end
end SquareFreeLists.Actual
