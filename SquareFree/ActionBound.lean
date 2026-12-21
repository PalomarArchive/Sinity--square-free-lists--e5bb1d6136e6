module

public import SquareFree.ActionBoundBase
public import SquareFree.ActualTables

@[expose] public section

namespace SquareFreeLists.Actual
open Bank Graph GraphDag Scaling
open scoped Classical
noncomputable section

/-- The initial charge is billed to the destination. The renewal charge is
already included on the source side of the packed comparison. -/
def initialBill (s : State 13) (a : Action) (k : ℕ) :=
  if a.1 = 3 then
    units (weightUnits Q18.reference k)
      (initial (RowCost.filtered PriceRows.tariff) (go s a) k)
  else 0

variable {s : State 13} {a : Action} {k : ℕ}

theorem source_bound (hs : simple.contains s) (hk : k < 23) (hp : 0 < demanded s a k) :
    demanded s a k * grid k +
      actionCharge (RowCost.filtered PriceRows.tariff) s a k (weightUnits Q18.reference k) ≤
    billed s a k * grid k + initialBill s a k := by
  rw [billed_eq s a k hk hp,actionCharge,initialBill]
  by_cases hr : a.1 = 3
  · rw [if_pos hr,if_pos hr,if_pos hr,Nat.add_mul]
    have he := Echo.bound s hs k hk
    omega
  · simp only [if_neg hr,Nat.add_zero,le_refl]

theorem accepted_of_positive (hp : 0 < available s a k) : Mask.Accepted s.ov a.2 := by
  by_contra hn
  simp only [available,Route.credit,decide_eq_false hn,Bool.false_eq_true,if_false] at hp
  simp [lane,Packed.readSlot_eq,Packed.digit] at hp

theorem destination_bound
    (hv : RowCost.Valid (RowCost.filtered PriceRows.tariff) RowCost.catalog)
    (hs : simple.contains s) (ha : Allowed s a) (hk : k < 23)
    (hp : 0 < available s a k) :
    available s a k * grid k + initialBill s a k ≤
    Graph.child index PriceSupport.Q22.book Q18.reference
      (go s a) k (entry Q18.reference tables k) := by
  have hc := accepted_of_positive hp
  rw [Graph.child]
  by_cases hd : depth (go s a) < 13
  · have hs' := GraphDag.next simple_verified hs (loose ha) hc hd
    rw [if_neg hd.ne,entry_eq k (by omega),show index.id = gid from rfl,
      show values = store.creditOld from rfl]
    simp only [available,Route.credit,decide_eq_true hc,decide_eq_true hd,if_true] at hp ⊢
    by_cases hr : a.1 = 3
    · rw [if_pos hr] at hp
      rw [if_pos hr,initialBill,if_pos hr]
      exact (store_fresh hv hs' k hk).resolve_left hp.ne'
    · rw [if_neg hr,initialBill,if_neg hr,Nat.add_zero]
  · have he := full_depth _ hd
    rw [if_pos he]
    have hz : initialBill s a k = 0 := by
      simp [initialBill,pure_initial _ _ he,units,roundFee]
    rw [hz,Nat.add_zero]
    simp only [available,Route.credit,decide_eq_true hc,decide_eq_false hd,
      Bool.false_eq_true,if_true,if_false]
    exact store_pure _ he k hk

/-- Every allowed action pays its own share of the target. In particular a
rejected action can have only a zero demand. -/
theorem action_bound (hc : QueryBatch.Covered store simple width 10)
    (hv : RowCost.Valid (RowCost.filtered PriceRows.tariff) RowCost.catalog)
    {s : State 13} {a : Action} (hs : simple.contains s) (ha : Allowed s a)
    (k : ℕ) (hk : k ≤ 22) :
    demanded s a k * grid k ≤
      reward index PriceSupport.Q22.book (RowCost.filtered PriceRows.tariff)
        Q18.reference s a k (entry Q18.reference tables k) := by
  have hk' : k < 23 := by omega
  rcases Nat.eq_zero_or_pos (demanded s a k) with hz|hp
  · rw [hz,Nat.zero_mul]
    exact Nat.zero_le _
  have hq : billed s a k ≤ available s a k :=
    QueryBatch.sound_covered store_valid (by decide : 2 ≤ 10) (by decide) hc hs ha k hk'
  have hp' : 0 < available s a k := by
    apply lt_of_lt_of_le _ hq
    rw [billed_eq s a k hk' hp]
    exact lt_of_lt_of_le hp (Nat.le_add_right _ _)
  rw [reward,if_pos (accepted_of_positive hp')]
  apply Nat.le_sub_of_add_le
  exact (source_bound hs hk' hp).trans
    ((Nat.add_le_add (Nat.mul_le_mul_right (grid k) hq) (le_refl (initialBill s a k))).trans
      (destination_bound hv hs ha hk' hp'))

end
end SquareFreeLists.Actual

