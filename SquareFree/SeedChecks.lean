module

public import SquareFree.Pure
public import SquareFree.Seed
public import SquareFree.Store
public import SquareFree.RowCostActual
public import SquareFree.EchoSpec

@[expose] public section

namespace SquareFreeLists.SeedChecks
open Reversal Transport Graph

/-- Specialise the general rank to the decidable three-letter alphabet. -/
def index (t : List Letter) (x : Letter) : ℕ :=
  if x ∈ t then min 3 (t.reverse.takeWhile (fun z => decide (z ≠ x))).toFinset.card else 3

theorem index_eq (t : List Letter) (x : Letter) : index t x = Ranks.rank t x := by
  unfold index Ranks.rank Ranks.newer
  split_ifs <;> try rfl
  apply congrArg (min 3)
  apply congrArg Finset.card
  ext a
  simp only [List.mem_toFinset]
  have h (f g : Letter → Bool) (he : ∀ i, f i = g i) : t.reverse.takeWhile f =
      t.reverse.takeWhile g := congrArg (fun k => t.reverse.takeWhile k) (funext he)
  apply iff_of_eq
  apply congrArg (fun l : List Letter => a ∈ l)
  apply h
  intro i
  exact congrArg (fun d : Decidable (i ≠ x) => @decide (i ≠ x) d) (Subsingleton.elim _ _)

def initialState (t : List Letter) : State 13 :=
  go ⟨t.length,fun i => match t.reverse[i.val]? with
    | none => 3
    | some z => index t z,fun _ => 0⟩ (3,∅)

theorem state_eq (t : List Letter) : initialState t = Graph.start t := by
  have he : (fun i : Fin 13 => match t.reverse[i.val]? with
      | none => 3
      | some z => index t z) = Ranks.window 13 t := by
    funext i
    unfold Ranks.window Ranks.code
    cases t.reverse[i.val]? <;> simp [index_eq]
  unfold initialState Graph.start
  rw [he]

noncomputable def check (t : List Letter) (k : ℕ) : Bool :=
  let s := initialState t
  decide (seedNumerator Q18.reference PriceSupport.Q22.book t k ≤
    Bank.lane (Bank.row Bank.values (GraphDag.gid s).val) k * Bank.grid k -
      seedCharge (RowCost.filtered PriceRows.tariff) s k (RowCost.weights k))

def histories : List (List Letter) :=
  ((PriceSupport.grow [0,1] 11).map (List.map (Fin.ofNat 3))).filter fun t =>
    decide (t.length < 13 ∧ t.toFinset.card = 3)

theorem histories_count : histories.length = 159 := by decide +kernel

theorem covered {t : List Letter} (ht : Valid t) (hl : t.length < 13)
    (hc : t.toFinset.card = 3) : t ∈ histories := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨_,PriceSupport.valid_mem ht,?_⟩,decide_eq_true ⟨hl,hc⟩⟩
  have he : Fin.ofNat 3 ∘ (Fin.val : Letter → ℕ) = id := by
    funext i
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [List.map_map,he,List.map_id]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
private theorem checked : histories.all (fun t => (List.range 23).all (check t)) = true := by
  decide +kernel

theorem seeds : ∀ t, Valid t → t.length < 13 → t.toFinset.card = 3 →
    ∀ k ≤ Q18.reference.cut, seedNumerator Q18.reference PriceSupport.Q22.book t k ≤
      Bank.lane (Bank.row Bank.values (GraphDag.gid (Graph.start t)).val) k * Bank.grid k -
        seedCharge (RowCost.filtered PriceRows.tariff) (Graph.start t) k
          (Scaling.weightUnits Q18.reference k) := by
  intro t ht hl hc k hk
  have hk' : k < 23 := Nat.lt_succ_of_le (show k ≤ 22 from hk)
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked t (covered ht hl hc)) k
    (List.mem_range.mpr hk')
  simp only [check,decide_eq_true_eq,state_eq,Echo.weights_eq hk'] at h
  exact h

end SquareFreeLists.SeedChecks
