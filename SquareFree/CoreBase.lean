module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.ByContra
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-!
# Do identical three-letter lists minimize the number of square-free words?

Source: Matthieu Rosenfeld, *Avoiding squares over words with lists of size three*,
Section 8, https://arxiv.org/html/2611.26768v1#S8.

A square is a contiguous block consisting of two consecutive copies of the same
nonempty word. For any sequence of three-element lists of allowed letters, Rosenfeld
conjectures that the number of compatible square-free words is at least the number
of ternary square-free words of the same length. Only the letters allowed at each
position are restricted; the lists can overlap in any way.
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

def Good (w : List α) : Prop :=
  ∀ (x u y : List α), u ≠ [] → w ≠ x ++ u ++ u ++ y

noncomputable def words (L : List (Finset α)) : Finset (List α) := by
  classical
  exact L.foldr (fun A W => A.biUnion fun a => W.image (List.cons a)) {[]}

noncomputable def count (L : List (Finset α)) : ℕ := by
  classical
  exact ((words L).filter Good).card

noncomputable def ternary (n : ℕ) : ℕ :=
  count (List.replicate n (Finset.univ : Finset (Fin 3)))

end SquareFreeLists

namespace SquareFreeLists

open Finset

/-- Finite geometric tail for periods strictly above the cutoff. -/
theorem ternary_tail {β : ℝ} (hβ : 1 < β) (b t : ℕ) :
    ∑ q ∈ Ioc b t, (β ^ q)⁻¹ ≤ (β ^ b)⁻¹ / (β - 1) := by
  have hp : 0 < β := by linarith
  have hm : 0 < β - 1 := by linarith
  by_cases h : b ≤ t
  · have heq : ∑ q ∈ Ioc b t, (β ^ q)⁻¹ = ((β ^ b)⁻¹ - (β ^ t)⁻¹) / (β - 1) := by
      induction t, h using Nat.le_induction with
      | base => simp
      | succ t ht ih =>
        rw [sum_Ioc_succ_top ht, ih, pow_succ]
        field_simp
        ring
    rw [heq]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hm.le
  rw [Ioc_eq_empty_of_le (by omega), sum_empty]
  positivity

theorem ternary_iterate {β : ℝ} {W : ℕ → ℝ} {n : ℕ} (hβ : 0 ≤ β)
    (step : ∀ i < n, β * W i ≤ W (i+1)) (r d : ℕ) (h : r+d ≤ n) :
    β^d * W r ≤ W (r+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) hβ).trans (step _ (by omega))

/-- The only deletions at step n+1 are charged at periods q>b, 2q≤n+1. -/
theorem ternary_growth {W : ℕ → ℝ} {b : ℕ} {α β A : ℝ}
    (hβ : 1 < β) (budget : β + ((β^b)⁻¹ / (β-1)) * β ≤ α)
    (start : 0 < W 0)
    (lower : ∀ n, α * W n ≤ W (n+1) + ∑ q ∈ Ioc b ((n+1)/2), W (n+1-q))
    (upper : ∀ n, W (n+1) ≤ A * W n) :
    ∀ n, 0 < W n ∧ β * W n ≤ W (n+1) ∧ W (n+1) ≤ A * W n := by
  have hp : 0 < β := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn : 0 < W n := by
      cases n with
      | zero => exact start
      | succ j =>
        obtain ⟨hx,hy,_⟩ := ih j (by omega)
        exact (mul_pos hp hx).trans_le hy
    refine ⟨hn, ?_, upper n⟩
    have loss : ∑ q ∈ Ioc b ((n+1)/2), W (n+1-q) ≤
        ((β^b)⁻¹ / (β-1)) * (β * W n) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (ternary_tail hβ b ((n+1)/2))
        (mul_pos hp hn).le)
      rw [sum_mul]
      apply sum_le_sum
      intro q hq
      obtain ⟨hq₀,hq₁⟩ := mem_Ioc.mp hq
      have hstep : ∀ j < n, β * W j ≤ W (j+1) := fun j hj => (ih j hj).2.1
      have h := ternary_iterate hp.le hstep (n+1-q) (q-1) (by omega)
      rw [show n+1-q+(q-1) = n by omega] at h
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm, show β^q = β * β^(q-1) by
        calc
          _ = β^((q-1)+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
          _ = _ := pow_succ' .., mul_assoc]
      exact mul_le_mul_of_nonneg_left h hp.le
    linarith [lower n, mul_le_mul_of_nonneg_right budget hn.le]

theorem ternary_budget_36 :
    (130143 / 100000 : ℝ) + (((130143 / 100000 : ℝ)^36)⁻¹ /
      (130143 / 100000 - 1)) * (130143 / 100000) ≤ 1301769 / 1000000 := by
  norm_num

variable {ι : Type*}

/-- The row of words rejected by a period above the automaton cutoff at length n. -/
noncomputable def ternaryError
    (Q : Module.End ℝ (ι → ℝ)) (U : ℕ → (ι → ℝ) →ₗ[ℝ] ℝ) (n : ℕ) :
    (ι → ℝ) →ₗ[ℝ] ℝ :=
  (U (n-1)).comp Q - U n

/-- Analytic assumptions on the transition operator and genuine counting rows.
The nontrivial combinatorial premise is the last bound, applied to any nonnegative test. -/
structure TernaryModel (Q : Module.End ℝ (ι → ℝ))
    (U : ℕ → (ι → ℝ) →ₗ[ℝ] ℝ) (b : ℕ) : Prop where
  monoQ : Monotone Q
  monoU : ∀ n, Monotone (U n)
  error : ∀ n, 0 < n → ∀ x, 0 ≤ x →
    0 ≤ ternaryError Q U n x ∧
    ternaryError Q U n x ≤ ∑ q ∈ Ioc b (n/2), U (n-q) x

variable {Q : Module.End ℝ (ι → ℝ)} {U : ℕ → (ι → ℝ) →ₗ[ℝ] ℝ}
  {b : ℕ} {f : ι → ℝ} {α β A : ℝ}

theorem TernaryModel.growth (model : TernaryModel Q U b)
    (hf : 0 ≤ f) (start : 0 < U 0 f) (hα : α • f ≤ Q f) (hA : Q f ≤ A • f)
    (hβ : 1 < β) (budget : β + ((β^b)⁻¹ / (β-1)) * β ≤ α) :
    ∀ n, 0 < U n f ∧ β * U n f ≤ U (n+1) f ∧ U (n+1) f ≤ A * U n f := by
  apply ternary_growth (W := fun n => U n f) hβ budget start
  · intro n
    have e := (model.error (n+1) (by omega) f hf).2
    change U n (Q f) - U (n+1) f ≤ _ at e
    have a := model.monoU n hα
    rw [map_smul, smul_eq_mul] at a
    exact a.trans (by linarith)
  · intro n
    have e := (model.error (n+1) (by omega) f hf).1
    change 0 ≤ U n (Q f) - U (n+1) f at e
    have a := model.monoU n hA
    rw [map_smul, smul_eq_mul] at a
    exact (sub_nonneg.mp e).trans a

/-- The normalization of the uniform certificate, at b=36. -/
theorem TernaryModel.growth36 (model : TernaryModel Q U 36)
    (hf : 0 ≤ f) (start : 0 < U 0 f)
    (hα : (1301769 / 1000000 : ℝ) • f ≤ Q f)
    (hA : Q f ≤ (130177 / 100000 : ℝ) • f) :
    let W := fun n => U n f / (6 * 40956113984280)
    ∀ n, 0 < W n ∧ (130143 / 100000) * W n ≤ W (n+1) ∧
      W (n+1) ≤ (130177 / 100000) * W n := by
  intro W n
  obtain ⟨h₀,h₁,h₂⟩ := model.growth hf start hα hA (by norm_num) ternary_budget_36 n
  dsimp [W]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h₁ (by positivity)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h₂ (by positivity)

/-- Unroll any signed test vector. The row after m backward steps occurs first. -/
theorem ternary_unroll (Q : Module.End ℝ (ι → ℝ)) (U : ℕ → (ι → ℝ) →ₗ[ℝ] ℝ)
    (x : ι → ℝ) (n m : ℕ) (_hm : m ≤ n) :
    U n x = U (n-m) ((Q^m) x) - ∑ j ∈ range m, ternaryError Q U (n-j) ((Q^j) x) := by
  let a := fun j : ℕ => U (n-j) ((Q^j) x)
  have h : ∑ j ∈ range m, ternaryError Q U (n-j) ((Q^j) x) = a m - a 0 := by
    rw [← sum_range_sub a m]
    apply sum_congr rfl
    intro j _
    dsimp [a, ternaryError]
    rw [pow_succ', Module.End.mul_apply, Nat.sub_sub]
  rw [h]
  simp [a, Module.End.one_apply]

/-- Index i is j+l in the signed comparison, so no negative indices are needed. -/
noncomputable def ternaryGap (Q : Module.End ℝ (ι → ℝ)) (f I : ι → ℝ)
    (d : ℝ) (l i : ℕ) : ι → ℝ :=
  d • (Q^i) I - if l ≤ i then (Q^(i-l)) f else 0

theorem ternary_signed_unroll (Q : Module.End ℝ (ι → ℝ))
    (U : ℕ → (ι → ℝ) →ₗ[ℝ] ℝ) (f I : ι → ℝ) (d : ℝ) (l k m : ℕ) (hm : m ≤ k) :
    d * U (k+l) I - U k f =
      U (k-m) (ternaryGap Q f I d l (l+m)) -
      ∑ i ∈ range (l+m), ternaryError Q U (k+l-i) (ternaryGap Q f I d l i) := by
  have hsum :
      ∑ i ∈ range (l+m), ternaryError Q U (k+l-i) (ternaryGap Q f I d l i) =
        d * (∑ i ∈ range (l+m), ternaryError Q U (k+l-i) ((Q^i) I)) -
          ∑ j ∈ range m, ternaryError Q U (k-j) ((Q^j) f) := by
    simp only [ternaryGap, map_sub, map_smul, smul_eq_mul, sum_sub_distrib, mul_sum]
    congr 1
    rw [sum_range_add]
    have hzero : (∑ i ∈ range l, ternaryError Q U (k+l-i)
        (if l ≤ i then (Q^(i-l)) f else 0)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [if_neg (not_le.mpr (mem_range.mp hi)), map_zero]
    rw [hzero, zero_add]
    apply sum_congr rfl
    intro i _
    rw [if_pos (by omega), Nat.add_sub_cancel_left, show k+l-(l+i)=k-i by omega]
  rw [hsum, ternary_unroll Q U I (k+l) (l+m) (by omega), ternary_unroll Q U f k m hm,
      show k+l-(l+m)=k-m by omega]
  simp only [ternaryGap, if_pos (Nat.le_add_right l m), Nat.add_sub_cancel_left,
    map_sub, map_smul, smul_eq_mul]
  ring

theorem TernaryModel.monoPower (model : TernaryModel Q U b) (m : ℕ) :
    Monotone (Q ^ m : Module.End ℝ (ι → ℝ)) := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact monotone_id
  | succ m ih =>
    intro x y h
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    exact model.monoQ (ih h)

theorem TernaryModel.powerBound (model : TernaryModel Q U b)
    (hA : Q f ≤ A • f) (hA₀ : 0 ≤ A) (n m : ℕ) :
    U n ((Q^m) f) ≤ A^m * U n f := by
  induction m with
  | zero => simp [Module.End.one_apply]
  | succ m ih =>
    have h := model.monoU n (model.monoPower m hA)
    rw [map_smul, map_smul, smul_eq_mul] at h
    rw [pow_succ, Module.End.mul_apply, pow_succ', mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left ih hA₀)

theorem TernaryModel.omitError (model : TernaryModel Q U b)
    {x : ι → ℝ} (hx : 0 ≤ x) (n m : ℕ) :
    U (n+m) x ≤ U n ((Q^m) x) := by
  rw [ternary_unroll Q U x (n+m) m (by omega), Nat.add_sub_cancel]
  apply sub_le_self
  apply sum_nonneg
  intro j hj
  have h := model.monoPower j hx
  rw [map_zero] at h
  exact (model.error _ (by have := mem_range.mp hj; omega) _ h).1

/-- The positive part is taken before applying any further power of Q. -/
noncomputable def ternaryPlus (x : ι → ℝ) : ι → ℝ := fun a => max (x a) 0

theorem ternaryPlus_nonneg (x : ι → ℝ) : 0 ≤ ternaryPlus x :=
  fun _ => le_max_right _ _

/-- Accumulated positive error. Both the time and truncation indices include the
history length l. Thus this is D⁺ at time t-l when p=M+l. -/
noncomputable def ternaryAccum (Q : Module.End ℝ (ι → ℝ))
    (g : ℕ → ι → ℝ) (p t : ℕ) : ι → ℝ :=
  ∑ i ∈ range p, if i ≤ t then (Q^(t-i)) (ternaryPlus (g i)) else 0

theorem TernaryModel.evalNonneg (model : TernaryModel Q U b) (n t : ℕ)
    (x : ι → ℝ) : 0 ≤ U n ((Q^t) (ternaryPlus x)) := by
  have h := model.monoU n (model.monoPower t (ternaryPlus_nonneg x))
  simpa only [map_zero] using h

theorem TernaryModel.errTerm (model : TernaryModel Q U b)
    {n i T : ℕ} (hi : i < n) (hit : i ≤ T) (x : ι → ℝ) :
    ternaryError Q U (n-i) x ≤ ∑ q ∈ Ioc b (n/2),
      U (n-q-min T (n-q)) (if i ≤ min T (n-q) then
        (Q^(min T (n-q)-i)) (ternaryPlus x) else 0) := by
  have hp := ternaryPlus_nonneg x
  have hsup : x ≤ ternaryPlus x := fun _ => le_max_left _ _
  have hdiff : 0 ≤ ternaryPlus x - x := fun a => sub_nonneg.mpr (hsup a)
  have e := (model.error (n-i) (by omega) _ hdiff).1
  rw [map_sub] at e
  apply (sub_nonneg.mp e).trans
  apply (model.error (n-i) (by omega) _ hp).2.trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (s := Ioc b ((n-i)/2)) (Ioc_subset_Ioc le_rfl (by omega)) ?_)
  · apply sum_le_sum
    intro q hq
    obtain ⟨_,hq⟩ := mem_Ioc.mp hq
    let t := min T (n-q)
    have hit' : i ≤ t := by dsimp [t]; omega
    rw [if_pos hit', show n-i-q = n-q-t+(t-i) by dsimp [t]; omega]
    exact model.omitError hp _ _
  · intro q _ _
    split
    · exact model.evalNonneg _ _ _
    · rw [map_zero]

/-- Regrouping all errors with the same period q at one earlier row. -/
theorem TernaryModel.regroup (model : TernaryModel Q U b)
    (g : ℕ → ι → ℝ) {n m p T : ℕ} (hm : m ≤ n) (hp : m ≤ p) (ht : p ≤ T) :
    ∑ i ∈ range m, ternaryError Q U (n-i) (g i) ≤
      ∑ q ∈ Ioc b (n/2), U (n-q-min T (n-q))
        (ternaryAccum Q g p (min T (n-q))) := by
  have h := sum_le_sum (s := range m) (fun i hi =>
    model.errTerm (n := n) (i := i) (T := T) (by have := mem_range.mp hi; omega)
      (by have := mem_range.mp hi; omega) (g i))
  rw [sum_comm] at h
  apply h.trans
  apply sum_le_sum
  intro q _
  rw [ternaryAccum, map_sum]
  apply sum_le_sum_of_subset_of_nonneg (range_mono hp)
  intro i _ _
  split
  · exact model.evalNonneg _ _ _
  · rw [map_zero]

theorem TernaryModel.discount (model : TernaryModel Q U b)
    (hβ : 1 < β) (ha : β ≤ A) (hA : Q f ≤ A • f)
    (pos : ∀ n, 0 < U n f) (step : ∀ n, β * U n f ≤ U (n+1) f)
    {r t q k T : ℕ} (eq : r+t+q=k) (ht : t ≤ T) :
    U r ((Q^t) f) ≤ (β^q)⁻¹ * ((A/β)^T * U k f) := by
  have hb : 0 < β := by linarith
  have ha₀ : 0 < A := hb.trans_le ha
  have hiter : β^(t+q) * U r f ≤ U k f := by
    have hx : r+(t+q) = k := by omega
    simpa only [hx] using ternary_iterate (W := fun n => U n f) (n := k) hb.le
      (fun j _ => step j) r (t+q) hx.le
  calc
    _ ≤ A^t * U r f := model.powerBound hA ha₀.le r t
    _ = (β^q)⁻¹ * ((A/β)^t * (β^(t+q) * U r f)) := by
      rw [div_pow,pow_add]
      field_simp
    _ ≤ (β^q)⁻¹ * ((A/β)^t * U k f) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hiter (by positivity))
        (by positivity)
    _ ≤ _ := by
      have h₁ : 1 ≤ A / β := (one_le_div hb).mpr ha
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ ht) (pos k).le) (by positivity)

/-- Finite hypotheses for one sign of the accumulated error.
At horizon T the comparison is pointwise. Earlier comparisons use only row zero. -/
structure TernaryErrorBound (Q : Module.End ℝ (ι → ℝ)) (U : ℕ → (ι → ℝ) →ₗ[ℝ] ℝ)
    (f : ι → ℝ) (g : ℕ → ι → ℝ) (b l M T : ℕ) (P : ℝ) : Prop where
  nonneg : 0 ≤ P
  full : ternaryAccum Q g (l+M) (l+T) ≤ P • (Q^T) f
  early : ∀ t, b < t → t < l+T →
    U 0 (ternaryAccum Q g (l+M) t) ≤ P * U 0 ((Q^(t-l)) f)

theorem TernaryModel.errorBound (model : TernaryModel Q U b)
    (hβ : 1 < β) (ha : β ≤ A) (hA : Q f ≤ A • f)
    (pos : ∀ n, 0 < U n f) (step : ∀ n, β * U n f ≤ U (n+1) f)
    {g : ℕ → ι → ℝ} {l M T m k : ℕ} {P : ℝ} (hl : l ≤ b)
    (hm : m ≤ k) (hmM : m ≤ M) (hMT : M ≤ T)
    (cert : TernaryErrorBound Q U f g b l M T P) :
    ∑ i ∈ range (l+m), ternaryError Q U (k+l-i) (g i) ≤
      ((β^b)⁻¹ / (β-1)) * (P * ((A/β)^T * U k f)) := by
  have hb : 0 < β := by linarith
  have ha₀ : 0 < A := hb.trans_le ha
  have hP := cert.nonneg
  have hk := pos k
  apply (model.regroup g (p := l+M) (T := l+T) (by omega) (by omega) (by omega)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (ternary_tail hβ b ((k+l)/2)) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro q hq
  obtain ⟨hq₀,hq₁⟩ := mem_Ioc.mp hq
  let t := min (l+T) (k+l-q)
  let r := k+l-q-t
  have heq : r+(t-l)+q = k := by dsimp [r,t]; omega
  have hw : U r (ternaryAccum Q g (l+M) t) ≤ P * U r ((Q^(t-l)) f) := by
    by_cases h : t = l+T
    · rw [h, Nat.add_sub_cancel_left]
      have h' := model.monoU r cert.full
      rwa [map_smul, smul_eq_mul] at h'
    · have hr : r = 0 := by dsimp [r,t] at *; omega
      rw [hr]
      exact cert.early t (by dsimp [t] at *; omega) (by dsimp [t] at *; omega)
  apply hw.trans
  apply (mul_le_mul_of_nonneg_left
    (model.discount hβ ha hA pos step (T := T) heq (by dsimp [t]; omega)) hP).trans
  exact le_of_eq (mul_left_comm _ _ _)

/-- Upper bound for the main signed term, in one direction.
For the lower direction use -g with coefficient 1-L. -/
structure TernaryMainBound (Q : Module.End ℝ (ι → ℝ)) (U : ℕ → (ι → ℝ) →ₗ[ℝ] ℝ)
    (f : ι → ℝ) (g : ℕ → ι → ℝ) (l K M : ℕ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  full : g (l+M) ≤ C • (Q^M) f
  early : ∀ j, K ≤ j → j < M → U 0 (g (l+j)) ≤ C * U 0 ((Q^j) f)

theorem TernaryModel.mainBound (model : TernaryModel Q U b)
    (hβ : 1 < β) (ha : β ≤ A) (hA : Q f ≤ A • f)
    (pos : ∀ n, 0 < U n f) (step : ∀ n, β * U n f ≤ U (n+1) f)
    {g : ℕ → ι → ℝ} {l K M k : ℕ} {C : ℝ} (hk : K ≤ k)
    (cert : TernaryMainBound Q U f g l K M C) :
    U (k-min M k) (g (l+min M k)) ≤ C * ((A/β)^M * U k f) := by
  let m := min M k
  have hw : U (k-m) (g (l+m)) ≤ C * U (k-m) ((Q^m) f) := by
    by_cases h : M ≤ k
    · have hx := model.monoU (k-M) cert.full
      rw [map_smul, smul_eq_mul] at hx
      rwa [show m=M by exact min_eq_left h]
    · rw [show m=k by exact min_eq_right (by omega), Nat.sub_self]
      exact cert.early k hk (by omega)
  apply hw.trans
  apply mul_le_mul_of_nonneg_left _ cert.nonneg
  simpa only [pow_zero, inv_one, one_mul] using
    model.discount hβ ha hA pos step (r := k-m) (t := m) (q := 0) (k := k) (T := M)
      (by dsimp [m]; omega) (by dsimp [m]; omega)

/-- The four finite comparisons in the uniform ternary certificate. -/
structure TernaryCertificate (Q : Module.End ℝ (ι → ℝ))
    (U : ℕ → (ι → ℝ) →ₗ[ℝ] ℝ) (f I : ι → ℝ) (b l K M T : ℕ) (d L H P N : ℝ) : Prop where
  lower : TernaryMainBound Q U f (-(ternaryGap Q f I d l)) l K M (1-L)
  upper : TernaryMainBound Q U f (ternaryGap Q f I d l) l K M (H-1)
  positive : TernaryErrorBound Q U f (ternaryGap Q f I d l) b l M T P
  negative : TernaryErrorBound Q U f (-(ternaryGap Q f I d l)) b l M T N

/-- From finite data to the uniform continuation interval. The reversal identity for
a history is 6 F(s,k) = U (k+l) I. The normalizing weight is U k f / (6 R). -/
theorem TernaryModel.continuation (model : TernaryModel Q U b)
    (hf : 0 ≤ f) (start : 0 < U 0 f) (hα : α • f ≤ Q f) (hA : Q f ≤ A • f)
    (hβ : 1 < β) (ha : β ≤ A) (budget : β + ((β^b)⁻¹ / (β-1)) * β ≤ α)
    {I : ι → ℝ} {l K M T : ℕ} {d L H P N R : ℝ}
    (hl : l ≤ b) (hMT : M ≤ T) (hd : 0 < d) (hR : 0 < R)
    (cert : TernaryCertificate Q U f I b l K M T d L H P N)
    {k : ℕ} (hk : K ≤ k) :
    let J := ((β^b)⁻¹ / (β-1)) * (A/β)^T
    let F := U (k+l) I / 6
    let W := U k f / (6*R)
    (R/d) * (1 - (1-L)*(A/β)^M - P*J) ≤ F/W ∧
      F/W ≤ (R/d) * (1 + (H-1)*(A/β)^M + N*J) := by
  intro J F W
  have growth := model.growth hf start hα hA hβ budget
  have pos := fun n => (growth n).1
  have step := fun n => (growth n).2.1
  have hlo := model.mainBound hβ ha hA pos step hk cert.lower
  have hhi := model.mainBound hβ ha hA pos step hk cert.upper
  have ep := model.errorBound hβ ha hA pos step hl (min_le_right M k) (min_le_left M k)
    hMT cert.positive
  have en := model.errorBound hβ ha hA pos step hl (min_le_right M k) (min_le_left M k)
    hMT cert.negative
  simp only [Pi.neg_apply, map_neg, sum_neg_distrib] at hlo en
  have e := ternary_signed_unroll Q U f I d l k (min M k) (min_le_right M k)
  have hk₀ := pos k
  have hnorm : F / W = (R/d) * (d * U (k+l) I / U k f) := by
    dsimp [F,W]
    field_simp
  rw [hnorm]
  dsimp [J]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (div_nonneg hR.le hd.le)
    rw [le_div_iff₀ hk₀]
    linarith only [e, hlo, ep]
  · apply mul_le_mul_of_nonneg_left _ (div_nonneg hR.le hd.le)
    rw [div_le_iff₀ hk₀]
    linarith only [e, hhi, en]

/-- Before length 2(b+1) the automaton gives the true count for every nonnegative
terminal test, including the weight and each fixed-history indicator. -/
theorem TernaryModel.short (model : TernaryModel Q U b)
    {x : ι → ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≤ 2*b+1) :
    U n x = U 0 ((Q^n) x) := by
  rw [ternary_unroll Q U x n n le_rfl, Nat.sub_self]
  have hz : ∑ j ∈ range n, ternaryError Q U (n-j) ((Q^j) x) = 0 := by
    apply sum_eq_zero
    intro j hj
    have h := model.monoPower j hx
    rw [map_zero] at h
    obtain ⟨hnonneg, hle⟩ := model.error (n-j) (by have := mem_range.mp hj; omega) _ h
    rw [Ioc_eq_empty_of_le (by omega), sum_empty] at hle
    exact le_antisymm hle hnonneg
  rw [hz, sub_zero]

/-- Exact specialization to the constants and dimensions used by the certificate. -/
theorem TernaryModel.continuation36 (model : TernaryModel Q U 36)
    (hf : 0 ≤ f) (start : 0 < U 0 f)
    (hα : (1301769 / 1000000 : ℝ) • f ≤ Q f)
    (hA : Q f ≤ (130177 / 100000 : ℝ) • f)
    {I : ι → ℝ} {l k : ℕ} {d L H P N F : ℝ} (hl : l ≤ 13) (hd : 0 < d)
    (cert : TernaryCertificate Q U f I 36 l 50 84 100 d L H P N)
    (hk : 50 ≤ k) (reversal : 6 * F = U (k+l) I) :
    let W := U k f / (6 * 40956113984280)
    let β : ℝ := 130143 / 100000
    let A : ℝ := 130177 / 100000
    let J := ((β^36)⁻¹ / (β-1)) * (A/β)^100
    (40956113984280/d) * (1 - (1-L)*(A/β)^84 - P*J) ≤ F/W ∧
      F/W ≤ (40956113984280/d) * (1 + (H-1)*(A/β)^84 + N*J) := by
  have eq : F = U (k+l) I / 6 := by linarith
  rw [eq]
  exact model.continuation hf start hα hA (by norm_num) (by norm_num) ternary_budget_36
    (by omega) (by decide) hd (by norm_num) cert hk

end SquareFreeLists



namespace SquareFreeLists

open Finset

/-- Geometric mass of disjoint intervals indexed by their left endpoints.
The summand is the difference of two tails, so arbitrary gaps cause no loss. -/
theorem disjoint_mass {β : ℝ} (hβ : 1 < β) (Q : Finset ℕ) (len : ℕ → ℕ) (m : ℕ)
    (start : ∀ q ∈ Q, m ≤ q)
    (sep : ∀ q ∈ Q, ∀ r ∈ Q, q < r → q + len q ≤ r) :
    ∑ q ∈ Q, ((β ^ q)⁻¹ - (β ^ (q + len q))⁻¹) ≤ (β ^ m)⁻¹ := by
  have hp : 0 < β := by linarith
  induction Q using Finset.strongInductionOn generalizing m with
  | _ Q ih =>
    by_cases he : Q.Nonempty
    · let a := Q.min' he
      have ha : a ∈ Q := min'_mem _ _
      have hrest : ∀ r ∈ Q.erase a, a + len a ≤ r := by
        intro r hr
        obtain ⟨hne, hr⟩ := mem_erase.mp hr
        exact sep a ha r hr (lt_of_le_of_ne (min'_le Q r hr) (Ne.symm hne))
      have hind := ih (Q.erase a) (erase_ssubset ha) (a + len a) hrest
        (fun q hq r hr => sep q (mem_of_mem_erase hq) r (mem_of_mem_erase hr))
      rw [← Finset.add_sum_erase _ _ ha]
      have horder : (β ^ a)⁻¹ ≤ (β ^ m)⁻¹ :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hβ.le (start a ha)) |>
          (by simpa only [one_div] using ·)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, sum_empty]
      positivity

/-- Second payments at a common prefix are made from a single budget. -/
theorem second_budget {β B : ℝ} (hβ : 1 < β) (hB : 0 ≤ B)
    (Q : Finset ℕ) (len : ℕ → ℕ) (m : ℕ)
    (start : ∀ q ∈ Q, m ≤ q)
    (sep : ∀ q ∈ Q, ∀ r ∈ Q, q < r → q + len q ≤ r) :
    ∑ q ∈ Q, B * (β ^ m / β ^ q) * (1 - (β ^ len q)⁻¹) ≤ B := by
  have hp : 0 < β := by linarith
  calc
    _ = (B * β ^ m) * ∑ q ∈ Q, ((β ^ q)⁻¹ - (β ^ (q + len q))⁻¹) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [pow_add]
      field_simp
    _ ≤ (B * β ^ m) * (β ^ m)⁻¹ :=
      mul_le_mul_of_nonneg_left (disjoint_mass hβ Q len m start sep) (by positivity)
    _ = B := by field_simp

/-- Split a capped first error between the echo and the earlier fresh edge.
Here u, v are the weights of the two prefix horizons and w the terminal weight. -/
theorem cover_by_two {β ρ M u v w : ℝ} (hβ : 1 < β) (hρ : 0 ≤ ρ) (hw : 0 ≤ w)
    (q r h m l : ℕ) (hhq : h ≤ q) (hhm : h ≤ m)
    (hu : β ^ (q+r) * w ≤ u) (hv : β ^ (q-h) * w ≤ v) :
    M * w ≤
      u / β ^ (q+r) * max (M - ρ * β ^ (m-h) * (1 - (β ^ l)⁻¹)) 0 +
      ρ * v * (β ^ m / β ^ q) * (1 - (β ^ l)⁻¹) := by
  have hp : 0 < β := by linarith
  have hfac : 0 ≤ 1 - (β ^ l)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hβ.le))
  have hfirst : w ≤ u / β ^ (q+r) :=
    (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have hpowers : β ^ (m-h) = β ^ (q-h) * (β ^ m / β ^ q) := by
    rw [← mul_div_assoc, eq_div_iff (by positivity), ← pow_add, ← pow_add,
      show m - h + q = q - h + m by omega]
  have hsecond : ρ * β ^ (m-h) * (1 - (β ^ l)⁻¹) * w ≤
      ρ * v * (β ^ m / β ^ q) * (1 - (β ^ l)⁻¹) := by
    rw [hpowers]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hρ)
        (show 0 ≤ β ^ m / β ^ q by positivity)) hfac)
    exact le_of_eq (by ring)
  have hleft := mul_le_mul_of_nonneg_left
    (le_max_left (M - ρ * β ^ (m-h) * (1 - (β ^ l)⁻¹)) (0:ℝ)) hw
  have hright := mul_le_mul_of_nonneg_right hfirst
    (le_max_right (M - ρ * β ^ (m-h) * (1 - (β ^ l)⁻¹)) (0:ℝ))
  linarith only [hleft, hright, hsecond]

end SquareFreeLists

namespace SquareFreeLists
open OMA.S_square_free_words_from_three_letter_lists
variable {α : Type} {n : ℕ}

/-- The block definition and the indexed definition exclude the same squares. -/
theorem good_ofFn_iff (w : Fin n → α) :
    Good (List.ofFn w) ↔ SquareFree w := by
  constructor
  · intro hg a m hm ha
    by_contra! he
    let r := (List.ofFn w).drop a
    have hr : r.length = n - a := by simp [r]
    have hu : (r.take m).length = m := by rw [List.length_take]; omega
    have hv : ((r.drop m).take m).length = m := by
      rw [List.length_take,List.length_drop]; omega
    have eq : r.take m = (r.drop m).take m := by
      apply List.ext_getElem (hu.trans hv.symm)
      intro j hj hj'
      simp only [r,List.drop_drop,List.getElem_take,List.getElem_drop,List.getElem_ofFn]
      exact he ⟨j,by omega⟩
    apply hg ((List.ofFn w).take a) (r.take m) ((r.drop m).drop m)
    · intro e
      simp [e] at hu
      omega
    rw [List.append_assoc,List.append_assoc]
    have htail : r.take m ++ (r.drop m).drop m = r.drop m := by
      rw [eq,List.take_append_drop]
    rw [htail,List.take_append_drop]
    exact (List.take_append_drop a (List.ofFn w)).symm
  intro hs x u y hu e
  have hlen := congrArg List.length e
  simp only [List.length_ofFn,List.length_append] at hlen
  obtain ⟨j,hj⟩ := hs x.length u.length (List.length_pos_of_ne_nil hu) (by omega)
  rw [List.append_assoc,List.append_assoc] at e
  have read (v : List α) (ev : List.ofFn w = v) (i : ℕ) (hi : i < n) :
      w ⟨i,hi⟩ = v[i]'(by rw [← ev,List.length_ofFn]; exact hi) := by
    subst v
    simp
  apply hj
  rw [read _ e (x.length + j.val) (by omega),
    read _ e (x.length + u.length + j.val) (by omega)]
  rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega),
    List.getElem_append_right (by omega), List.getElem_append_right (by omega),
    List.getElem_append_left (by omega)]
  congr 1
  omega

/-- Independent list choices are exactly the words generated by the fold. -/
theorem mem_words_ofFn_iff (L : Fin n → Finset α) (w : List α) :
    w ∈ words (List.ofFn L) ↔
      ∃ f : (i : Fin n) → ↥(L i), List.ofFn (fun i => (f i).val) = w := by
  classical
  induction n generalizing w with
  | zero =>
    constructor
    · intro h
      simp [words] at h
      exact ⟨fun i => Fin.elim0 i, by simp [h]⟩
    rintro ⟨f,rfl⟩
    simp [words]
  | succ m ih =>
    rw [List.ofFn_succ]
    change w ∈ (L 0).biUnion (fun a =>
      (words (List.ofFn (fun i : Fin m => L i.succ))).image (List.cons a)) ↔ _
    constructor
    · intro h
      obtain ⟨a,ha,h'⟩ := Finset.mem_biUnion.mp h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h'
      obtain ⟨f,rfl⟩ := (ih _ v).mp hv
      refine ⟨Fin.cons (α := fun i => ↥(L i)) ⟨a,ha⟩ f,?_⟩
      rw [List.ofFn_succ]
      simp
    rintro ⟨f,rfl⟩
    rw [List.ofFn_succ]
    refine Finset.mem_biUnion.mpr ⟨_,(f 0).property,Finset.mem_image.mpr ⟨_,?_,rfl⟩⟩
    exact (ih _ _).mpr ⟨fun i => f i.succ,rfl⟩

theorem count_ofFn (L : Fin n → Finset α) :
    count (List.ofFn L) = listCount L := by
  classical
  unfold count listCount
  symm
  apply Finset.card_bij (fun f _ => List.ofFn (fun i => (f i).val))
  · intro f hf
    exact Finset.mem_filter.mpr ⟨(mem_words_ofFn_iff L _).mpr ⟨f,rfl⟩,
      (good_ofFn_iff _).mpr (Finset.mem_filter.mp hf).2⟩
  · intro f _ g _ e
    funext i
    exact Subtype.ext (congrFun (List.ofFn_injective e) i)
  intro w hw
  obtain ⟨hw,hg⟩ := Finset.mem_filter.mp hw
  obtain ⟨f,rfl⟩ := (mem_words_ofFn_iff L w).mp hw
  exact ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(good_ofFn_iff _).mp hg⟩,rfl⟩

theorem ternary_eq_ternaryCount (n : ℕ) : ternary n = ternaryCount n := by
  classical
  unfold ternary
  rw [← List.ofFn_const, count_ofFn]
  unfold listCount ternaryCount
  apply Finset.card_bij (fun f _ i => (f i).val)
  · intro f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hf).2⟩
  · intro f _ g _ e
    funext i
    exact Subtype.ext (congrFun e i)
  intro f hf
  exact ⟨fun i => ⟨f i,Finset.mem_univ _⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hf).2⟩,rfl⟩

theorem comparison_of_lists
    (h : ∀ (α : Type) (L : List (Finset α)),
      (∀ A ∈ L, A.card = 3) → ternary L.length ≤ count L) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (α : Type) (L : Fin n → Finset α),
      (∀ i, (L i).card = 3) → ternaryCount n ≤ listCount L := by
  intro n _ α L hL
  rw [← ternary_eq_ternaryCount,← count_ofFn]
  simpa only [List.length_ofFn] using h α (List.ofFn L) (by
    intro A hA
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
    exact hL i)

end SquareFreeLists

namespace SquareFreeLists
open Finset
open scoped Classical
variable {α : Type}

noncomputable def nonemptyPrefixes (u : List α) : Finset (List α) :=
  u.inits.toFinset.erase []

theorem mem_nonemptyPrefixes {u v : List α} :
    v ∈ nonemptyPrefixes u ↔ v ≠ [] ∧ v <+: u := by
  simp [nonemptyPrefixes, List.mem_inits]

private lemma treePrefixes (u : List α) (a : α) :
    nonemptyPrefixes (u ++ [a]) = insert (u ++ [a]) (nonemptyPrefixes u) := by
  ext v
  simp [nonemptyPrefixes, List.inits_append]
  by_cases h : v = u ++ [a]
  · simp [h]
  · simp [h]

private lemma treeWordsCons (A : Finset α) (R : List (Finset α)) :
    words (A :: R) = A.biUnion fun a => (words R).image (List.cons a) := rfl

private lemma treeSnoc {P : List (Finset α)} {A : Finset α} {u : List α} {a : α}
    (hu : u ∈ words P) (ha : a ∈ A) : u ++ [a] ∈ words (P ++ [A]) := by
  induction P generalizing u with
  | nil =>
    have : u = [] := mem_singleton.mp hu
    subst u
    rw [List.nil_append, treeWordsCons]
    exact mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨[], mem_singleton_self _, rfl⟩⟩
  | cons C P ih =>
    rw [treeWordsCons] at hu
    obtain ⟨c, hc, h⟩ := mem_biUnion.mp hu
    obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    rw [List.cons_append, treeWordsCons]
    exact mem_biUnion.mpr ⟨c, hc, mem_image.mpr ⟨v ++ [a], ih hv, rfl⟩⟩

/-- The full set of first errors passing the filter, before pruning. -/
noncomputable def firstErrors (L : List (Finset α)) (keep : List α → Prop) :
    Finset (List α) :=
  (L.inits.toFinset.biUnion words).filter fun b =>
    keep b ∧ ¬Good b ∧ ∃ P A R u a,
      L = P ++ A :: R ∧ u ∈ words P ∧ Good u ∧ a ∈ A ∧ b = u ++ [a]

theorem mem_firstErrors {L : List (Finset α)} {keep : List α → Prop} {b : List α} :
    b ∈ firstErrors L keep ↔ keep b ∧ ¬Good b ∧ ∃ P A R u a,
      L = P ++ A :: R ∧ u ∈ words P ∧ Good u ∧ a ∈ A ∧ b = u ++ [a] := by
  rw [firstErrors, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨_, _, P, A, R, u, a, rfl, hu, _, ha, rfl⟩ := h
  refine mem_biUnion.mpr ⟨P ++ [A], ?_, treeSnoc hu ha⟩
  rw [List.mem_toFinset, List.mem_inits]
  exact ⟨R, by simp⟩

noncomputable def leafCount (u : List α) (R : List (Finset α)) : ℝ :=
  ((words R).filter fun v => Good (u ++ v)).card

private lemma leafCount_step (u : List α) (A : Finset α) (R : List (Finset α)) :
    leafCount u (A :: R) = ∑ a ∈ A, leafCount (u ++ [a]) R := by
  unfold leafCount
  rw [treeWordsCons, filter_biUnion, card_biUnion, Nat.cast_sum]
  · apply sum_congr rfl
    intro a _
    rw [filter_image, card_image_of_injective _ List.cons_injective]
    simp
  · intro a _ b _ hne
    apply disjoint_left.mpr
    intro v ha hb
    obtain ⟨s, _, rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    obtain ⟨t, _, ht⟩ := mem_image.mp (mem_filter.mp hb).1
    exact hne (List.cons.inj ht).1.symm

/-- Credit earmarked for descendants of v by the edges through u. -/
noncomputable def treeCredit (B : Finset (List α)) (charge : List α → List α → ℝ)
    (u v : List α) : ℝ :=
  ∑ b ∈ B with v <+: b, ∑ t ∈ nonemptyPrefixes u, charge b t

private lemma treeCredit_nn {B : Finset (List α)} {charge : List α → List α → ℝ}
    (hn : ∀ b ∈ B, ∀ t ∈ nonemptyPrefixes b, 0 ≤ charge b t) {u v : List α}
    (hu : u <+: v) : 0 ≤ treeCredit B charge u v := by
  apply sum_nonneg
  intro b hb
  obtain ⟨hb, hv⟩ := mem_filter.mp hb
  apply sum_nonneg
  intro t ht
  obtain ⟨hne, htu⟩ := mem_nonemptyPrefixes.mp ht
  exact hn b hb t (mem_nonemptyPrefixes.mpr ⟨hne, (htu.trans hu).trans hv⟩)

private lemma treeCredit_step (B : Finset (List α)) (charge : List α → List α → ℝ)
    (u : List α) (a : α) :
    treeCredit B charge (u ++ [a]) (u ++ [a]) = treeCredit B charge u (u ++ [a]) +
      ∑ b ∈ B with u ++ [a] <+: b, charge b (u ++ [a]) := by
  unfold treeCredit
  rw [← sum_add_distrib, treePrefixes]
  apply sum_congr rfl
  intro b _
  rw [sum_insert, add_comm]
  intro h
  have := (mem_nonemptyPrefixes.mp h).2.length_le
  simp at this

private lemma treeCredit_split {B : Finset (List α)} {charge : List α → List α → ℝ}
    (hn : ∀ b ∈ B, ∀ t ∈ nonemptyPrefixes b, 0 ≤ charge b t)
    (u : List α) (A : Finset α) :
    (∑ a ∈ A, treeCredit B charge u (u ++ [a])) ≤ treeCredit B charge u u := by
  simp only [treeCredit, sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro b hb
  by_cases h : ∃ a ∈ A, u ++ [a] <+: b
  · obtain ⟨a, ha, hp⟩ := h
    rw [sum_eq_single_of_mem a ha, if_pos hp, if_pos ((List.prefix_append u [a]).trans hp)]
    intro c _ hne
    apply if_neg
    intro hc
    have e : u ++ [c] = u ++ [a] := by
      have h₁ := List.prefix_iff_eq_take.mp hc
      have h₂ := List.prefix_iff_eq_take.mp hp
      simp only [List.length_append, List.length_singleton] at h₁ h₂
      exact h₁.trans h₂.symm
    exact hne (by simpa using e)
  · rw [sum_eq_zero (fun a ha => if_neg (fun hp => h ⟨a, ha, hp⟩))]
    split
    · rename_i hu
      apply sum_nonneg
      intro t ht
      obtain ⟨hne, htu⟩ := mem_nonemptyPrefixes.mp ht
      exact hn b hb t (mem_nonemptyPrefixes.mpr ⟨hne, htu.trans hu⟩)
    · exact le_rfl

/-- Non-root edges strictly above the given node. -/
noncomputable def properPrefixes (b : List α) : Finset (List α) :=
  (nonemptyPrefixes b).erase b

theorem mem_properPrefixes {b t : List α} :
    t ∈ properPrefixes b ↔ t ≠ b ∧ t ≠ [] ∧ t <+: b := by
  rw [properPrefixes, mem_erase, mem_nonemptyPrefixes]

theorem properPrefixes_snoc (u : List α) (a : α) :
    properPrefixes (u ++ [a]) = nonemptyPrefixes u := by
  rw [properPrefixes, treePrefixes, erase_insert]
  intro h
  have := (mem_nonemptyPrefixes.mp h).2.length_le
  simp at this

/-- A filtered tree bound with charges on incoming edges. The set B may
overcount the first errors. No positivity of H is needed. The maximum in
the step inequality prunes a child when its edge costs more than it earns.
The last edge of a first error pays its own fee before the proper prefixes
are charged. Only a valid child needs a budget for its descendants. -/
theorem treeBound (L : List (Finset α)) (H fee : List α → ℝ) (keep : List α → Prop)
    (B : Finset (List α)) (charge : List α → List α → ℝ)
    (step : ∀ P A R, L = P ++ A :: R → ∀ u ∈ words P, Good u →
      H u ≤ ∑ a ∈ A, if keep (u ++ [a]) then max (H (u ++ [a]) - fee (u ++ [a])) 0 else 0)
    (leaf : ∀ u ∈ words L, Good u → H u ≤ 1)
    (bad : ∀ b ∈ firstErrors L keep, b ∈ B ∧
      max (H b - fee b) 0 ≤ ∑ t ∈ properPrefixes b, charge b t)
    (hn : ∀ b ∈ B, ∀ t ∈ nonemptyPrefixes b, 0 ≤ charge b t)
    (paid : ∀ P A R, L = P ++ A :: R → ∀ u ∈ words P, Good u → ∀ a ∈ A, keep (u ++ [a]) →
      Good (u ++ [a]) → (∑ b ∈ B with u ++ [a] <+: b, charge b (u ++ [a])) ≤ fee (u ++ [a])) :
    H [] ≤ (count L : ℝ) := by
  have bound (R P : List (Finset α)) (hL : L = P ++ R) (u : List α)
      (hu : u ∈ words P) (hg : Good u) :
      H u ≤ leafCount u R + treeCredit B charge u u := by
    induction R generalizing P u with
    | nil =>
      rw [List.append_nil] at hL
      have hl : leafCount u [] = 1 := by
        simp [leafCount, show words ([] : List (Finset α)) = {[]} from rfl, filter_singleton, hg]
      rw [hl]
      exact (leaf u (hL.symm ▸ hu) hg).trans
        (le_add_of_nonneg_right (treeCredit_nn hn (List.prefix_refl u)))
    | cons A R ih =>
      apply (step P A R hL u hu hg).trans
      rw [leafCount_step]
      apply le_trans _ (add_le_add le_rfl (treeCredit_split hn u A))
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro a ha
      have hl : 0 ≤ leafCount (u ++ [a]) R := Nat.cast_nonneg _
      have hc := treeCredit_nn hn (List.prefix_append u [a])
      by_cases hk : keep (u ++ [a])
      · rw [if_pos hk]
        by_cases hgood : Good (u ++ [a])
        · refine max_le ?_ (add_nonneg hl hc)
          have child := ih (P ++ [A]) (by simpa using hL) _ (treeSnoc hu ha) hgood
          rw [treeCredit_step] at child
          linarith only [child, paid P A R hL u hu hg a ha hk hgood]
        · obtain ⟨hb, hbnd⟩ := bad _ (mem_firstErrors.mpr ⟨hk, hgood, P, A, R, u, a,
            hL, hu, hg, ha, rfl⟩)
          rw [properPrefixes_snoc] at hbnd
          apply hbnd.trans
          apply le_add_of_nonneg_of_le hl
          unfold treeCredit
          refine single_le_sum (f := fun b => ∑ t ∈ nonemptyPrefixes u, charge b t)
            (s := B.filter fun b => u ++ [a] <+: b) ?_ (mem_filter.mpr ⟨hb, List.prefix_refl _⟩)
          intro b h
          obtain ⟨hb', hp⟩ := mem_filter.mp h
          apply sum_nonneg
          intro t ht
          obtain ⟨hne, ht⟩ := mem_nonemptyPrefixes.mp ht
          exact hn b hb' t (mem_nonemptyPrefixes.mpr
            ⟨hne, (ht.trans (List.prefix_append u [a])).trans hp⟩)
      · rw [if_neg hk]
        exact add_nonneg hl hc
  have h := bound L [] rfl [] (mem_singleton_self _) (by
    intro x v y hv
    simp [hv])
  simpa [leafCount, count, treeCredit, nonemptyPrefixes] using h

private lemma treeAssigned (B : Finset (List α)) (p : List α → List α) (d : List α → ℝ)
    (hp : ∀ b ∈ B, p b ∈ properPrefixes b) (v : List α) :
    (∑ b ∈ B with v <+: b, if p b = v then d b else 0) =
      ∑ b ∈ B with p b = v, d b := by
  rw [← sum_filter]
  have he : ((B.filter fun b => v <+: b).filter fun b => p b = v) =
      B.filter fun b => p b = v := by
    ext b
    simp only [mem_filter]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, ?_⟩
    rintro ⟨hb, rfl⟩
    exact ⟨⟨hb, (mem_properPrefixes.mp (hp b hb)).2.2⟩, rfl⟩
  rw [he]

/-- Two separately priced payments for each error. At any edge the budget
only sees the two fibers of the assignment maps over that edge. -/
theorem treeBoundTwo (L : List (Finset α)) (H fee : List α → ℝ) (keep : List α → Prop)
    (p q : List α → List α) (d e : List α → ℝ)
    (step : ∀ P A R, L = P ++ A :: R → ∀ u ∈ words P, Good u →
      H u ≤ ∑ a ∈ A, if keep (u ++ [a]) then max (H (u ++ [a]) - fee (u ++ [a])) 0 else 0)
    (leaf : ∀ u ∈ words L, Good u → H u ≤ 1)
    (assign : ∀ b ∈ firstErrors L keep, p b ∈ properPrefixes b ∧ q b ∈ properPrefixes b ∧
      0 ≤ d b ∧ 0 ≤ e b ∧ max (H b - fee b) 0 ≤ d b + e b)
    (paid : ∀ P A R, L = P ++ A :: R → ∀ u ∈ words P, Good u → ∀ a ∈ A, keep (u ++ [a]) →
      Good (u ++ [a]) →
      (∑ b ∈ firstErrors L keep with p b = u ++ [a], d b) +
      (∑ b ∈ firstErrors L keep with q b = u ++ [a], e b) ≤ fee (u ++ [a])) :
    H [] ≤ (count L : ℝ) := by
  refine treeBound L H fee keep (firstErrors L keep)
    (fun b t => (if p b = t then d b else 0) + (if q b = t then e b else 0))
    step leaf ?_ ?_ ?_
  · intro b hb
    obtain ⟨hp, hq, _, _, h⟩ := assign b hb
    refine ⟨hb, ?_⟩
    simpa [sum_add_distrib, hp, hq] using h
  · intro b hb t _
    obtain ⟨_, _, hd, he, _⟩ := assign b hb
    exact add_nonneg (by split <;> first | exact hd | exact le_rfl)
      (by split <;> first | exact he | exact le_rfl)
  · intro P A R hL u hu hg a ha hk hgood
    rw [sum_add_distrib, treeAssigned _ p d (fun b hb => (assign b hb).1),
      treeAssigned _ q e (fun b hb => (assign b hb).2.1)]
    exact paid P A R hL u hu hg a ha hk hgood

end SquareFreeLists

namespace SquareFreeLists

variable {α : Type} {w b b' : List α} {q h q' h' : ℕ}

/-- At the second charged edge, the fixed prefix w has just read the second
copy of the first outsider x. The remaining forced continuation is v. -/
structure Echo (w b : List α) (q h : ℕ) : Prop where
  split : ∃ (p z v : List α) (x : α), w = p ++ (z ++ [x]) ++ v ++ (z ++ [x]) ∧
    b = w ++ v ∧ x ∉ z ∧ v ≠ [] ∧ q = z.length + 1 + v.length ∧ h = z.length + 1
  parent : ∃ u a, b = u ++ [a] ∧ Good u

/-- A matched suffix and its copy at shift q, with length at most q. -/
def ShiftMatch (w : List α) (q h : ℕ) : Prop :=
  ∃ p a v : List α, w = p ++ a ++ v ++ a ∧ q = a.length + v.length ∧ h = a.length

namespace Echo

theorem of_split {p z v u : List α} {x a : α}
    (hw : w = p ++ (z ++ [x]) ++ v ++ (z ++ [x]))
    (hb : b = w ++ v) (hx : x ∉ z) (hv : v ≠ [])
    (he : b = u ++ [a]) (hg : Good u) :
    Echo w b (z.length + 1 + v.length) (z.length + 1) :=
  ⟨⟨p,z,v,x,hw,hb,hx,hv,rfl,rfl⟩,u,a,he,hg⟩

private lemma leftPart {s t a c : List α} (he : s ++ t = a ++ c)
    (hl : s.length ≤ a.length) : ∃ r, s ++ r = a := by
  have eq := congrArg (List.take s.length) he
  rw [List.take_append_of_le_length (Nat.le_refl _),List.take_append_of_le_length hl,
    List.take_length] at eq
  exact ⟨a.drop s.length,(congrArg (fun l => l ++ a.drop s.length) eq).trans
    (List.take_append_drop s.length a)⟩

private lemma sameEnd {s t a c : List α} (he : s ++ t = a ++ c)
    (hl : t.length = c.length) : t = c := by
  have e := congrArg List.length he
  simp only [List.length_append] at e
  exact (List.append_inj he (by omega)).2

private lemma goodShorter {u v : List α} {a : α}
    (he : w ++ v = u ++ [a]) (hg : Good u)
    (hv : v ≠ []) : Good w := by
  have e := congrArg List.length he
  simp only [List.length_append,List.length_cons,List.length_nil] at e
  have hp := List.length_pos_of_ne_nil hv
  obtain ⟨t,ht⟩ := leftPart he (by omega)
  intro p s y hs eq
  exact hg p s (y ++ t) hs (by rw [← ht,eq,List.append_assoc (p ++ s ++ s)])

theorem good (e : Echo w b q h) : Good w := by
  obtain ⟨_,_,v,_,_,hb,_,hv,_⟩ := e.split
  obtain ⟨u,a,he,hg⟩ := e.parent
  exact goodShorter (hb.symm.trans he) hg hv

theorem isPrefix (e : Echo w b q h) : w <+: b := by
  obtain ⟨_,_,v,_,_,hb,_⟩ := e.split
  exact ⟨v,hb.symm⟩

theorem lengths (e : Echo w b q h) :
    0 < h ∧ h < q ∧ q + h ≤ w.length ∧ b.length + h = w.length + q := by
  obtain ⟨p,z,v,x,hw,hb,_,hv,hq,hh⟩ := e.split
  have hp := List.length_pos_of_ne_nil hv
  rw [hb,hw]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem matched (e : Echo w b q h) : ShiftMatch w q h := by
  obtain ⟨p,z,v,x,hw,_,_,_,hq,hh⟩ := e.split
  exact ⟨p,z ++ [x],v,hw,by simpa using hq,by simpa using hh⟩

/-- A longer overlap would complete a square before the final letter of b. -/
theorem maximal (e : Echo w b q h) (m : ShiftMatch w q h') : h' ≤ h := by
  by_contra! lt
  obtain ⟨p,z,v,x,hw,hb,_,_,hq,hh⟩ := e.split
  obtain ⟨u,a,he,hg⟩ := e.parent
  obtain ⟨p',s,r,hw',hq',hh'⟩ := m
  have eq : r ++ s = v ++ (z ++ [x]) := by
    rw [List.append_assoc (p' ++ s)] at hw'
    rw [List.append_assoc (p ++ (z ++ [x]))] at hw
    apply sameEnd (hw'.symm.trans hw)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨t,ht⟩ := leftPart eq (show r.length ≤ v.length by omega)
  have hne : t ≠ [] := by
    intro en
    rw [en,List.append_nil] at ht
    have := congrArg List.length ht
    omega
  have g : Good (w ++ r) := goodShorter (v := t)
    (by rw [List.append_assoc,ht,← hb,he]) hg hne
  apply g p' (s ++ r) [] (by
    intro en
    have := congrArg List.length en
    simp only [List.length_append,List.length_nil] at this
    omega)
  rw [hw']
  simp [List.append_assoc]

/-- At a fixed shift the prefix determines the continuation by a slice. -/
theorem forced (e : Echo w b q h) :
    b = w ++ (w.drop (w.length - q)).take (q - h) := by
  obtain ⟨p,z,v,x,hw,hb,_,_,hq,hh⟩ := e.split
  let a := z ++ [x]
  change w = p ++ a ++ v ++ a at hw
  have ha : a.length = h := by simp [a,hh]
  have hd : w.length - q = (p ++ a).length := by
    rw [hw]
    simp only [List.length_append]
    omega
  have hv : q - h = v.length := by omega
  rw [hb,hd,hv]
  congr 1
  rw [hw,List.append_assoc (p ++ a)]
  simp

theorem unique (e : Echo w b q h) (f : Echo w b' q h') : h = h' ∧ b = b' := by
  have eq := Nat.le_antisymm (f.maximal e.matched) (e.maximal f.matched)
  exact ⟨eq,by rw [e.forced,f.forced,eq]⟩

private lemma earlier (e : Echo w b q h) :
    ∃ (p z r t : List α) (x : α), w = p ++ z ++ [x] ++ r ∧
      w = t ++ [x] ∧ x ∉ z ∧ q = r.length ∧ h = z.length + 1 := by
  obtain ⟨p,z,v,x,hw,_,hx,_,hq,hh⟩ := e.split
  refine ⟨p,z,v ++ (z ++ [x]),p ++ (z ++ [x]) ++ v ++ z,x,?_,?_,hx,?_,hh⟩
  · simpa only [List.append_assoc] using hw
  · simpa only [List.append_assoc] using hw
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

/-- The more distant earlier occurrence of x must precede the outsider-free
block of the nearer occurrence. Adjacent occurrences would also form a square. -/
theorem separated (e : Echo w b q h) (f : Echo w b' q' h') (lt : q < q') :
    q + max 2 h ≤ q' := by
  obtain ⟨p,z,r,t,x,hw,he,hx,hq,hh⟩ := e.earlier
  obtain ⟨p',z',r',t',x',hw',he',_,hq',_⟩ := f.earlier
  have ex : [x'] = [x] := sameEnd (he'.symm.trans he) rfl
  have ex' := (List.cons.inj ex).1
  subst x'
  have eq := hw'.symm.trans hw
  have len := congrArg List.length eq
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  rw [List.append_assoc (p ++ z)] at eq
  obtain ⟨s,hs⟩ := leftPart eq (by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega)
  have before : (p' ++ z').length < p.length := by
    by_contra! le
    rw [List.append_assoc (p' ++ z')] at hs
    obtain ⟨d,hd⟩ := leftPart hs.symm le
    rw [← hd,List.append_assoc] at hs
    have hz := List.append_cancel_left hs
    apply hx
    rw [← hz]
    simp
  have gap : s ≠ [] := by
    intro es
    rw [es,List.append_nil] at hs
    apply e.good (p' ++ z') [x] r (by simp)
    rw [hw,← hs]
  have ls := congrArg List.length hs
  have gs := List.length_pos_of_ne_nil gap
  simp only [List.length_append,List.length_cons,List.length_nil] at ls before
  omega

theorem disjoint (e : Echo w b q h) (f : Echo w b' q' h') (ne : b ≠ b') :
    Disjoint (Finset.Ico q (q + max 2 h)) (Finset.Ico q' (q' + max 2 h')) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨hi,hi'⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hj,hj'⟩ := Finset.mem_Ico.mp hj
  rcases lt_trichotomy q q' with lt | eq | gt
  · exact hi'.not_ge ((e.separated f lt).trans hj)
  · subst q'
    exact ne (e.unique f).2
  exact hj'.not_ge ((f.separated e gt).trans hi)

/-- Index the charged descendants by period so their sum can be reindexed
with Finset.sum_image and bounded by the geometric interval estimate. -/
theorem period_index (B : Finset (List α)) (q h : List α → ℕ)
    (valid : ∀ b ∈ B, Echo w b (q b) (h b)) :
    Set.InjOn q (↑B : Set (List α)) ∧
    ∃ len : ℕ → ℕ, (∀ b ∈ B, len (q b) = max 2 (h b)) ∧
      ∀ i ∈ B.image q, ∀ j ∈ B.image q, i < j → i + len i ≤ j := by
  classical
  have inj : Set.InjOn q (↑B : Set (List α)) := by
    intro b hb c hc eq
    have e := valid b hb
    rw [eq] at e
    exact (e.unique (valid c hc)).2
  let len (i : ℕ) := if he : ∃ b ∈ B, q b = i then max 2 (h he.choose) else 0
  have spec (b : List α) (hb : b ∈ B) : len (q b) = max 2 (h b) := by
    have he : ∃ c ∈ B, q c = q b := ⟨b,hb,rfl⟩
    unfold len
    rw [dif_pos he,inj he.choose_spec.1 hb he.choose_spec.2]
  refine ⟨inj,len,spec,?_⟩
  intro i hi j hj lt
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hj
  rw [spec b hb]
  exact (valid b hb).separated (valid c hc) lt

end Echo
end SquareFreeLists

namespace SquareFreeLists
open Finset
open scoped Classical
variable {α : Type}

/-- The second budget works for arbitrary finite sets of first errors,
including sets containing only the paths compatible with the actual lists. -/
theorem echo_sum {β B : ℝ} (hβ : 1 < β) (hB : 0 ≤ B) (v : List α)
    (U : Finset (List α)) (q h : List α → ℕ) (m : ℕ)
    (valid : ∀ b ∈ U, Echo v b (q b) (h b))
    (start : ∀ b ∈ U, m ≤ q b) :
    ∑ b ∈ U, B * (β ^ m / β ^ q b) * (1 - (β ^ max 2 (h b))⁻¹) ≤ B := by
  obtain ⟨inj, len, spec, sep⟩ := Echo.period_index U q h valid
  have bound := second_budget hβ hB (U.image q) len m (by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact start b hb) sep
  rw [sum_image inj] at bound
  refine le_trans (le_of_eq ?_) bound
  exact sum_congr rfl fun b hb => by rw [spec b hb]

/-- Amounts at both kinds of distinguished edges. The rates, weights and
errors may depend on the actual prefix, not just its length. -/
noncomputable def echoPayment (β : ℝ) (budget : List α → ℝ)
    (m : List α → ℕ) (echo : List α → List α)
    (q h : List α → ℕ) (b : List α) : ℝ :=
  budget (echo b) * (β ^ m (echo b) / β ^ q b) * (1 - (β ^ max 2 (h b))⁻¹)

/-- The entire echo part of the argument, leaving just the bounds at the first
edge and the finite state potential as separate obligations. -/
theorem treeBoundEcho (L : List (Finset α)) (H fee budget : List α → ℝ)
    (keep : List α → Prop) (t echo : List α → List α) (d : List α → ℝ)
    (q h m : List α → ℕ) {β : ℝ} (hβ : 1 < β)
    (nonneg : ∀ v, 0 ≤ budget v)
    (step : ∀ P A R, L = P ++ A :: R → ∀ u ∈ words P, Good u →
      H u ≤ ∑ a ∈ A, if keep (u ++ [a]) then max (H (u ++ [a]) - fee (u ++ [a])) 0 else 0)
    (leaf : ∀ u ∈ words L, Good u → H u ≤ 1)
    (assign : ∀ b ∈ firstErrors L keep, t b ∈ properPrefixes b ∧
      echo b ∈ properPrefixes b ∧ Echo (echo b) b (q b) (h b) ∧ m (echo b) ≤ q b ∧
      0 ≤ d b ∧ max (H b - fee b) 0 ≤ d b + echoPayment β budget m echo q h b)
    (paid : ∀ P A R, L = P ++ A :: R → ∀ u ∈ words P, Good u → ∀ a ∈ A, keep (u ++ [a]) →
      Good (u ++ [a]) →
      (∑ b ∈ firstErrors L keep with t b = u ++ [a], d b) +
        budget (u ++ [a]) ≤ fee (u ++ [a])) :
    H [] ≤ (count L : ℝ) := by
  have hp : 0 < β := by linarith
  refine treeBoundTwo L H fee keep t echo d (echoPayment β budget m echo q h) step leaf ?_ ?_
  · intro b hb
    obtain ⟨ht,he,_,_,hd,hpay⟩ := assign b hb
    refine ⟨ht,he,hd,?_,hpay⟩
    unfold echoPayment
    exact mul_nonneg (mul_nonneg (nonneg _) (by positivity))
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hβ.le)))
  · intro P A R hL u hu hg a ha hk hv
    refine le_trans (add_le_add le_rfl ?_) (paid P A R hL u hu hg a ha hk hv)
    let U := (firstErrors L keep).filter fun b => echo b = u ++ [a]
    have ve (b : List α) (hb : b ∈ U) :
        Echo (u ++ [a]) b (q b) (h b) ∧ m (u ++ [a]) ≤ q b := by
      obtain ⟨hf,eq⟩ := mem_filter.mp hb
      rw [← eq]
      obtain ⟨_,_,he,hm,_⟩ := assign b hf
      exact ⟨he,hm⟩
    refine le_trans (le_of_eq ?_) (echo_sum hβ (nonneg (u ++ [a])) (u ++ [a])
      U q h (m (u ++ [a])) (fun b hb => (ve b hb).1) (fun b hb => (ve b hb).2))
    refine sum_congr rfl fun b hb => ?_
    unfold echoPayment
    rw [(mem_filter.mp hb).2]

end SquareFreeLists


namespace SquareFreeLists.FirstPrice

variable {α : Type}

/-- The alphabet blocks are in chronological order. The input to the scan is the
history *before* a known outsider, newest first. A none marks another outsider.
Only the completed blocks are required to be legal. -/
def Allowed (legal : List α → Prop) (Y : List α) : List (Option α) → Prop
  | [] => legal Y
  | none :: xs => legal Y ∧ Allowed legal [] xs
  | some z :: xs => Allowed legal (z :: Y) xs

/-- One entry per outsider, starting at absolute offset a. In particular adjacent
outsiders give a completed empty block, and advance by one. -/
noncomputable def charges (cost : ℕ → List α → ℝ) (a : ℕ) (Y : List α) :
    List (Option α) → List ℝ
  | [] => [cost a Y]
  | none :: xs => cost a Y :: charges cost (a + (Y.length + 1)) [] xs
  | some z :: xs => charges cost a (z :: Y) xs

/-- Only the lookup offset is capped. Discounting always uses the true offset. -/
noncomputable def price (β : ℝ) (p : ℕ) (d : ℕ → List α → ℝ) (a : ℕ) (Y : List α) : ℝ :=
  β⁻¹ ^ a * d (min p a) Y

/-- The last block is priced by terminal, every complete internal block by d. -/
noncomputable def scan (β : ℝ) (p : ℕ) (d terminal : ℕ → List α → ℝ) (a : ℕ)
    (Y : List α) : List (Option α) → ℝ
  | [] => price β p terminal a Y
  | none :: xs => price β p d a Y + scan β p d terminal (a + (Y.length + 1)) [] xs
  | some z :: xs => scan β p d terminal a (z :: Y) xs

/-- Local table conditions for a fixed reset length c. -/
structure Bounds (β : ℝ) (p c : ℕ) (legal : List α → Prop) (d R : ℕ → List α → ℝ) :
    Prop where
  base : 1 < β
  window : c ≤ p
  suffix : ∀ z Y, legal (z :: Y) → legal Y
  nonneg : ∀ i, c ≤ i → i ≤ p → 0 ≤ R i []
  stop : ∀ i, c ≤ i → i ≤ p → ∀ Y, legal Y →
    d i Y + β⁻¹ ^ (Y.length + 1) * R (min p (i + (Y.length + 1))) [] ≤ R i Y
  prepend : ∀ i, c ≤ i → i ≤ p → ∀ z Y, legal (z :: Y) → R i (z :: Y) ≤ R i Y

variable {β : ℝ} {p c : ℕ} {legal : List α → Prop} {d R cost : ℕ → List α → ℝ}

/-- Finite trie verification suffices when both tables stabilize after K.
Beyond the cutoff the next lookup offset can still change until it reaches p.
The hypothesis K ≥ p - c ensures that it is saturated at the cutoff. -/
theorem boundsOfCutoff (K : ℕ) (hβ : 1 < β) (hw : c ≤ p) (hk : p - c ≤ K)
    (hs : ∀ z Y, legal (z :: Y) → legal Y)
    (hn : ∀ i, c ≤ i → i ≤ p → 0 ≤ R i [])
    (hd : ∀ i, c ≤ i → i ≤ p → ∀ Y, legal Y → Y.length ≤ K →
      d i Y + β⁻¹ ^ (Y.length + 1) * R (min p (i + (Y.length + 1))) [] ≤ R i Y)
    (hr : ∀ i, c ≤ i → i ≤ p → ∀ z Y, legal (z :: Y) → Y.length < K → R i (z :: Y) ≤ R i Y)
    (stable : ∀ i, c ≤ i → i ≤ p → ∀ z Y, legal (z :: Y) → K ≤ Y.length →
      d i (z :: Y) = d i Y ∧ R i (z :: Y) = R i Y) :
    Bounds β p c legal d R := by
  refine ⟨hβ, hw, hs, hn, ?_, ?_⟩
  · intro i hi hip Y
    induction Y with
    | nil => exact fun h => hd i hi hip [] h (Nat.zero_le _)
    | cons z Y ih =>
      intro h
      by_cases hsmall : (z :: Y).length ≤ K
      · exact hd i hi hip _ h hsmall
      have hlarge : K ≤ Y.length := by simp at hsmall; omega
      obtain ⟨h₁, h₂⟩ := stable i hi hip z Y h hlarge
      have hprev := ih (hs z Y h)
      rw [min_eq_left (by omega : p ≤ i + (Y.length + 1))] at hprev
      rw [h₁, h₂, List.length_cons, min_eq_left (by omega : p ≤ i + (Y.length + 1 + 1))]
      apply le_trans _ hprev
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right _ (hn p hw le_rfl)
      rw [pow_succ]
      have hpos : 0 < β⁻¹ := inv_pos.mpr (zero_lt_one.trans hβ)
      exact mul_le_of_le_one_right (pow_nonneg hpos.le _) (inv_le_one_of_one_le₀ hβ.le)
  · intro i hi hip z Y h
    rcases lt_or_ge Y.length K with hlt | hge
    · exact hr i hi hip z Y h hlt
    · exact (stable i hi hip z Y h hge).2.le

private theorem allowed_start (h : Bounds β p c legal d R) {Y : List α} {xs : List (Option α)}
    (hx : Allowed legal Y xs) : legal Y := by
  induction xs generalizing Y with
  | nil => exact hx
  | cons x xs ih =>
    cases x with
    | none => exact hx.1
    | some z => exact h.suffix z Y (ih hx)

/-- Discounted stop inequality at an absolute offset, including offsets past p. -/
theorem priceStep (h : Bounds β p c legal d R) {a : ℕ} (ha : c ≤ a)
    {Y : List α} (hy : legal Y) :
    price β p d a Y + price β p R (a + (Y.length + 1)) [] ≤ price β p R a Y := by
  have hi := le_min h.window ha
  have hstop := h.stop (min p a) hi (min_le_left _ _) Y hy
  have he : min p (min p a + (Y.length + 1)) = min p (a + (Y.length + 1)) := by omega
  rw [he] at hstop
  unfold price
  rw [pow_add, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left hstop (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans h.base.le)) _)

/-- R pays the entire hidden history, including the unfinished current block. -/
theorem hidden (h : Bounds β p c legal d R)
    (hc : ∀ a, c ≤ a → ∀ Y, legal Y → cost a Y ≤ price β p d a Y)
    {a : ℕ} (ha : c ≤ a) {Y : List α} {xs : List (Option α)} (hx : Allowed legal Y xs) :
    (charges cost a Y xs).sum ≤ price β p R a Y := by
  induction xs generalizing a Y with
  | nil =>
    simp only [charges, List.sum_singleton]
    apply (hc a ha Y hx).trans
    apply le_trans _ (priceStep h ha hx)
    apply le_add_of_nonneg_right
    unfold price
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans h.base.le)) _)
      (h.nonneg _ (le_min h.window (by omega)) (min_le_left _ _))
  | cons x xs ih =>
    cases x with
    | none =>
      rw [charges, List.sum_cons]
      exact (add_le_add (hc a ha Y hx.1) (ih (by omega) hx.2)).trans (priceStep h ha hx.1)
    | some z =>
      rw [charges]
      apply (ih ha (Y := z :: Y) hx).trans
      exact mul_le_mul_of_nonneg_left
        (h.prepend _ (le_min h.window ha) (min_le_left _ _) z Y
          (allowed_start h (Y := z :: Y) (xs := xs) hx))
        (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans h.base.le)) _)

/-- With k symbols available before the current outsider, reaching the start
of history strictly before the boundary uses d. Reaching the window boundary,
even exactly, uses R. No condition is needed on the unseen part beyond legality. -/
theorem truncated (h : Bounds β p c legal d R)
    (hc : ∀ a, c ≤ a → ∀ Y, legal Y → cost a Y ≤ price β p d a Y)
    {a : ℕ} (ha : c ≤ a) {Y : List α} {xs : List (Option α)} (hx : Allowed legal Y xs)
    (k : ℕ) :
    (charges cost a Y xs).sum ≤
      scan β p d (if xs.length < k then d else R) a Y (xs.take k) := by
  induction k generalizing xs a Y with
  | zero => simpa [scan] using hidden h hc ha hx
  | succ k ih =>
    cases xs with
    | nil => simpa [charges, scan] using hc a ha Y hx
    | cons x xs =>
      cases x with
      | none =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff, List.take_succ_cons, charges,
          List.sum_cons, scan]
        exact add_le_add (hc a ha Y hx.1) (ih (by omega) hx.2)
      | some z =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff, List.take_succ_cons, charges, scan]
        exact ih (Y := z :: Y) ha hx

/-- A reset suffix of length c and the first outsider occupy c+1 positions
of a window of size p. The stored price depends only on the visible history
and whether the window is full. -/
noncomputable def stored (β : ℝ) (p c : ℕ) (d R : ℕ → List α → ℝ)
    (xs : List (Option α)) : ℝ :=
  scan β p d (if c + 1 + xs.length < p then d else R) c [] (xs.take (p - (c + 1)))

theorem firstBudget (h : Bounds β p c legal d R)
    (hc : ∀ a, c ≤ a → ∀ Y, legal Y → cost a Y ≤ price β p d a Y)
    {xs : List (Option α)} (hx : Allowed legal [] xs) :
    (charges cost c [] xs).sum ≤ stored β p c d R xs := by
  unfold stored
  simp only [show c + 1 + xs.length < p ↔ xs.length < p - (c + 1) by omega]
  exact truncated h hc le_rfl hx _

theorem firstBudgetScaled (h : Bounds β p c legal d R)
    (hc : ∀ a, c ≤ a → ∀ Y, legal Y → cost a Y ≤ price β p d a Y)
    {xs : List (Option α)} (hx : Allowed legal [] xs) {W : ℝ} (hw : 0 ≤ W) :
    W * (charges cost c [] xs).sum ≤ W * stored β p c d R xs :=
  mul_le_mul_of_nonneg_left (firstBudget h hc hx) hw

end SquareFreeLists.FirstPrice

namespace SquareFreeLists

open scoped Classical
variable {α : Type} {b w u v X P : List α}

/-- A fresh letter follows a suffix on exactly three other letters. -/
def FreshEdge (w : List α) : Prop :=
  ∃ p z x, w = p ++ z ++ [x] ∧ z.toFinset.card = 3 ∧ x ∉ z

/-- Longest suffix on at most three letters. -/
structure IsTernarySuffix (w u : List α) : Prop where
  suffix : u <:+ w
  small : u.toFinset.card ≤ 3
  longest : ∀ v : List α, v <:+ w → v.toFinset.card ≤ 3 → v.length ≤ u.length

def ResetShape (s : List α) : Prop :=
  ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (s = [a,b,c] ∨ s = [a,b,a,c])

theorem ResetShape.size {s : List α} (hs : ResetShape s) : s.length = 3 ∨ s.length = 4 := by
  obtain ⟨a,b,c,_,_,_,rfl | rfl⟩ := hs <;> simp

theorem ResetShape.card {s : List α} (hs : ResetShape s) : s.toFinset.card = 3 := by
  obtain ⟨a,b,c,ab,ac,bc,rfl | rfl⟩ := hs
  · simp [ab,ac,bc]
  have eq : [a,b,a,c].toFinset = [a,b,c].toFinset := by
    ext x
    simp
    tauto
  rw [eq]
  simp [ab,ac,bc]

theorem Good.left {l r : List α} (hg : Good (l ++ r)) : Good l := by
  intro p q u hq eq
  apply hg p q (u ++ r) hq
  rw [eq,List.append_assoc (p ++ q ++ q)]

theorem Good.right {l r : List α} (hg : Good (l ++ r)) : Good r := by
  intro p q u hq eq
  apply hg (l ++ p) q u hq
  rw [eq]
  simp [List.append_assoc]

theorem good_before_last {p u : List α} {a : α} (hg : Good u)
    (h : p <+: u ++ [a]) (lt : p.length < (u ++ [a]).length) : Good p := by
  obtain ⟨r,hr⟩ := h
  have hle : p.length ≤ u.length := by simp at lt; omega
  have eq := congrArg (List.take p.length) hr
  rw [List.take_append_of_le_length (Nat.le_refl _),List.take_append_of_le_length hle,
    List.take_length] at eq
  rw [eq]
  exact Good.left (r := u.drop p.length) (by rw [List.take_append_drop]; exact hg)

private lemma suffixCompare {a c z : List α} (h : a <:+ z) (k : c <:+ z)
    (le : a.length ≤ c.length) : a <:+ c := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨r,hr⟩ := k
  have eq := congrArg List.reverse (hp.trans hr.symm)
  rw [List.reverse_append,List.reverse_append] at eq
  have hl : a.reverse.length ≤ c.reverse.length := by simpa
  have e := congrArg (List.take a.reverse.length) eq
  rw [List.take_append_of_le_length (Nat.le_refl _),List.take_append_of_le_length hl,
    List.take_length] at e
  have e' := (congrArg (fun l => l ++ c.reverse.drop a.reverse.length) e).trans
    (List.take_append_drop a.reverse.length c.reverse)
  exact ⟨(c.reverse.drop a.reverse.length).reverse, by
    simpa using congrArg List.reverse e'⟩

theorem IsTernarySuffix.unique {u v : List α}
    (hu : IsTernarySuffix w u) (hv : IsTernarySuffix w v) : u = v := by
  have le := hv.longest u hu.suffix hu.small
  have ge := hu.longest v hv.suffix hv.small
  obtain ⟨l,hl⟩ := suffixCompare hu.suffix hv.suffix le
  have e := congrArg List.length hl
  rw [List.length_append] at e
  have hn : l = [] := List.length_eq_zero_iff.mp (by omega)
  simpa [hn] using hl

theorem ternary_after_outsider (p : List α) {o : α}
    (ho : o ∉ u) (hc : u.toFinset.card = 3) :
    IsTernarySuffix (p ++ [o] ++ u) u := by
  refine ⟨⟨_,rfl⟩,hc.le,?_⟩
  intro v hv h
  by_contra! lt
  have hs : o :: u <:+ p ++ [o] ++ u := ⟨p, by simp⟩
  have hs' := suffixCompare hs hv (by simp; omega)
  have sub : (o :: u).toFinset ⊆ v.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (hs'.subset (List.mem_toFinset.mp hx))
  have he := Finset.card_le_card sub
  simp [ho,hc] at he
  omega

private lemma splitThree (large : 3 < X.toFinset.card) :
    ∃ (d : List α) (o : α) (u : List α), X = d ++ [o] ++ u ∧
      o ∉ u ∧ u.toFinset.card = 3 := by
  induction X with
  | nil => simp at large
  | cons o l ih =>
    by_cases gt : 3 < l.toFinset.card
    · obtain ⟨d,a,v,he,hv,hc⟩ := ih gt
      exact ⟨o :: d,a,v,by rw [he]; rfl,hv,hc⟩
    have no : o ∉ l := by
      intro h
      simp [Finset.insert_eq_of_mem, h] at large
      omega
    refine ⟨[],o,l,rfl,no,?_⟩
    simp [no] at large
    omega

private lemma splitShape (hg : Good u) (hc : u.toFinset.card = 3) :
    ∃ s y, u = s ++ y ∧ ResetShape s := by
  match u with
  | [] => simp at hc
  | [a] => simp at hc
  | [a,b] =>
    have h := List.toFinset_card_le (l := [a,b])
    simp only [List.length_cons,List.length_nil] at h
    omega
  | a :: b :: c :: t =>
    have ab : a ≠ b := by
      rintro rfl
      exact hg [] [a] (c :: t) (by simp) rfl
    have bc : b ≠ c := by
      rintro rfl
      exact hg [a] [b] t (by simp) rfl
    by_cases ac : a = c
    · subst c
      cases t with
      | nil =>
        have h : [a,b,a].toFinset = [a,b].toFinset := by
          ext
          simp
          tauto
        rw [h] at hc
        simp [ab] at hc
      | cons d t =>
        have ad : a ≠ d := by
          rintro rfl
          exact hg [a,b] [a] t (by simp) rfl
        have bd : b ≠ d := by
          rintro rfl
          exact hg [] [a,b] t (by simp) rfl
        exact ⟨[a,b,a,d],t,rfl,a,b,d,ab,ad,bd,Or.inr rfl⟩
    exact ⟨[a,b,c],t,rfl,a,b,c,ab,ac,bc,Or.inl rfl⟩

private lemma splitFirst (l : List α) (s : List α) (h : ¬l ⊆ s) :
    ∃ (z : List α) (x : α) (r : List α), l = z ++ [x] ++ r ∧ z ⊆ s ∧ x ∉ s := by
  induction l with
  | nil => exact (h (List.nil_subset _)).elim
  | cons a l ih =>
    by_cases ha : a ∈ s
    · obtain ⟨z,x,r,eq,hz,hx⟩ := ih (fun hl => h (List.cons_subset.mpr ⟨ha,hl⟩))
      exact ⟨a :: z,x,r,by rw [eq]; rfl,List.cons_subset.mpr ⟨ha,hz⟩,hx⟩
    exact ⟨[],a,l,rfl,List.nil_subset _,ha⟩


/-- A terminal square with two marked transitions. The first copy splits as
Z x R s y, where s y is the longest ternary suffix, x is the first outsider
and o the last. The two outsiders may be the same occurrence. -/
structure Reset (b : List α) where
  P : List α
  X : List α
  D : List α
  Z : List α
  R : List α
  s : List α
  y : List α
  o : α
  x : α
  square : b = P ++ X ++ X
  last : X = D ++ [o] ++ (s ++ y)
  first : D ++ [o] = Z ++ [x] ++ R
  shape : ResetShape s
  outside : o ∉ s
  fresh : x ∉ s
  before : Z ⊆ s
  after : y ⊆ s
  parent : ∃ u a, b = u ++ [a] ∧ Good u

namespace Reset

theorem of_square (hb : b = P ++ X ++ X)
    (parent : ∃ u a, b = u ++ [a] ∧ Good u) (large : 3 < X.toFinset.card) :
    ∃ d : Reset b, d.P = P ∧ d.X = X := by
  obtain ⟨D,o,U,hl,ho,hc⟩ := splitThree large
  have gx : Good X := by
    obtain ⟨u,a,he,hg⟩ := parent
    have hn : 0 < X.length := List.length_pos_of_ne_nil (by
      rintro e
      simp [e] at large)
    have e := hb.symm.trans he
    exact (good_before_last hg (p := P ++ X) ⟨X,e⟩ (by
      rw [← e]; simp only [List.length_append]; omega)).right
  rw [hl] at gx
  obtain ⟨s,y,hy,hs⟩ := splitShape gx.right hc
  have hsub : s ⊆ U := by rw [hy]; simp
  have eq : s.toFinset = U.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun _ h => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp h))
    rw [hc,hs.card]
  have ht : U ⊆ s := fun _ h => List.mem_toFinset.mp (eq.symm ▸ List.mem_toFinset.mpr h)
  obtain ⟨Z,x,R,hf,hz,hx⟩ := splitFirst (D ++ [o]) s (fun h =>
    ho (hsub (h (by simp))))
  refine ⟨⟨P,X,D,Z,R,s,y,o,x,hb,by rw [hl,hy],hf,hs,fun h => ho (hsub h),
    hx,hz,?_,parent⟩,rfl,rfl⟩
  exact fun _ h => ht (by rw [hy]; exact List.mem_append_right _ h)

/-- A first error must have a square at the end. -/
theorem of_error {p : ℕ} (bad : ¬Good b) (parent : ∃ u a, b = u ++ [a] ∧ Good u)
    (kept : ∀ P X : List α, b = P ++ X ++ X → X ≠ [] →
      p < X.length ∧ 3 < X.toFinset.card) :
    ∃ d : Reset b, p < d.X.length := by
  unfold Good at bad
  push Not at bad
  obtain ⟨P,X,y,hx,he⟩ := bad
  by_cases hy : y = []
  · rw [hy,List.append_nil] at he
    obtain ⟨hp,hl⟩ := kept P X he hx
    obtain ⟨d,_,hd⟩ := of_square he parent hl
    exact ⟨d,hd.symm ▸ hp⟩
  obtain ⟨u,a,ha,hg⟩ := parent
  have e := he.symm.trans ha
  have g := good_before_last hg (p := P ++ X ++ X) ⟨y,e⟩ (by
    rw [← e]; simp only [List.length_append]
    have := List.length_pos_of_ne_nil hy
    omega)
  exact (g P X [] hx (List.append_nil _).symm).elim

variable (d : Reset b)

def U : List α := d.s ++ d.y
def t : List α := d.P ++ d.D ++ [d.o] ++ d.s
def echo : List α := d.P ++ d.X ++ d.Z ++ [d.x]
def q := d.X.length
def h := d.Z.length + 1
def c := d.s.length
def r := d.y.length
def a := d.R.length + d.c
def e := (d.U ++ d.Z).length

theorem root : d.X = (d.Z ++ [d.x]) ++ (d.R ++ d.U) := by
  rw [d.last,d.first,List.append_assoc (d.Z ++ [d.x])]
  rfl

theorem center : d.P ++ d.X = d.t ++ d.y := by
  rw [d.last]
  simp [t,List.append_assoc]

theorem echo_split : d.echo = d.t ++ d.y ++ (d.Z ++ [d.x]) := by
  rw [echo,d.center,List.append_assoc (d.t ++ d.y)]

theorem end_split : b = d.echo ++ (d.R ++ d.U) := by
  calc
    _ = (d.P ++ d.X) ++ ((d.Z ++ [d.x]) ++ (d.R ++ d.U)) :=
      d.square.trans (congrArg ((d.P ++ d.X) ++ ·) d.root)
    _ = _ := by simp [echo,List.append_assoc]

theorem parameters : d.a ≥ d.c ∧ d.q = d.a + d.r + d.h ∧
    d.e = d.c + d.r + d.h - 1 ∧ d.e < d.q ∧
    d.echo.length = d.t.length + d.r + d.h ∧
    b.length = d.t.length + d.r + d.q ∧ d.c ≥ 3 ∧ d.c ≤ 4 := by
  have hq : d.q = d.a + d.r + d.h := by
    rw [q,d.root]
    simp only [a,c,r,h,U,List.length_append,List.length_cons,List.length_nil]
    omega
  have he : d.e = d.c + d.r + d.h - 1 := by
    simp only [e,c,r,h,U,List.length_append]; omega
  have hw : d.echo.length = d.t.length + d.r + d.h := by
    rw [d.echo_split]
    simp only [r,h,List.length_append,List.length_cons,List.length_nil]
  have hb : b.length = d.t.length + d.r + d.q := by
    conv => lhs; rw [d.square,d.center]
    simp [r,q,Nat.add_assoc]
  have hc := d.shape.size
  unfold a c at *
  omega

theorem echo_valid : Echo d.echo b d.q d.h := by
  obtain ⟨u,z,hb,hg⟩ := d.parent
  have hw : d.echo = d.P ++ (d.Z ++ [d.x]) ++ (d.R ++ d.U) ++ (d.Z ++ [d.x]) := by
    rw [echo,d.root]
    simp [List.append_assoc]
  have hv : d.R ++ d.U ≠ [] := by
    intro he
    have hl := congrArg List.length he
    have := d.shape.size
    simp only [U,List.length_append,List.length_nil] at hl
    omega
  have eq : d.q = d.Z.length + 1 + (d.R ++ d.U).length := by
    rw [q,d.root]
    simp only [List.length_append,List.length_cons,List.length_nil]
  rw [eq]
  exact Echo.of_split hw d.end_split (fun h => d.fresh (d.before h)) hv hb hg

theorem proper : d.t ∈ properPrefixes b ∧ d.echo ∈ properPrefixes b := by
  have he := d.echo_valid
  obtain ⟨hh,hq,_,hl⟩ := he.lengths
  obtain ⟨_,_,_,_,hw,hb,hc,_⟩ := d.parameters
  have ht : 0 < d.t.length := by
    unfold t
    simp
  have hp : d.t <+: d.echo := ⟨d.y ++ (d.Z ++ [d.x]), by
    rw [d.echo_split,List.append_assoc d.t]⟩
  rw [mem_properPrefixes,mem_properPrefixes]
  exact ⟨⟨fun e => by have := congrArg List.length e; omega,List.ne_nil_of_length_pos ht,
    hp.trans he.isPrefix⟩,fun e => by have := congrArg List.length e; omega,
    List.ne_nil_of_length_pos (by omega),he.isPrefix⟩

theorem good_t : Good d.t := by
  have he := d.echo_valid.good
  rw [d.echo_split] at he
  exact he.left.left

private lemma palette {s l : List α} (hl : l ⊆ s) :
    (s ++ l).toFinset = s.toFinset := by
  ext a
  simp only [List.mem_toFinset,List.mem_append]
  exact or_iff_left_of_imp (fun h => hl h)

theorem paletteU : d.U.toFinset = d.s.toFinset := palette d.after

theorem paletteUZ : (d.U ++ d.Z).toFinset = d.s.toFinset := by
  rw [U,List.append_assoc]
  apply palette
  intro a ha
  exact (List.mem_append.mp ha).elim (fun h => d.after h) (fun h => d.before h)

theorem outsideU : d.o ∉ d.U := by
  intro h
  exact d.outside (List.mem_toFinset.mp (d.paletteU ▸ List.mem_toFinset.mpr h))

theorem freshUZ : d.x ∉ d.U ++ d.Z := by
  intro h
  exact d.fresh (List.mem_toFinset.mp (d.paletteUZ ▸ List.mem_toFinset.mpr h))

theorem suffix_t : IsTernarySuffix d.t d.s :=
  ternary_after_outsider (d.P ++ d.D) d.outside d.shape.card

theorem suffix_prepend (l : List α) : IsTernarySuffix (l ++ d.X) d.U := by
  have he : l ++ d.X = (l ++ d.D) ++ [d.o] ++ d.U := by
    rw [d.last]; simp [U,List.append_assoc]
  rw [he]
  exact ternary_after_outsider _ d.outsideU ((congrArg Finset.card d.paletteU).trans d.shape.card)

theorem suffix_X : IsTernarySuffix d.X d.U := by simpa using d.suffix_prepend []

theorem suffix_center : IsTernarySuffix (d.P ++ d.X) d.U := d.suffix_prepend _

theorem suffix_error : IsTernarySuffix b d.U := by
  conv => arg 1; rw [d.square]
  exact d.suffix_prepend _

theorem before_echo : d.echo.dropLast = d.P ++ d.X ++ d.Z := by simp [echo]

theorem suffix_echo : IsTernarySuffix d.echo.dropLast (d.U ++ d.Z) := by
  have he : d.echo.dropLast = (d.P ++ d.D) ++ [d.o] ++ (d.U ++ d.Z) := by
    rw [d.before_echo,d.last]; simp [U,List.append_assoc]
  rw [he]
  apply ternary_after_outsider
  · intro h
    exact d.outside (List.mem_toFinset.mp (d.paletteUZ ▸ List.mem_toFinset.mpr h))
  exact (congrArg Finset.card d.paletteUZ).trans d.shape.card

theorem goodUZ : Good (d.U ++ d.Z) := by
  have he : d.echo = (d.P ++ d.D ++ [d.o]) ++ (d.U ++ d.Z) ++ [d.x] := by
    rw [echo,d.last]
    simp [U,List.append_assoc]
  have g := d.echo_valid.good
  rw [he] at g
  exact g.left.right

theorem fresh_echo : FreshEdge d.echo := by
  refine ⟨d.P ++ d.D ++ [d.o],d.U ++ d.Z,d.x,?_,(congrArg Finset.card d.paletteUZ).trans d.shape.card,d.freshUZ⟩
  rw [echo,d.last]
  simp [U,List.append_assoc]

private lemma shape_fresh {s : List α} {o : α} (p : List α) (hs : ResetShape s)
    (ho : o ∉ s) : FreshEdge (p ++ [o] ++ s) := by
  obtain ⟨a,b,c,ab,ac,bc,rfl | rfl⟩ := hs
  · simp at ho
    exact ⟨p,[o,a,b],c,by simp [List.append_assoc],by simp [ho,ab],
      by simp [Ne.symm ho.2.2,Ne.symm ac,Ne.symm bc]⟩
  have ho' : o ∉ [a,b,c] := by simp at ho ⊢; tauto
  simp at ho'
  have e : [o,a,b,a].toFinset = [o,a,b].toFinset := by
    ext
    simp
    tauto
  exact ⟨p,[o,a,b,a],c,by simp [List.append_assoc],by rw [e]; simp [ho',ab],
    by simp [Ne.symm ho'.2.2,Ne.symm ac,Ne.symm bc]⟩

theorem fresh_t : FreshEdge d.t := shape_fresh _ d.shape d.outside

/-- A second suffix with three letters must have the same palette. -/
private lemma palettes_equal {z v w : List α} (hz : z <:+ w) (hv : v <:+ w)
    (cz : z.toFinset.card = 3) (cv : v.toFinset.card = 3) :
    z.toFinset = v.toFinset := by
  rcases le_total z.length v.length with le | le
  · apply Finset.eq_of_subset_of_card_le _ (by omega)
    exact fun _ h => List.mem_toFinset.mpr ((suffixCompare hz hv le).subset
      (List.mem_toFinset.mp h))
  symm
  apply Finset.eq_of_subset_of_card_le _ (by omega)
  exact fun _ h => List.mem_toFinset.mpr ((suffixCompare hv hz le).subset
    (List.mem_toFinset.mp h))

/-- All further steps up to the centre use the palette established at t. -/
theorem no_later {i j : List α} {a : α} (he : d.y = i ++ [a] ++ j) :
    ¬FreshEdge (d.t ++ i ++ [a]) := by
  rintro ⟨p,z,x,hw,hz,hx⟩
  have hl := congrArg List.length hw
  simp only [List.length_append,List.length_cons,List.length_nil] at hl
  obtain ⟨hp,ha⟩ := List.append_inj hw (by simp only [List.length_append]; omega)
  have hax := (List.cons.inj ha).1
  subst x
  have mem : a ∈ d.s := d.after (by rw [he]; simp)
  have sub : i ⊆ d.s := fun _ h => d.after (by rw [he]; simp [h])
  have suf : d.s ++ i <:+ p ++ z := ⟨d.P ++ d.D ++ [d.o],by
    rw [← hp]; simp [t,List.append_assoc]⟩
  have eq := palettes_equal suf (show z <:+ p ++ z from ⟨p,rfl⟩)
    ((congrArg Finset.card (palette sub)).trans d.shape.card) hz
  apply hx
  exact List.mem_toFinset.mp (eq ▸ List.mem_toFinset.mpr (List.mem_append_left i mem))

/-- A preceding letter equal to the final letter of U would shift the terminal
square one place to the left. This is the predecessor test for the first fee. -/
theorem mismatch {l z : List α} {a : α} (he : d.P = l ++ [a]) (hu : d.U = z ++ [a]) :
    False := by
  let v := d.D ++ [d.o] ++ z
  have hx : d.X = v ++ [a] := by
    have h : d.X = d.D ++ [d.o] ++ d.U := d.last
    rw [h,hu]
    simp [v,List.append_assoc]
  have e : b = l ++ ([a] ++ v) ++ ([a] ++ v) ++ [a] := by
    exact d.square.trans (by rw [he,hx]; simp [List.append_assoc])
  obtain ⟨p,c,hb,hg⟩ := d.parent
  have hh := hb.symm.trans e
  have hl := congrArg List.length hh
  simp only [List.length_append,List.length_cons,List.length_nil] at hl
  have eq := (List.append_inj hh (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)).1
  exact hg l ([a] ++ v) [] (by simp) (by rw [List.append_nil]; exact eq)

theorem echo_threshold {p : ℕ} (hp : p < d.q) :
    max p d.e + 1 ≤ d.q ∧ p < d.echo.dropLast.length ∧
    max p d.e + 1 - d.h = max (p + 1 - d.h) (d.c + d.r) := by
  obtain ⟨_,_,he,hle,_,_,hc,_⟩ := d.parameters
  have hl : d.q ≤ d.echo.dropLast.length := by
    rw [d.before_echo]
    simp only [q,List.length_append]
    omega
  omega

end Reset

theorem exists_ternarySuffix (w : List α) : ∃ u, IsTernarySuffix w u := by
  by_cases h : 3 < w.toFinset.card
  · obtain ⟨p,o,u,e,ho,hc⟩ := splitThree h
    rw [e]
    exact ⟨u,ternary_after_outsider p ho hc⟩
  exact ⟨w,⟨[],by simp⟩,le_of_not_gt h,fun _ hs _ => hs.length_le⟩

noncomputable def ternarySuffix (w : List α) := (exists_ternarySuffix w).choose

theorem ternarySuffix_spec (w : List α) : IsTernarySuffix w (ternarySuffix w) :=
  (exists_ternarySuffix w).choose_spec

theorem IsTernarySuffix.eq (hs : IsTernarySuffix w u) : ternarySuffix w = u :=
  (ternarySuffix_spec w).unique hs

/-- The two checks applied at a child of a square-free word. -/
def passes (p : ℕ) (b : List α) : Prop :=
  (∀ P X : List α, b = P ++ X ++ X → X ≠ [] → p < X.length) ∧
    Good (ternarySuffix b)

/-- A passing first error gives both marked transitions and a long period. -/
theorem Reset.of_filter {p : ℕ} (bad : ¬Good b) (parent : ∃ u a, b = u ++ [a] ∧ Good u)
    (kept : passes p b) : ∃ d : Reset b, p < d.q := by
  apply Reset.of_error bad parent
  intro P X he hn
  refine ⟨kept.1 P X he hn,?_⟩
  by_contra! small
  have suf : X ++ X <:+ b := ⟨P, by rw [← List.append_assoc,← he]⟩
  have hc : (X ++ X).toFinset.card ≤ 3 := by simpa using small
  have le := (ternarySuffix_spec b).longest _ suf hc
  obtain ⟨z,hz⟩ := suffixCompare suf (ternarySuffix_spec b).suffix le
  exact kept.2 z X [] hn (by rw [List.append_nil,List.append_assoc]; exact hz.symm)

theorem Reset.of_firstErrors {L : List (Finset α)} {p : ℕ}
    (hb : b ∈ firstErrors L (passes p)) : ∃ d : Reset b, p < d.q := by
  obtain ⟨hk,hg,_,_,_,u,a,_,_,hu,_,hb⟩ := mem_firstErrors.mp hb
  exact Reset.of_filter hg ⟨u,a,hb,hu⟩ hk

theorem Reset.echo_start (d : Reset b) {p : ℕ} (hp : p < d.q) :
    max p (ternarySuffix d.echo.dropLast).length + 1 ≤ d.q := by
  rw [d.suffix_echo.eq]
  exact (d.echo_threshold hp).1

private lemma uniqueShape {s s' y y' : List α} (ha : ResetShape s)
    (hb : ResetShape s') (he : s ++ y = s' ++ y') : s = s' ∧ y = y' := by
  obtain ⟨a,b,c,ab,ac,bc,rfl | rfl⟩ := ha <;>
    obtain ⟨a',b',c',ab',ac',bc',rfl | rfl⟩ := hb <;>
    simp only [List.cons_append,List.nil_append,List.cons.injEq] at he ⊢ <;> grind

private lemma uniqueFirst {z z' r r' s : List α} {x x' : α}
    (hz : z ⊆ s) (hz' : z' ⊆ s) (hx : x ∉ s) (hx' : x' ∉ s)
    (he : z ++ x :: r = z' ++ x' :: r') : z = z' ∧ x = x' ∧ r = r' := by
  induction z generalizing z' with
  | nil =>
    cases z' with
    | nil => simpa using he
    | cons a z' =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at he
      exact (hx (hz' (by simp [he.1]))).elim
  | cons a z ih =>
    cases z' with
    | nil =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at he
      exact (hx' (hz (by simp [he.1]))).elim
    | cons b z' =>
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨e,f,g⟩ := ih (List.cons_subset.mp hz).2 (List.cons_subset.mp hz').2 he.2
      exact ⟨by rw [he.1,e],f,g⟩

/-- Once a terminal square's period is chosen, the two marked cuts are canonical. -/
theorem Reset.unique (d f : Reset b) (hq : d.q = f.q) : d = f := by
  have he := d.square.symm.trans f.square
  have hl := congrArg List.length he
  unfold Reset.q at hq
  simp only [List.length_append] at hl
  obtain ⟨hc,hX⟩ := List.append_inj he (by simp only [List.length_append]; omega)
  rw [hX] at hc
  have hP := List.append_cancel_right hc
  have hu := d.suffix_error.unique f.suffix_error
  obtain ⟨hs,hy⟩ := uniqueShape d.shape f.shape hu
  have hdo := d.last.symm.trans (hX.trans f.last)
  rw [hs,hy] at hdo
  have hD' := List.append_cancel_right hdo
  have hlen := congrArg List.length hD'
  simp only [List.length_append,List.length_cons,List.length_nil] at hlen
  obtain ⟨hD,hO⟩ := List.append_inj hD' (by omega)
  have ho := (List.cons.inj hO).1
  have hi := d.first.symm.trans (hD'.trans f.first)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hi
  have hz := d.before
  have hx := d.fresh
  rw [hs] at hz hx
  obtain ⟨hZ,hx',hR⟩ := uniqueFirst hz f.before hx f.fresh hi
  clear * - hP hX hs hy hD ho hZ hx' hR
  cases d
  cases f
  dsimp only at *
  subst_vars
  rfl

end SquareFreeLists


namespace SquareFreeLists.LongError
open Finset
open scoped Classical

variable {α : Type} {p x u w : List α} {b i h q n : ℕ}

/-- A possible terminal square, indexed by the length of one copy. -/
def Ends (w : List α) (q : ℕ) : Prop :=
  ∃ p x : List α, w = p ++ x ++ x ∧ x.length = q

/-- Pass the automaton's short-period test on the last extension. -/
def Pass (b : ℕ) (w : List α) : Prop :=
  ∀ q, Ends w q → 0 < q → b < q

theorem before (hg : Good (u ++ x).dropLast) (hx : x ≠ []) : Good u := by
  rw [List.dropLast_append_of_ne_nil hx] at hg
  intro p a y ha eq
  exact hg p a (y ++ x.dropLast) ha (by rw [eq, List.append_assoc (p ++ a ++ a)])

theorem witness (hw : Good w.dropLast) (bad : ¬ Good w) (pass : Pass b w) :
    ∃ q ∈ Ioc b (w.length/2), Ends w q := by
  by_contra! he
  apply bad
  intro p x y hx eq
  subst w
  by_cases hy : y = []
  · subst y
    rw [List.append_nil] at he pass
    have endx : Ends (p ++ x ++ x) x.length := ⟨p, x, rfl, rfl⟩
    exact he x.length (mem_Ioc.mpr ⟨pass _ endx (List.length_pos_of_ne_nil hx),
      by simp only [List.length_append]; omega⟩) endx
  · exact before hw hy p x [] hx (by simp)

lemma match_of_tail (u : List α) (ha : ShiftMatch x i h) :
    ShiftMatch (u ++ x) i h := by
  obtain ⟨r,a,v,he,hi,hh⟩ := ha
  exact ⟨u ++ r, a, v, by rw [he]; simp only [List.append_assoc], hi, hh⟩

lemma match_in_tail (ha : ShiftMatch (u ++ x) i h) (hlen : i+h ≤ x.length) :
    ShiftMatch x i h := by
  obtain ⟨r,a,v,he,hi,hh⟩ := ha
  rw [List.append_assoc (r ++ a), List.append_assoc] at he
  rcases List.append_eq_append_iff.mp he with ⟨d,_,hd⟩ | ⟨d,_,hd⟩
  · exact ⟨d, a, v, by rw [hd]; simp only [List.append_assoc], hi, hh⟩
  · have l := congrArg List.length hd
    simp only [List.length_append] at l
    have hzero : d.length = 0 := by omega
    have hnil := List.length_eq_zero_iff.mp hzero
    rw [hnil, List.nil_append] at hd
    exact ⟨[], a, v, by rw [← hd]; simp only [List.nil_append, List.append_assoc], hi, hh⟩

/-- If an overlap of shift i reaches the start of x, then x begins and ends
in the same nonempty word of length |x|-i. Two copies of x consequently give
a square crossing the join, strictly before the last letter. -/
theorem match_short (hg : Good (p ++ x ++ x).dropLast) (hi : i < x.length)
    (ha : ShiftMatch (u ++ x) i h) : i + h < x.length := by
  by_contra! hlen
  obtain ⟨r,a,v,he,hv,hh⟩ := ha
  let y := a.take (a.length - (x.length - i))
  let z := a.drop (a.length - (x.length - i))
  have ha : a = y ++ z := (List.take_append_drop _ _).symm
  have hz : z.length = x.length - i := by
    dsimp [z]
    rw [List.length_drop]
    omega
  have hn : z ≠ [] := List.ne_nil_of_length_pos (by omega)
  have he' : u ++ x = (r ++ y) ++ (z ++ v ++ y ++ z) := by
    rw [he, ha]
    simp only [List.append_assoc]
  have hl := congrArg List.length ha
  have hu := congrArg List.length he
  simp only [List.length_append] at hl hu
  have hx := List.append_inj_right he' (by rw [List.length_append]; omega)
  have hg' : Good ((p ++ z ++ v ++ y ++ z ++ z) ++ (v ++ y ++ z)).dropLast := by
    rw [hx] at hg
    simpa only [List.append_assoc] using hg
  have ht : v ++ y ++ z ≠ [] := by simp [hn]
  exact before hg' ht (p ++ z ++ v ++ y) z [] hn (by simp)

theorem match_eq (hg : Good (p ++ x ++ x).dropLast) (hi : i < x.length) :
    ShiftMatch (p ++ x ++ x) i h ↔ ShiftMatch (p ++ x) i h := by
  constructor
  · intro ha
    exact match_of_tail p (match_in_tail ha (match_short hg hi ha).le)
  · intro ha
    exact match_of_tail (p ++ x) (match_in_tail ha (match_short hg hi ha).le)

/-- The longest suffix match at the fixed positive offset i, or zero if absent. -/
noncomputable def overlap (w : List α) (i : ℕ) : ℕ :=
  ((range (i+1)).filter (ShiftMatch w i)).sup id

/-- The raw state before renaming or quotienting by indistinguishability. -/
noncomputable def memory (b : ℕ) (w : List α) : List α × (Fin b → ℕ) :=
  (w.reverse.take b, fun i => overlap w (i.val+1))

theorem memory_eq (hg : Good (p ++ x ++ x).dropLast) (hb : b < x.length) :
    memory b (p ++ x ++ x) = memory b (p ++ x) := by
  apply Prod.ext
  · simp only [memory, List.reverse_append]
    rw [List.take_append_of_le_length (by simpa using hb.le)]
    rw [List.take_append_of_le_length (by simpa using hb.le)]
  · funext i
    change overlap _ _ = overlap _ _
    unfold overlap
    congr 1
    ext h
    simp only [mem_filter, match_eq hg (by have := i.isLt; omega : i.val+1 < x.length)]

/-- Matches are bounded by their offset, with equality exactly at a square. -/
theorem match_le (hm : ShiftMatch w i h) : h ≤ i := by
  obtain ⟨_,_,_,_,hv,hh⟩ := hm
  omega

theorem full_match : ShiftMatch w i i ↔ Ends w i := by
  constructor
  · rintro ⟨p,a,v,he,hi,hh⟩
    have hv : v = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨p,a,by simpa [hv] using he,hh.symm⟩
  · rintro ⟨p,a,he,hi⟩
    exact ⟨p,a,[],by simpa using he,by simp [hi],hi.symm⟩

theorem overlap_le (w : List α) (i : ℕ) : overlap w i ≤ i := by
  unfold overlap
  exact Finset.sup_le_iff.mpr fun h hh => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hh).1)

theorem le_overlap (hm : ShiftMatch w i h) : h ≤ overlap w i := by
  exact le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (match_le hm)),hm⟩)

theorem attained (hi : i ≤ w.length) : ShiftMatch w i (overlap w i) := by
  have hm : ShiftMatch w i 0 := by
    refine ⟨w.take (w.length-i), [], w.drop (w.length-i), ?_, ?_, rfl⟩
    · simp
    · simp only [List.length_nil, List.length_drop]
      omega
  have hm' : 0 ∈ (range (i+1)).filter (ShiftMatch w i) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩
  obtain ⟨j,hj,e⟩ := exists_mem_eq_sup _ ⟨0,hm'⟩ id
  rw [overlap,e]
  exact (mem_filter.mp hj).2

theorem match_pos (hpos : 0 < overlap w i) : ShiftMatch w i (overlap w i) := by
  apply attained
  by_contra! hi
  have hnone : overlap w i ≤ 0 := by
    unfold overlap
    apply Finset.sup_le_iff.mpr
    intro h hh
    obtain ⟨p,a,v,he,hv,_⟩ := (mem_filter.mp hh).2
    rw [he] at hi
    simp only [List.length_append] at hi
    omega
  omega

/-- A positive match after appending z both certifies the letter at the offset
and shortens to a match one letter shorter in the previous word. -/
theorem shrink {z : α} (hm : ShiftMatch (w ++ [z]) (i+1) (h+1)) :
    w.reverse[i]? = some z ∧ ShiftMatch w (i+1) h := by
  obtain ⟨p,a,v,he,hi,hh⟩ := hm
  have hn : a ≠ [] := List.ne_nil_of_length_pos (by omega)
  let r := a.dropLast
  let y := a.getLast hn
  have ha : a = r ++ [y] := (List.dropLast_append_getLast hn).symm
  rw [ha, ← List.append_assoc (p ++ (r ++ [y]) ++ v)] at he
  have hlast : [z] = [y] := List.append_inj_right' he rfl
  have hy := (List.cons.inj hlast).1
  have hw : w = p ++ (r ++ [y]) ++ v ++ r := by
    rw [hlast] at he
    exact List.append_cancel_right he
  rw [ha, List.length_append, List.length_singleton] at hi hh
  refine ⟨?_,⟨p,r,[y] ++ v, ?_,?_,by omega⟩⟩
  · have eq : w = p ++ r ++ [y] ++ (v ++ r) := by rw [hw]; simp [List.append_assoc]
    rw [eq, List.reverse_append, List.getElem?_append_right
      (by rw [List.length_reverse, List.length_append]; omega)]
    rw [show i - (v ++ r).reverse.length = 0 by
      rw [List.length_reverse,List.length_append]; omega]
    simp [hy]
  · rw [hw]; simp [List.append_assoc]
  · simp only [List.length_append,List.length_singleton]
    omega

theorem grow {z : α} (hm : ShiftMatch w (i+1) h)
    (hz : w.reverse[i]? = some z) (hh : h < i+1) : ShiftMatch (w ++ [z]) (i+1) (h+1) := by
  obtain ⟨p,a,v,he,hi,ha⟩ := hm
  cases v with
  | nil => simp only [List.length_nil] at hi; omega
  | cons y v =>
    rw [List.length_cons] at hi
    have eq : w = p ++ a ++ [y] ++ (v ++ a) := by rw [he]; simp [List.append_assoc]
    rw [eq, List.reverse_append, List.getElem?_append_right
      (by rw [List.length_reverse,List.length_append]; omega)] at hz
    rw [show i - (v ++ a).reverse.length = 0 by
      rw [List.length_reverse,List.length_append]; omega] at hz
    have hy : y = z := by simpa using hz
    refine ⟨p,a ++ [z],v,?_,?_,?_⟩
    · rw [he,hy]; simp [List.append_assoc]
    · simp only [List.length_append,List.length_singleton]
      omega
    · simp [ha]

theorem overlap_snoc (hw : Pass b w) (hi : i < b) (z : α) :
    overlap (w ++ [z]) (i+1) =
      if w.reverse[i]? = some z then overlap w (i+1) + 1 else 0 := by
  apply le_antisymm
  · unfold overlap
    apply Finset.sup_le_iff.mpr
    intro h hh
    cases h with
    | zero => exact Nat.zero_le _
    | succ h =>
      obtain ⟨hz,hm⟩ := shrink (mem_filter.mp hh).2
      rw [if_pos hz]
      exact Nat.succ_le_succ (le_overlap hm)
  · split
    · rename_i hz
      have hwlen := (List.getElem?_eq_some_iff.mp hz).choose
      rw [List.length_reverse] at hwlen
      have hm := attained (show i+1 ≤ w.length by omega)
      have hlt : overlap w (i+1) < i+1 := by
        apply lt_of_le_of_ne (overlap_le _ _)
        intro e
        rw [e] at hm
        have := hw _ (full_match.mp hm) (by omega)
        omega
      exact le_overlap (grow hm hz hlt)
    · exact Nat.zero_le _

abbrev State (α : Type) (b : ℕ) := List α × (Fin b → ℕ)

/-- The concrete newest-first transition before letter renaming. -/
noncomputable def advance (s : State α b) (z : α) : State α b :=
  ((z :: s.1).take b, fun i => if s.1[i.val]? = some z then s.2 i + 1 else 0)

def Safe (s : State α b) : Prop := ∀ i : Fin b, s.2 i < i.val + 1

theorem memory_snoc (hw : Pass b w) (z : α) :
    memory b (w ++ [z]) = advance (memory b w) z := by
  apply Prod.ext
  · simp only [memory, advance, List.reverse_append]
    cases b with
    | zero => simp
    | succ b => simp [List.take_take]
  · funext i
    simp only [memory, advance, List.getElem?_take_of_lt i.isLt, overlap_snoc hw i.isLt]

theorem safe_iff : Safe (memory b w) ↔ Pass b w := by
  constructor
  · intro hs i he hi
    by_contra! hb
    have hlt := hs ⟨i-1, by omega⟩
    change overlap w (i-1+1) < i-1+1 at hlt
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hlt
    exact hlt.not_ge (le_overlap (full_match.mpr he))
  · intro hw i
    change overlap w (i.val+1) < i.val+1
    apply lt_of_le_of_ne (overlap_le _ _)
    intro he
    have hm := match_pos (show 0 < overlap w (i.val+1) by omega)
    rw [he] at hm
    have := hw _ (full_match.mp hm) (by omega)
    omega

theorem good_pass (hg : Good w) (b : ℕ) : Pass b w := by
  rintro q ⟨p,x,he,hx⟩ hq
  exact False.elim (hg p x [] (List.ne_nil_of_length_pos (by omega)) (by simpa using he))

theorem good_prev {a : α} (hg : Good (w ++ [a])) : Good w := by
  intro p x y hx eq
  exact hg p x (y ++ [a]) hx (by rw [eq,List.append_assoc (p ++ x ++ x)])

/-- Exactly the graph generated from the empty state by successful transitions. -/
inductive Reachable (b : ℕ) : State α b → Prop where
  | start : Reachable b (memory b [])
  | step {s : State α b} (z : α) : Reachable b s → Safe (advance s z) →
      Reachable b (advance s z)

theorem good_reachable (hg : Good w) (b : ℕ) : Reachable b (memory b w) := by
  induction w using List.reverseRecOn with
  | nil => exact .start
  | append_singleton w a ih =>
    have hpass := good_pass (good_prev hg) b
    rw [memory_snoc hpass]
    apply Reachable.step _ (ih (good_prev hg))
    rw [← memory_snoc hpass, safe_iff]
    exact good_pass hg b

theorem Reachable.bounded {s : State α b} (h : Reachable b s) :
    s.1.length ≤ b ∧ Safe s := by
  induction h with
  | start =>
    refine ⟨List.length_take_le _ _,safe_iff.mpr (good_pass ?_ b)⟩
    intro p x y hx he
    simp [hx] at he
  | step _ _ hs _ => exact ⟨List.length_take_le _ _, hs⟩

abbrev Node (α : Type) (b : ℕ) := {s : State α b // Reachable b s}

def encode (s : Node α b) : (Fin b → Option α) × (Fin b → Fin (b+1)) :=
  (fun i => s.val.1[i.val]?, fun i => ⟨s.val.2 i, by
    have := s.property.bounded.2 i
    omega⟩)

theorem encode_inj : Function.Injective (encode : Node α b → _) := by
  intro s t he
  apply Subtype.ext
  apply Prod.ext
  · apply List.ext_getElem?
    intro i
    by_cases hi : i < b
    · exact congrFun (congrArg Prod.fst he) ⟨i,hi⟩
    · have h := s.property.bounded.1
      have h' := t.property.bounded.1
      rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  · funext i
    exact congrArg Fin.val (congrFun (congrArg Prod.snd he) i)

noncomputable instance nodeFintype [Fintype α] : Fintype (Node α b) :=
  Fintype.ofInjective encode encode_inj

/-- Total indexing map. The default is never used by a successful transition
from a reachable state. -/
noncomputable def nodeOf (s : State α b) : Node α b :=
  if hs : Reachable b s then ⟨s,hs⟩ else ⟨memory b [],.start⟩

noncomputable def state (b : ℕ) (w : List α) : Node α b := nodeOf (memory b w)

theorem state_good (hg : Good w) (b : ℕ) : (state b w).val = memory b w := by
  simp only [state, nodeOf, dif_pos (good_reachable hg b)]

/-- Delete the last q letters. At a terminal square of period q this is reversible. -/
def reduced (q : ℕ) (w : List α) : List α := w.take (w.length-q)

theorem reduced_square (p x : List α) :
    reduced x.length (p ++ x ++ x) = p ++ x := by
  rw [reduced, List.length_append, Nat.add_sub_cancel,
      List.take_append_of_le_length le_rfl, List.take_length]

theorem recover (he : Ends w q) :
    reduced q w ++ (reduced q w).drop ((reduced q w).length-q) = w := by
  obtain ⟨p,x,rfl,rfl⟩ := he
  rw [reduced_square]
  simp

theorem reduced_inj (q : ℕ) :
    Set.InjOn (reduced q : List α → List α) { w | Ends w q } := by
  intro u hu v hv h
  have e := recover hu
  rw [h] at e
  exact e.symm.trans (recover hv)

theorem reduced_spec (hg : Good w.dropLast) (he : Ends w q) (hb : b < q) :
    Good (reduced q w) ∧ (reduced q w).length = w.length-q ∧
      memory b w = memory b (reduced q w) := by
  obtain ⟨p,x,rfl,rfl⟩ := he
  rw [reduced_square]
  exact ⟨before hg (List.ne_nil_of_length_pos (by omega)), by simp only [List.length_append]; omega, memory_eq hg hb⟩

variable [Fintype α] {ι : Type*}

/-- All square-free words of the given length over the fixed finite alphabet. -/
noncomputable def layer (α : Type) [Fintype α] (n : ℕ) : Finset (List α) :=
  (words (List.replicate n (univ : Finset α))).filter Good

theorem mem_layer : w ∈ layer α n ↔ w.length = n ∧ Good w := by
  suffices h : w ∈ words (List.replicate n (univ : Finset α)) ↔ w.length = n by
    rw [layer, mem_filter, h]
  induction n generalizing w with
  | zero =>
    rw [List.replicate_zero, show words ([] : List (Finset α)) = {[]} from rfl]
    simp
  | succ n ih =>
    rw [List.replicate_succ]
    change w ∈ (univ : Finset α).biUnion (fun a =>
      (words (List.replicate n (univ : Finset α))).image (List.cons a)) ↔ _
    cases w <;> simp [mem_biUnion, mem_image, ih]

/-- State-counting row evaluated on an arbitrary signed terminal test. -/
noncomputable def row (σ : List α → ι) (n : ℕ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ w ∈ layer α n, f (σ w)
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum]

/-- A quotient of the raw memory suffices. Thus renaming letters or merging
equivalent states creates no extra hypothesis about the rejected words. -/
def Respects (b : ℕ) (σ : List α → ι) : Prop :=
  ∀ u w, memory b u = memory b w → σ u = σ w

theorem weighted_period {σ : List α → ι} (hσ : Respects b σ)
    (B : Finset (List α)) (hB : ∀ w ∈ B, w.length = n ∧ Good w.dropLast)
    {f : ι → ℝ} (hf : 0 ≤ f) (hq : b < q) :
    (∑ w ∈ B with Ends w q, f (σ w)) ≤ row σ (n-q) f := by
  let S := B.filter fun w => Ends w q
  have spec (w : List α) (hw : w ∈ S) :
      reduced q w ∈ layer α (n-q) ∧ σ w = σ (reduced q w) := by
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    obtain ⟨hlen,hg⟩ := hB w hw
    obtain ⟨h₁,h₂,h₃⟩ := reduced_spec hg he hq
    exact ⟨mem_layer.mpr ⟨h₂.trans (by rw [hlen]), h₁⟩, hσ _ _ h₃⟩
  have inj : Set.InjOn (reduced q) (↑S : Set (List α)) :=
    fun _ hu _ hv h => reduced_inj q (mem_filter.mp hu).2 (mem_filter.mp hv).2 h
  calc
    _ = ∑ w ∈ S, f (σ (reduced q w)) :=
      sum_congr rfl (fun w hw => congrArg f (spec w hw).2)
    _ = ∑ v ∈ S.image (reduced q), f (σ v) := (sum_image (f := fun v => f (σ v)) inj).symm
    _ ≤ ∑ v ∈ layer α (n-q), f (σ v) := by
      apply sum_le_sum_of_subset_of_nonneg (f := fun v => f (σ v)) _ (fun v _ _ => hf _)
      intro v hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      exact (spec w hw).1

theorem weighted_error {σ : List α → ι} (hσ : Respects b σ)
    (B : Finset (List α))
    (hB : ∀ w ∈ B, w.length = n ∧ Good w.dropLast ∧ ¬ Good w ∧ Pass b w)
    {f : ι → ℝ} (hf : 0 ≤ f) :
    (∑ w ∈ B, f (σ w)) ≤ ∑ q ∈ Ioc b (n/2), row σ (n-q) f := by
  calc
    _ ≤ ∑ w ∈ B, ∑ q ∈ Ioc b (n/2), if Ends w q then f (σ w) else 0 := by
      apply sum_le_sum
      intro w hw
      obtain ⟨hlen,hg,hbad,hpass⟩ := hB w hw
      obtain ⟨q,hq,he⟩ := witness hg hbad hpass
      rw [hlen] at hq
      apply le_trans _ (single_le_sum _ hq)
      · rw [if_pos he]
      · intro i _
        split
        · exact hf _
        · exact le_rfl
    _ = ∑ q ∈ Ioc b (n/2), ∑ w ∈ B with Ends w q, f (σ w) := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ _ := by
      apply sum_le_sum
      intro q hq
      exact weighted_period hσ B (fun w hw => ⟨(hB w hw).1, (hB w hw).2.1⟩) hf (mem_Ioc.mp hq).1

def snoc (z : List α × α) := z.1 ++ [z.2]

omit [Fintype α] in
private theorem snoc_inj : Function.Injective (snoc : List α × α → List α) := by
  rintro ⟨u,a⟩ ⟨w,c⟩ he
  change u ++ [a] = w ++ [c] at he
  have h := congrArg List.dropLast he
  rw [List.dropLast_concat, List.dropLast_concat] at h
  subst w
  have ac := List.append_cancel_left he
  simp only [List.cons.injEq, and_true] at ac
  rw [ac]

/-- Short-period-admissible children of all valid length-n parents. -/
noncomputable def stepped (α : Type) [Fintype α] (b n : ℕ) : Finset (List α) :=
  (((layer α n) ×ˢ (univ : Finset α)).filter (fun z => Pass b (snoc z))).image snoc

theorem mem_stepped :
    w ∈ stepped α b n ↔ w.length = n+1 ∧ Good w.dropLast ∧ Pass b w := by
  constructor
  · intro h
    obtain ⟨⟨u,a⟩,hs,rfl⟩ := mem_image.mp h
    obtain ⟨hm,hpass⟩ := mem_filter.mp hs
    obtain ⟨hlen,hg⟩ := mem_layer.mp (mem_product.mp hm).1
    exact ⟨by simp [snoc,hlen], by simpa [snoc] using hg, hpass⟩
  · rintro ⟨hlen,hg,hp⟩
    have hw : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    have he : snoc (w.dropLast,w.getLast hw) = w := List.dropLast_append_getLast hw
    refine mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_product.mpr ⟨?_,mem_univ _⟩, ?_⟩, he⟩
    · exact mem_layer.mpr ⟨by simp [hlen],hg⟩
    · rwa [he]

theorem good_stepped (b n : ℕ) :
    (stepped α b n).filter Good = layer α (n+1) := by
  ext w
  rw [mem_filter, mem_stepped, mem_layer]
  refine ⟨fun h => ⟨h.1.1,h.2⟩, ?_⟩
  rintro ⟨hl,hg⟩
  refine ⟨⟨hl,?_,?_⟩,hg⟩
  · have hw : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    intro p x y hx he
    exact hg p x (y ++ [w.getLast hw]) hx (by
      rw [← List.append_assoc, ← he, List.dropLast_append_getLast])
  · rintro q ⟨p,x,he,hx⟩ hq
    exact False.elim (hg p x [] (List.ne_nil_of_length_pos (by omega)) (by simpa using he))

/-- The operator need only represent the extension rule at genuine words. -/
def Represents (b : ℕ) (σ : List α → ι) (Q : Module.End ℝ (ι → ℝ)) : Prop :=
  ∀ u, Good u → ∀ f, Q f (σ u) = ∑ a : α,
    if Pass b (u ++ [a]) then f (σ (u ++ [a])) else 0

theorem Represents.step {σ : List α → ι} {Q : Module.End ℝ (ι → ℝ)}
    (rep : Represents b σ Q) (n : ℕ) (f : ι → ℝ) :
    row σ n (Q f) = ∑ w ∈ stepped α b n, f (σ w) := by
  rw [stepped, sum_image snoc_inj.injOn, sum_filter, sum_product]
  change (∑ u ∈ layer α n, Q f (σ u)) = _
  exact sum_congr rfl (fun u hu => rep u (mem_layer.mp hu).2 f)

theorem Represents.loss {σ : List α → ι} {Q : Module.End ℝ (ι → ℝ)}
    (rep : Represents b σ Q) (n : ℕ) (f : ι → ℝ) :
    ternaryError Q (row σ) (n+1) f =
      ∑ w ∈ stepped α b n with ¬ Good w, f (σ w) := by
  change row σ n (Q f) - row σ (n+1) f = _
  rw [rep.step, ← sum_filter_add_sum_filter_not _ Good, good_stepped]
  change row σ (n+1) f + _ - row σ (n+1) f = _
  exact add_sub_cancel_left _ _

/-- The long-error hypothesis in TernaryModel follows from the local transition
rule and factorization through the raw memory. -/
theorem model {σ : List α → ι} {Q : Module.End ℝ (ι → ℝ)}
    (hσ : Respects b σ) (rep : Represents b σ Q) (mono : Monotone Q) :
    TernaryModel Q (row σ) b := by
  refine ⟨mono,?_,?_⟩
  · intro n f g h
    change (∑ w ∈ layer α n, f (σ w)) ≤ ∑ w ∈ layer α n, g (σ w)
    exact sum_le_sum fun w _ => h _
  · rintro (_|n) hn f hf
    · omega
    rw [rep.loss]
    refine ⟨sum_nonneg (fun w _ => hf (σ w)), weighted_error hσ _ ?_ hf⟩
    intro w hw
    obtain ⟨hw,hbad⟩ := mem_filter.mp hw
    obtain ⟨hl,hg,hpass⟩ := mem_stepped.mp hw
    exact ⟨hl,hg,hbad,hpass⟩

/-- A concrete finite-state operator before renaming or taking a quotient.
Every possible letter has its own unit multiplicity. -/
noncomputable def transition (α : Type) [Fintype α] (b : ℕ) :
    Module.End ℝ (Node α b → ℝ) where
  toFun f s := ∑ z : α, if Safe (advance s.val z) then f (nodeOf (advance s.val z)) else 0
  map_add' f g := by
    funext s
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    split <;> simp
  map_smul' c f := by
    funext s
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    apply sum_congr rfl
    intro z _
    split <;> simp

theorem transition_mono (α : Type) [Fintype α] (b : ℕ) :
    Monotone (transition α b) := by
  intro f g h s
  change (∑ z : α, if Safe (advance s.val z) then f (nodeOf (advance s.val z)) else 0) ≤
    ∑ z : α, if Safe (advance s.val z) then g (nodeOf (advance s.val z)) else 0
  apply sum_le_sum
  intro z _
  split
  · exact h _
  · exact le_rfl

theorem transition_represents (α : Type) [Fintype α] (b : ℕ) :
    Represents b (state b) (transition α b) := by
  intro w hw f
  change (∑ z : α, if Safe (advance (state b w).val z) then
    f (nodeOf (advance (state b w).val z)) else 0) = _
  rw [state_good hw]
  apply sum_congr rfl
  intro z _
  rw [← memory_snoc (good_pass hw b)]
  simp only [safe_iff, state]

/-- No hypotheses on the alphabet beyond finiteness. For the three-letter
problem use α = Fin 3 and b = 36. -/
theorem concrete (α : Type) [Fintype α] (b : ℕ) :
    TernaryModel (transition α b) (row (state b)) b :=
  model (fun _ _ h => congrArg nodeOf h) (transition_represents α b) (transition_mono α b)

end SquareFreeLists.LongError


namespace SquareFreeLists.Reversal
open Finset LongError
open scoped Classical

abbrev Letter := Fin 3
abbrev Relabel := Equiv.Perm Letter

variable {α : Type} {w s t : List α} {b k : ℕ}

theorem good_reverse (h : Good w) : Good w.reverse := by
  intro p x y hx he
  have eq := congrArg List.reverse he
  apply h y.reverse x.reverse p.reverse (by simpa)
  simpa [List.append_assoc] using eq

theorem good_map (π : Equiv.Perm α) (h : Good w) : Good (w.map π) := by
  intro p x y hx he
  have eq := congrArg (List.map π.symm) he
  apply h (p.map π.symm) (x.map π.symm) (y.map π.symm) (by simpa)
  simpa [List.map_map,Function.comp_def] using eq

/-- All length-k continuations of the already specified prefix. -/
noncomputable def continuations [Fintype α] (s : List α) (k : ℕ) : Finset (List α) :=
  (layer α k).filter (fun t => Good (s ++ t))

theorem mem_continuations [Fintype α] :
    t ∈ continuations s k ↔ t.length = k ∧ Good (s ++ t) := by
  rw [continuations, mem_filter, mem_layer]
  refine ⟨fun h => ⟨h.1.1,h.2⟩, ?_⟩
  rintro ⟨hlen,hg⟩
  refine ⟨⟨hlen,?_⟩,hg⟩
  intro p x y hx he
  apply hg (s ++ p) x y hx
  rw [he]
  simp [List.append_assoc]

/-- The unnormalized number F(s,k), cast to the field of the linear comparisons. -/
noncomputable def F [Fintype α] (s : List α) (k : ℕ) : ℝ :=
  (continuations s k).card

theorem zero_later [Fintype α] {j : ℕ} (hz : F s j = 0) (hjk : j ≤ k) :
    F s k = 0 := by
  have he : continuations s j = ∅ := by simpa [F] using hz
  have hempty : continuations s k = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨hlen,hg⟩ := mem_continuations.mp ht
    have htake : t.take j ∈ continuations s j := by
      refine mem_continuations.mpr ⟨by simp [hlen,min_eq_left hjk],?_⟩
      intro p x y hx eq
      apply hg p x (y ++ t.drop j) hx
      rw [← List.append_assoc, ← eq, List.append_assoc,List.take_append_drop]
    rw [he] at htake
    exact notMem_empty _ htake
  simp [F,hempty]

/-- Seeing two distinct ternary letters determines a relabeling uniquely. -/
def Two (s : List Letter) : Prop := ∃ a ∈ s, ∃ b ∈ s, a ≠ b

theorem two_of_good {s : List Letter} (hs : Good s) (hl : 2 ≤ s.length) : Two s := by
  match s with
  | [] | [_] => simp at hl
  | a :: c :: r =>
    refine ⟨a,by simp,c,by simp,?_⟩
    rintro rfl
    exact hs [] [a] r (by simp) rfl

theorem perm_unique {s : List Letter} (hs : Two s) {π τ : Relabel}
    (he : s.map π = s.map τ) : π = τ := by
  obtain ⟨a,ha,c,hc,hac⟩ := hs
  have ea := List.map_inj_left.mp he a ha
  have ec := List.map_inj_left.mp he c hc
  apply Equiv.ext
  intro x
  by_cases hxa : x = a
  · exact hxa.symm ▸ ea
  by_cases hxc : x = c
  · exact hxc.symm ▸ ec
  have three : ∀ a c y z : Fin 3, a ≠ c → y ≠ a → y ≠ c → z ≠ a → z ≠ c → y = z := by decide
  exact three (π a) (π c) (π x) (τ x) (π.injective.ne hac)
    (π.injective.ne hxa) (π.injective.ne hxc)
    (by rw [ea]; exact τ.injective.ne hxa) (by rw [ec]; exact τ.injective.ne hxc)

/-- On the newest-first memory, a forward prefix of the reversed word is read
in its original order. No reversal of s is made in the test. -/
def OrbitPrefix (s w : List Letter) : Prop :=
  ∃ π : Relabel, s.map π <+: w

noncomputable def indicator (s : List Letter) (a : Node Letter b) : ℝ :=
  if OrbitPrefix s a.val.1 then 1 else 0

theorem indicator_nonneg (s : List Letter) : 0 ≤ (indicator s : Node Letter b → ℝ) := by
  intro a
  change (0 : ℝ) ≤ _
  unfold indicator
  split <;> norm_num

theorem indicator_state {s w : List Letter} (hl : s.length ≤ b) (hg : Good w) :
    indicator s (state b w) = if OrbitPrefix s w.reverse then 1 else 0 := by
  have ho : OrbitPrefix s (w.reverse.take b) ↔ OrbitPrefix s w.reverse := by
    unfold OrbitPrefix
    simp only [List.prefix_iff_eq_take,List.length_map,List.take_take,min_eq_left hl]
  rw [indicator,state_good hg]
  simp only [memory,ho]

/-- The same F used in the certificate starts at the original ternary count. -/
theorem F_empty (n : ℕ) : F ([] : List Letter) n = (ternary n : ℝ) := by
  have he : continuations ([] : List Letter) n = layer Letter n := by
    ext w
    rw [mem_continuations,mem_layer,List.nil_append]
  rw [F,he]
  rfl

theorem F_nonneg [Fintype α] (s : List α) (k : ℕ) : 0 ≤ F s k :=
  Nat.cast_nonneg _

theorem F_bad [Fintype α] (hs : ¬ Good s) (k : ℕ) : F s k = 0 := by
  have he : continuations s k = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    have hg := (mem_continuations.mp ht).2
    apply hs
    intro p x y hx eq
    exact hg p x (y ++ t) hx (by rw [eq, List.append_assoc (p ++ x ++ x)])
  simp [F,he]

theorem F_zero [Fintype α] (hs : Good s) : F s 0 = 1 := by
  have he : continuations s 0 = {[]} := by
    ext t
    rw [mem_continuations,mem_singleton]
    refine ⟨fun h => List.length_eq_zero_iff.mp h.1,?_⟩
    rintro rfl
    exact ⟨rfl,by simpa using hs⟩
  simp [F,he]

theorem F_suffix_le [Fintype α] (h : s <:+ w) (k : ℕ) : F w k ≤ F s k := by
  obtain ⟨u,rfl⟩ := h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t ht
  obtain ⟨hlen,hg⟩ := mem_continuations.mp ht
  refine mem_continuations.mpr ⟨hlen,?_⟩
  intro p x y hx he
  apply hg (u ++ p) x y hx
  rw [List.append_assoc, he]
  simp [List.append_assoc]

theorem F_relabel [Fintype α] (π : Equiv.Perm α) (s : List α) (k : ℕ) :
    F (s.map π) k = F s k := by
  unfold F
  apply congrArg Nat.cast
  symm
  apply card_bij (fun t _ => t.map π)
  · intro t ht
    obtain ⟨hlen,hg⟩ := mem_continuations.mp ht
    exact mem_continuations.mpr ⟨by simp [hlen],by simpa using good_map π hg⟩
  · intro t _ u _ he
    simpa [List.map_map,Function.comp_def] using congrArg (List.map π.symm) he
  · intro t ht
    obtain ⟨hlen,hg⟩ := mem_continuations.mp ht
    refine ⟨t.map π.symm,mem_continuations.mpr ⟨by simp [hlen],?_⟩,?_⟩
    · simpa [List.map_map,Function.comp_def] using good_map π.symm hg
    · simp [List.map_map,Function.comp_def]

theorem F_step [Fintype α] (s : List α) (k : ℕ) :
    F s (k+1) = ∑ a : α, F (s ++ [a]) k := by
  have he : continuations s (k+1) = (univ : Finset α).biUnion
      (fun a => (continuations (s ++ [a]) k).image (List.cons a)) := by
    ext t
    cases t <;> simp [mem_biUnion,mem_image,mem_continuations]
  unfold F
  rw [he,card_biUnion,Nat.cast_sum]
  · apply sum_congr rfl
    intro a _
    rw [card_image_of_injective _ List.cons_injective]
  · intro a _ c _ hac
    apply disjoint_left.mpr
    intro w ha hc
    obtain ⟨t,_,rfl⟩ := mem_image.mp ha
    obtain ⟨u,_,heq⟩ := mem_image.mp hc
    exact hac (List.cons.inj heq).1.symm

def build (s : List Letter) (z : Relabel × List Letter) : List Letter :=
  ((s ++ z.2).map z.1).reverse

/-- The six relabelings times the genuine continuations are in bijection with
the accepted words counted by the terminal indicator. -/
theorem orbit_card {s : List Letter} (hs : Two s) (k : ℕ) :
    6 * (continuations s k).card =
      ((layer Letter (k+s.length)).filter (fun w => OrbitPrefix s w.reverse)).card := by
  have hrel : (univ : Finset Relabel).card = 6 := by
    rw [card_univ,Fintype.card_perm]
    norm_num [Letter,Nat.factorial]
  rw [← hrel, ← card_product]
  apply card_bij (fun z _ => build s z)
  · rintro ⟨π,t⟩ h
    obtain ⟨ht,hg⟩ := mem_continuations.mp (mem_product.mp h).2
    refine mem_filter.mpr ⟨mem_layer.mpr ⟨?_,good_reverse (good_map π hg)⟩,π,?_⟩
    · simp [build,ht]
    · simp [build]
  · rintro ⟨π,t⟩ _ ⟨τ,u⟩ _ he
    simp only [build,List.reverse_inj,List.map_append] at he
    obtain ⟨hp,ht⟩ := List.append_inj he (by simp)
    have ep := perm_unique hs hp
    subst τ
    have et : t = u := by
      simpa [List.map_map,Function.comp_def] using congrArg (List.map π.symm) ht
    rw [et]
  · intro w hw
    obtain ⟨hl, hg⟩ := mem_layer.mp (mem_filter.mp hw).1
    obtain ⟨π,t,ht⟩ := (mem_filter.mp hw).2
    have hpre : s ++ t.map π.symm = w.reverse.map π.symm := by
      rw [← ht]
      simp [List.map_map,Function.comp_def]
    refine ⟨(π,t.map π.symm),mem_product.mpr ⟨mem_univ _,mem_continuations.mpr ⟨?_,?_⟩⟩,?_⟩
    · have len := congrArg List.length ht
      simp only [List.length_append,List.length_map,List.length_reverse] at len
      simp only [List.length_map]
      omega
    · rw [hpre]
      exact good_map π.symm (good_reverse hg)
    · simp [build,List.map_map,Function.comp_def,ht]

theorem reversal {s : List Letter} (hs : Two s) (hl : s.length ≤ b) (k : ℕ) :
    6 * F s k = row (state b) (k+s.length) (indicator s) := by
  change 6 * F s k = ∑ w ∈ layer Letter (k+s.length), indicator s (state b w)
  have h := sum_congr (s₁ := layer Letter (k+s.length)) rfl
    (fun w hw => indicator_state hl (mem_layer.mp hw).2)
  rw [h, sum_boole]
  unfold F
  exact_mod_cast orbit_card hs k

/-- Evaluate a row at time zero by the distinguished initial state. -/
theorem at_zero (b : ℕ) (f : Node Letter b → ℝ) :
    row (state b) 0 f = f (state b []) := by
  have h : layer Letter 0 = {[]} := by
    ext w
    rw [mem_layer,mem_singleton]
    refine ⟨fun t => List.length_eq_zero_iff.mp t.1, ?_⟩
    rintro rfl
    exact ⟨rfl,fun p x y hx he => by simp [hx] at he⟩
  change (∑ w ∈ layer Letter 0, f (state b w)) = _
  rw [h,sum_singleton]

/-- Exact prefix counts before the first possible loss. -/
theorem short_count {s : List Letter} (hs : Two s) (hl : s.length ≤ b)
    (hn : k+s.length ≤ 2*b+1) :
    6 * F s k = ((transition Letter b)^(k+s.length)) (indicator s) (state b []) := by
  rw [reversal hs hl, (concrete Letter b).short (indicator_nonneg _) hn, at_zero]

noncomputable abbrev Q := transition Letter 36
noncomputable abbrev U := row (state 36 : List Letter → Node Letter 36)
noncomputable def weight : Node Letter 36 → ℝ := (Q^120) (fun _ => 1)
noncomputable def W (n : ℕ) : ℝ := U n weight / (6 * 40956113984280)

private theorem power_nonneg (n : ℕ) : 0 ≤ (Q^n) (fun _ => 1) := by
  have h := (concrete Letter 36).monoPower n
    (show (0 : Node Letter 36 → ℝ) ≤ (fun _ => 1) from fun _ => zero_le_one)
  rw [map_zero] at h
  exact h

theorem weight_nonneg : 0 ≤ weight := by
  unfold weight
  exact power_nonneg 120

theorem short_weight {n : ℕ} (hn : n ≤ 73) :
    W n = (Q^(n+120)) (fun _ => 1) (state 36 []) / (6 * 40956113984280) := by
  unfold W U
  rw [(concrete Letter 36).short weight_nonneg hn, at_zero, pow_add, Module.End.mul_apply]
  rfl

/-- Three finite checks on the weight vector. -/
structure WeightChecks : Prop where
  start : 0 < weight (state 36 [])
  lower : (1301769 / 1000000 : ℝ) • weight ≤ Q weight
  upper : Q weight ≤ (130177 / 100000 : ℝ) • weight

theorem WeightChecks.growth (h : WeightChecks) (n : ℕ) :
    0 < W n ∧ (130143 / 100000) * W n ≤ W (n+1) ∧
      W (n+1) ≤ (130177 / 100000) * W n := by
  exact (concrete Letter 36).growth36 weight_nonneg (by rw [at_zero]; exact h.start)
    h.lower h.upper n

/-- With all counting identities discharged, the hypotheses on the proof of the
uniform table are the finite weight and history comparisons and simple side conditions. -/
theorem uniform {s : List Letter} (hs : Good s) (h₂ : 2 ≤ s.length) (hl : s.length ≤ 13)
    {d L H P N : ℝ} (hd : 0 < d) (hw : WeightChecks)
    (cert : TernaryCertificate Q U weight (indicator s) 36 s.length 50 84 100 d L H P N)
    (hk : 50 ≤ k) :
    let β : ℝ := 130143 / 100000
    let A : ℝ := 130177 / 100000
    let J := ((β^36)⁻¹ / (β-1)) * (A/β)^100
    (40956113984280/d) * (1 - (1-L)*(A/β)^84 - P*J) ≤ F s k / W k ∧
      F s k / W k ≤ (40956113984280/d) * (1 + (H-1)*(A/β)^84 + N*J) := by
  exact (concrete Letter 36).continuation36 weight_nonneg (by rw [at_zero]; exact hw.start)
    hw.lower hw.upper hl hd cert hk (reversal (two_of_good hs h₂) (by omega) k)

end SquareFreeLists.Reversal

namespace SquareFreeLists
open Finset
open scoped Classical
variable {α : Type} {n p : ℕ} {β : ℝ} {W ρ : ℕ → ℝ}
  {b : List α}

theorem length_of_mem_words {P : List (Finset α)} (hb : b ∈ words P) :
    b.length = P.length := by
  induction P generalizing b with
  | nil =>
    have he : b = [] := mem_singleton.mp hb
    simp [he]
  | cons A P ih =>
    change b ∈ A.biUnion (fun a => (words P).image (List.cons a)) at hb
    obtain ⟨x,_,hs⟩ := mem_biUnion.mp hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    simp [ih hu]

theorem firstErrorLength {L : List (Finset α)} {keep : List α → Prop}
    (hb : b ∈ firstErrors L keep) : b.length ≤ L.length := by
  obtain ⟨_,_,P,A,R,u,a,rfl,hu,_,_,rfl⟩ := mem_firstErrors.mp hb
  simp only [List.length_append, List.length_cons, List.length_nil, length_of_mem_words hu]
  omega

/-- The echo weight depends only on the prefix at which it is charged. -/
noncomputable def echoStart (p : ℕ) (v : List α) : ℕ :=
  max p (ternarySuffix v.dropLast).length + 1

noncomputable def echoBudget (n p : ℕ) (W ρ : ℕ → ℝ) (v : List α) : ℝ :=
  if FreshEdge v ∧ p < v.dropLast.length ∧ 3 ≤ n-v.length ∧
     p + 3 ≤ n-v.length + (ternarySuffix v.dropLast).length
  then ρ (n-v.length) * W (n-v.length) else 0

theorem echoBudget_nonneg (hw : ∀ j, 0 ≤ W j) (hr : ∀ j, 0 ≤ ρ j)
    (v : List α) : 0 ≤ echoBudget n p W ρ v := by
  unfold echoBudget
  split
  · exact mul_nonneg (hr _) (hw _)
  · exact le_rfl

/-- One possible first charge in units of the first edge's weight. -/
noncomputable def share (β M rate : ℝ) (p c a r h : ℕ) : ℝ :=
  (β ^ (a+r+h+r))⁻¹ *
    max (M - rate * β ^ max (p+1-h) (c+r) * (1 - (β ^ max 2 h)⁻¹)) 0

theorem share_nonneg (hβ : 0 < β) (M rate : ℝ) (p c a r h : ℕ) :
    0 ≤ share β M rate p c a r h :=
  mul_nonneg (by positivity) (le_max_right _ _)

namespace Reset
variable (d : Reset b)

theorem echo_active (hp : p < d.q) (hb : b.length ≤ n) :
    echoBudget n p W ρ d.echo = ρ (n-d.echo.length) * W (n-d.echo.length) := by
  obtain ⟨ha,hq,he,_,_,_,hc,_⟩ := d.parameters
  obtain ⟨_,hdrop,_⟩ := d.echo_threshold hp
  have ht := d.echo_valid.lengths
  unfold echoBudget
  rw [if_pos]
  rw [d.suffix_echo.eq]
  exact ⟨d.fresh_echo,hdrop,by omega,by unfold e at he; omega⟩

theorem first_active (hp : p < d.q) (hb : b.length ≤ n) :
    FreshEdge d.t ∧ p + 1 ≤ n-d.t.length := by
  obtain ⟨_,_,_,_,_,hl,_,_⟩ := d.parameters
  exact ⟨d.fresh_t,by omega⟩

theorem share_covers (hp : p < d.q) (hb : b.length ≤ n) (hβ : 1 < β)
    (hw : ∀ j, 0 ≤ W j) (grow : ∀ j, β * W j ≤ W (j+1))
    (hr : ∀ j, 0 ≤ ρ j) (M : ℝ) :
    M * W (n-b.length) ≤
      W (n-d.t.length) * share β M (ρ (n-d.echo.length)) p d.c d.a d.r d.h +
      echoBudget n p W ρ d.echo * (β ^ echoStart p d.echo / β ^ d.q) *
        (1 - (β ^ max 2 d.h)⁻¹) := by
  have hpos : 0 ≤ β := by linarith
  obtain ⟨ha,hq,he,_,_,hl,hc,_⟩ := d.parameters
  obtain ⟨hh,hlt,_,hv⟩ := d.echo_valid.lengths
  have hu : β ^ (d.q+d.r) * W (n-b.length) ≤ W (n-d.t.length) := by
    rw [show n-d.t.length = (n-b.length)+(d.q+d.r) by omega]
    exact ternary_iterate (n:=n) hpos (fun i _ => grow i) _ _ (by omega)
  have hv' : β ^ (d.q-d.h) * W (n-b.length) ≤ W (n-d.echo.length) := by
    rw [show n-d.echo.length = (n-b.length)+(d.q-d.h) by omega]
    exact ternary_iterate (n:=n) hpos (fun i _ => grow i) _ _ (by omega)
  have heq : echoStart p d.echo = max p d.e + 1 := by
    rw [echoStart,d.suffix_echo.eq]; rfl
  have cover := cover_by_two (M:=M) hβ (hr (n-d.echo.length)) (hw (n-b.length))
    d.q d.r d.h (echoStart p d.echo) (max 2 d.h) hlt.le
    (by rw [heq]; omega) hu hv'
  have hs : echoStart p d.echo - d.h = max (p+1-d.h) (d.c+d.r) := by
    rw [heq]; exact (d.echo_threshold hp).2.2
  rw [hs,div_eq_mul_inv (W _),mul_assoc (W _)] at cover
  rw [d.echo_active hp hb,share,← hq]
  exact cover

end Reset
end SquareFreeLists

namespace SquareFreeLists.FirstPrice
open scoped Classical

variable {α : Type}

/-- Absolute offset and complete preceding palette block for each outsider. -/
def entries (a : ℕ) (Y : List α) : List (Option α) → List (ℕ × List α)
  | [] => [(a,Y)]
  | none :: xs => (a,Y) :: entries (a + (Y.length + 1)) [] xs
  | some z :: xs => entries a (z :: Y) xs

noncomputable def encode (s l : List α) : List (Option α) :=
  l.reverse.map fun z => if z ∈ s then some z else none

noncomputable def history (s v : List α) : List (Option α) :=
  encode s (v.take (v.length - (s.length + 1)))

structure Admissible (s Y : List α) (p a : ℕ) (y : List α) (h : ℕ) : Prop where
  palette : y ⊆ s
  good : Good (s ++ y)
  fits : 1 ≤ h ∧ h ≤ Y.length + 1
  period : p < a + y.length + h
  append : Good (s ++ y ++ Y.drop (Y.length - (h-1)))
  mismatch : ∀ (l : List α) (z : α) (pre : List α),
    Y = l ++ [z] ++ Y.drop (Y.length - (h-1)) → s ++ y ≠ pre ++ [z]

theorem charges_eq_map (cost : ℕ → List α → ℝ) (a : ℕ) (Y : List α) (xs : List (Option α)) :
    charges cost a Y xs = (entries a Y xs).map (fun u => cost u.1 u.2) := by
  induction xs generalizing a Y with
  | nil => rfl
  | cons z xs ih => cases z <;> simp [charges,entries,ih]

theorem entries_lower (a : ℕ) (Y : List α) (xs : List (Option α)) :
    ∀ i ∈ (entries a Y xs).map Prod.fst, a ≤ i := by
  induction xs generalizing a Y with
  | nil => simp [entries]
  | cons z xs ih =>
    cases z with
    | some z => exact ih a (z :: Y)
    | none =>
      intro i hi
      rw [entries,List.map_cons,List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact le_rfl
      exact (Nat.le_add_right _ _).trans (ih _ _ i hi)

theorem entries_offsets_nodup (a : ℕ) (Y : List α) (xs : List (Option α)) :
    ((entries a Y xs).map Prod.fst).Nodup := by
  induction xs generalizing a Y with
  | nil => simp [entries]
  | cons z xs ih =>
    cases z with
    | some z => exact ih a (z :: Y)
    | none =>
      rw [entries,List.map_cons,List.nodup_cons]
      refine ⟨fun h => ?_,ih _ _⟩
      have := entries_lower _ _ _ a h
      omega

theorem entries_nodup (a : ℕ) (Y : List α) (xs : List (Option α)) :
    (entries a Y xs).Nodup := List.Nodup.of_map _ (entries_offsets_nodup a Y xs)

private theorem encode_snoc (s l : List α) (x : α) :
    encode s (l ++ [x]) = (if x ∈ s then some x else none) :: encode s l := by
  simp [encode]

private theorem allowed_aux (s l Y : List α) (hg : Good (l ++ Y)) (hy : Y ⊆ s) :
    Allowed (fun Z => Good Z ∧ Z ⊆ s) Y (encode s l) := by
  induction l using List.reverseRecOn generalizing Y with
  | nil => exact ⟨hg.right,hy⟩
  | append_singleton l x ih =>
    rw [encode_snoc]
    by_cases hx : x ∈ s
    · rw [if_pos hx,Allowed]
      exact ih _ (by simpa using hg) (List.cons_subset.mpr ⟨hx,hy⟩)
    rw [if_neg hx,Allowed]
    exact ⟨⟨hg.right,hy⟩,ih [] (by simpa using hg.left.left) (List.nil_subset _)⟩

theorem history_allowed (s v : List α) (hg : Good v) :
    Allowed (fun Y => Good Y ∧ Y ⊆ s) [] (history s v) := by
  unfold history
  apply allowed_aux _ _ _ _ (List.nil_subset _)
  rw [List.append_nil]
  apply Good.left (r := v.drop (v.length - (s.length + 1)))
  rwa [List.take_append_drop]

private lemma skipBlock (s l Z : List α) (hz : Z ⊆ s) (a : ℕ) (Y : List α) :
    entries a Y (encode s (l ++ Z)) = entries a (Z ++ Y) (encode s l) := by
  induction Z using List.reverseRecOn generalizing Y with
  | nil => simp
  | append_singleton Z x ih =>
    have hx : x ∈ s := hz (by simp)
    rw [← List.append_assoc,encode_snoc,if_pos hx,entries]
    rw [ih (fun _ h => hz (List.mem_append_left _ h))]
    simp

/-- Locate an outsider at an arbitrary depth in the scan. -/
private lemma visit {s l : List α} {x : α} (hx : x ∉ s) (z : List α)
    (a : ℕ) (Y : List α) :
    entries (a + (Y.length + 1) + z.length) [] (encode s l) ⊆
      entries a Y (encode s (l ++ [x] ++ z)) := by
  induction z using List.reverseRecOn generalizing a Y with
  | nil =>
    simp only [List.length_nil,Nat.add_zero,List.append_nil,encode_snoc,if_neg hx,entries]
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  | append_singleton z t ih =>
    rw [← List.append_assoc,encode_snoc]
    have len : (z ++ [t]).length = z.length + 1 := by simp
    by_cases ht : t ∈ s
    · rw [if_pos ht,entries]
      have he : a + (Y.length + 1) + (z ++ [t]).length =
          a + ((t :: Y).length + 1) + z.length := by rw [List.length_cons]; omega
      rw [he]
      exact ih a (t :: Y)
    rw [if_neg ht,entries]
    have he : a + (Y.length + 1) + (z ++ [t]).length =
        a + (Y.length + 1) + (([] : List α).length + 1) + z.length := by
      rw [List.length_nil]; omega
    rw [he]
    exact List.subset_cons_of_subset _ (ih _ [])

/-- The omitted part is empty or ends with an outsider. -/
def Boundary (s p : List α) : Prop := p = [] ∨ ∃ l x, p = l ++ [x] ∧ x ∉ s

/-- The longest palette block at the right end of l. -/
structure Block (s l Y : List α) : Prop where
  palette : Y ⊆ s
  split : ∃ p, l = p ++ Y ∧ Boundary s p

variable {s l Y : List α}

theorem Block.suffix (h : Block s l Y) : Y <:+ l := by
  obtain ⟨p,e,_⟩ := h.split
  exact ⟨p,e.symm⟩

theorem Block.longest (h : Block s l Y) {Z : List α} (hz : Z <:+ l) (hp : Z ⊆ s) :
    Z.length ≤ Y.length := by
  obtain ⟨p,e,rfl | ⟨u,x,rfl,hx⟩⟩ := h.split
  · simpa [e] using hz.length_le
  by_contra! lt
  have hs : x :: Y <:+ l := ⟨u,by rw [e]; simp⟩
  have sub := suffixCompare hs hz (by simp; omega)
  exact hx (hp (sub.subset (by simp)))

theorem block_exists (s l : List α) : ∃ Y, Block s l Y := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], List.nil_subset _, [], rfl, Or.inl rfl⟩
  | append_singleton l x ih =>
    by_cases h : x ∈ s
    · obtain ⟨Y,hY,p,hp,hb⟩ := ih
      refine ⟨Y ++ [x],?_,p,by rw [hp,List.append_assoc],hb⟩
      intro a ha
      rcases List.mem_append.mp ha with e | e
      · exact hY e
      have : a = x := by simpa using e
      rwa [this]
    exact ⟨[],List.nil_subset _,l ++ [x],by simp,Or.inr ⟨l,x,rfl,h⟩⟩

theorem Block.entry (h : Block s l Y) (a : ℕ) :
    (a,Y) ∈ entries a [] (encode s l) := by
  obtain ⟨p,he,hp⟩ := h.split
  rw [he,skipBlock _ _ _ h.palette,List.append_nil]
  rcases hp with rfl | ⟨r,z,rfl,hz⟩
  · simp [entries,encode]
  rw [encode_snoc,if_neg hz,entries]
  exact List.mem_cons_self

theorem Block.extend (h : Block s l Y) {z : List α} (hz : z ⊆ s) :
    Block s (l ++ z) (Y ++ z) := by
  obtain ⟨p,e,hp⟩ := h.split
  exact ⟨fun _ ha => (List.mem_append.mp ha).elim (fun h' => h.palette h') (fun h' => hz h'),
    p,by rw [e,List.append_assoc],hp⟩

/-- Positions are counted backwards from the final letter, at offset zero. -/
structure AtOffset (s w : List α) (a : ℕ) (x : α) (Y : List α) : Prop where
  outside : x ∉ s
  position : ∃ l r, w = l ++ [x] ++ r ∧ r.length = a ∧ Block s l Y

end SquareFreeLists.FirstPrice

namespace SquareFreeLists.Reset
open FirstPrice
open scoped Classical
variable {α : Type} {b b' : List α}

theorem same_index (d : Reset b) (f : Reset b') (ht : d.t = f.t)
    (ha : d.a = f.a) (hy : d.y = f.y) (hh : d.h = f.h) : b = b' := by
  have hr : d.r = f.r := congrArg List.length hy
  have hq : d.q = f.q := by
    rw [d.parameters.2.1,f.parameters.2.1,ha,hr,hh]
  have hc : d.P ++ d.X = f.P ++ f.X := by rw [d.center,f.center,ht,hy]
  have hl := congrArg List.length hc
  rw [List.length_append,List.length_append] at hl
  unfold q at hq
  have hx := (List.append_inj hc (by omega)).2
  exact d.square.trans ((congrArg₂ List.append hc hx).trans f.square.symm)

variable (d : Reset b)

theorem history_eq : history d.s d.t = encode d.s (d.P ++ d.D) := by
  have hl : d.t.length - (d.s.length + 1) = (d.P ++ d.D).length := by
    simp only [t,List.length_append,List.length_cons,List.length_nil]; omega
  unfold history
  rw [hl,t,List.append_assoc (d.P ++ d.D)]
  rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length]

theorem offset_eq : d.t = (d.P ++ d.Z) ++ [d.x] ++ (d.R ++ d.s) := by
  unfold t
  rw [List.append_assoc d.P d.D,d.first]
  simp [List.append_assoc]

theorem outsider_entry {Y : List α} (hb : Block d.s (d.P ++ d.Z) Y) :
    (d.a,Y) ∈ entries d.s.length [] (history d.s d.t) := by
  have hc : 0 < d.s.length := by have := d.shape.size; omega
  have hw : d.P ++ d.D ++ [d.o] = (d.P ++ d.Z) ++ [d.x] ++ d.R := by
    rw [List.append_assoc d.P d.D,d.first]
    simp [List.append_assoc]
  have ha : d.s.length - 1 + (([] : List α).length + 1) + d.R.length = d.a := by
    unfold a c
    rw [List.length_nil]
    omega
  have sub := FirstPrice.visit (l := d.P ++ d.Z) d.fresh d.R (d.s.length - 1) []
  rw [ha,← hw,FirstPrice.encode_snoc,if_neg d.outside,entries] at sub
  have h := List.mem_cons.mp (sub (hb.entry d.a))
  rw [d.history_eq]
  rcases h with he | h
  · have he' := congrArg Prod.fst he
    change d.a = d.s.length - 1 at he'
    unfold a c at he'
    omega
  simpa [Nat.sub_add_cancel hc] using h

theorem index_full {p : ℕ} (hp : p < d.q) :
    ∃ Y, AtOffset d.s d.t d.a d.x Y ∧
      (d.a,Y) ∈ entries d.s.length [] (history d.s d.t) ∧
      d.Z = Y.drop (Y.length - (d.h-1)) ∧ Admissible d.s Y p d.a d.y d.h := by
  obtain ⟨H,hh⟩ := block_exists d.s d.P
  have hb := hh.extend d.before
  have hz : (H ++ d.Z).drop ((H ++ d.Z).length - (d.h-1)) = d.Z := by
    simp [h]
  refine ⟨H ++ d.Z,⟨d.fresh,d.P ++ d.Z,d.R ++ d.s,d.offset_eq,List.length_append,hb⟩,
    d.outsider_entry hb,hz.symm,d.after,d.goodUZ.left,?_,?_,?_,?_⟩
  · simp only [h,List.length_append]; omega
  · rw [d.parameters.2.1] at hp
    exact hp
  · rw [hz]
    exact d.goodUZ
  intro l z pre he hu
  rw [hz] at he
  have eh := List.append_cancel_right he
  obtain ⟨r,hr,_⟩ := hh.split
  exact d.mismatch (l := r ++ l) (a := z) (by rw [hr,eh,List.append_assoc]) hu

theorem index {p : ℕ} (hp : p < d.q) :
    ∃ Y, (d.a,Y) ∈ entries d.s.length [] (history d.s d.t) ∧
      Admissible d.s Y p d.a d.y d.h := by
  obtain ⟨Y,_,he,_,ha⟩ := d.index_full hp
  exact ⟨Y,he,ha⟩

end SquareFreeLists.Reset


namespace SquareFreeLists.FirstPrice
open Finset
open scoped Classical
variable {α ι κ : Type}

/-- Charge each positive payment to an admissible entry. The key need only
be injective at fixed offset. Zero-price keys need not be stored. -/
theorem indexedCover (E : Finset (ℕ × List α)) (B : Finset ι) (pay : ι → ℝ)
    (a : ι → ℕ) (key : ι → κ) (valid : ℕ → List α → κ → Prop)
    (possible : ℕ → List α → Finset κ) (term : ℕ → List α → κ → ℝ)
    {W : ℝ} (hw : 0 ≤ W)
    (inj : Set.InjOn (fun b => (a b, key b)) B)
    (assigned : ∀ b ∈ B, 0 < pay b → ∃ Y, (a b,Y) ∈ E ∧ valid (a b) Y (key b) ∧
      pay b ≤ W * term (a b) Y (key b))
    (support : ∀ i Y k, valid i Y k → 0 < term i Y k → k ∈ possible i Y)
    (nn : ∀ i Y, ∀ k ∈ possible i Y, 0 ≤ term i Y k) :
    ∑ b ∈ B, pay b ≤ W * ∑ t ∈ E, ∑ k ∈ possible t.1 t.2, term t.1 t.2 k := by
  let fits (t : ℕ × List α) (b : ι) : Prop :=
    0 < pay b ∧ a b = t.1 ∧ valid t.1 t.2 (key b) ∧ pay b ≤ W * term t.1 t.2 (key b)
  calc
    _ ≤ ∑ t ∈ E, ∑ b ∈ B with fits t b, pay b := by
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro b hb
      have hn (t : ℕ × List α) (_ : t ∈ E) : 0 ≤ if fits t b then pay b else 0 := by
        split
        · rename_i hf
          exact hf.1.le
        · exact le_rfl
      by_cases h : 0 < pay b
      · obtain ⟨Y, hY, hv, hp⟩ := assigned b hb h
        have he : fits (a b,Y) b := ⟨h, rfl, hv, hp⟩
        exact (le_of_eq (if_pos he).symm).trans (single_le_sum hn hY)
      · exact (le_of_not_gt h).trans (sum_nonneg hn)
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro t _
      let S := B.filter (fits t)
      have hsub : S.image key ⊆ possible t.1 t.2 := by
        intro k hk
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hk
        obtain ⟨_, hpos, _, hv, hp⟩ := mem_filter.mp hb
        apply support _ _ _ hv
        by_contra! h
        exact (not_lt_of_ge (hp.trans (mul_nonpos_of_nonneg_of_nonpos hw h))) hpos
      have hinj : Set.InjOn key S := by
        intro b hb b' hb' he
        obtain ⟨hb, _, h, _⟩ := mem_filter.mp hb
        obtain ⟨hb', _, h', _⟩ := mem_filter.mp hb'
        exact inj hb hb' (Prod.ext (h.trans h'.symm) he)
      have hbnd := sum_le_sum_of_subset_of_nonneg (f := term t.1 t.2) hsub
        (fun k hk _ => nn t.1 t.2 k hk)
      rw [sum_image hinj] at hbnd
      apply le_trans _ (mul_le_mul_of_nonneg_left hbnd hw)
      rw [mul_sum]
      exact sum_le_sum fun b hb => (mem_filter.mp hb).2.2.2.2

/-- The first-payment budget at one fixed reset edge. Each term already
includes the discount for its absolute offset, but not the common weight W. -/
theorem indexedBudget {β W : ℝ} {p c : ℕ} {legal : List α → Prop}
    {d R : ℕ → List α → ℝ} {xs : List (Option α)}
    (h : Bounds β p c legal d R) (hx : Allowed legal [] xs) (hw : 0 ≤ W)
    (B : Finset ι) (pay : ι → ℝ) (a : ι → ℕ) (key : ι → κ)
    (valid : ℕ → List α → κ → Prop) (possible : ℕ → List α → Finset κ)
    (term : ℕ → List α → κ → ℝ) (inj : Set.InjOn (fun b => (a b, key b)) B)
    (assigned : ∀ b ∈ B, 0 < pay b → ∃ Y, (a b,Y) ∈ entries c [] xs ∧
      valid (a b) Y (key b) ∧ pay b ≤ W * term (a b) Y (key b))
    (support : ∀ i Y k, valid i Y k → 0 < term i Y k → k ∈ possible i Y)
    (nn : ∀ i Y, ∀ k ∈ possible i Y, 0 ≤ term i Y k)
    (table : ∀ i, c ≤ i → ∀ Y, legal Y →
      (∑ k ∈ possible i Y, term i Y k) ≤ price β p d i Y) :
    ∑ b ∈ B, pay b ≤ W * stored β p c d R xs := by
  let cost (i : ℕ) (Y : List α) := ∑ k ∈ possible i Y, term i Y k
  have hs := firstBudgetScaled (cost := cost) h table hx hw
  rw [charges_eq_map, ← List.sum_toFinset _ (entries_nodup c [] xs)] at hs
  refine le_trans ?_ hs
  apply indexedCover (entries c [] xs).toFinset B pay a key valid possible term hw inj _ support nn
  intro b hb hp
  obtain ⟨Y, hY, hv, hpay⟩ := assigned b hb hp
  exact ⟨Y, List.mem_toFinset.mpr hY, hv, hpay⟩

end SquareFreeLists.FirstPrice

namespace SquareFreeLists.FirstPrice
open Finset
open scoped Classical
variable {α : Type}

/-- Sum over any finite family of charged descendants at the same first edge.
The numerical obligations concern just one admissible key or one palette block. -/
theorem resetBudget {β W : ℝ} {p : ℕ} {d R : ℕ → List α → ℝ}
    (s v : List α) (hs : ternarySuffix v = s) (hg : Good v)
    (bounds : Bounds β p s.length (fun Y => Good Y ∧ Y ⊆ s) d R) (hw : 0 ≤ W)
    (B : Finset (List α)) (pay : List α → ℝ)
    (D : ∀ b ∈ B, Reset b)
    (edge : ∀ b hb, (D b hb).t = v)
    (long : ∀ b hb, p < (D b hb).q)
    (possible : ℕ → List α → Finset (List α × ℕ))
    (term : ℕ → List α → List α × ℕ → ℝ)
    (amount : ∀ b hb, 0 < pay b → ∀ Y, AtOffset s v (D b hb).a (D b hb).x Y →
      pay b ≤ W * term (D b hb).a Y ((D b hb).y,(D b hb).h))
    (support : ∀ i Y (k : List α × ℕ), s.length ≤ i → Good Y → Y ⊆ s →
      Admissible s Y p i k.1 k.2 → 0 < term i Y k → k ∈ possible i Y)
    (nn : ∀ i Y, ∀ k ∈ possible i Y, 0 ≤ term i Y k)
    (table : ∀ i, s.length ≤ i → ∀ Y, Good Y ∧ Y ⊆ s →
      (∑ k ∈ possible i Y, term i Y k) ≤ price β p d i Y) :
    ∑ b ∈ B, pay b ≤ W * stored β p s.length d R (history s v) := by
  let f (b : ↥B) := D b.val b.property
  let valid (i : ℕ) (Y : List α) (k : List α × ℕ) :=
    s.length ≤ i ∧ Good Y ∧ Y ⊆ s ∧ Admissible s Y p i k.1 k.2
  rw [← Finset.sum_attach B pay]
  refine indexedBudget bounds (history_allowed s v hg) hw B.attach (fun b => pay b.val)
    (fun b => (f b).a) (fun b => ((f b).y,(f b).h)) valid possible term ?_ ?_ ?_ nn table
  · intro b _ c _ he
    obtain ⟨ha,hk⟩ := Prod.mk.inj he
    obtain ⟨hy,hh⟩ := Prod.mk.inj hk
    exact Subtype.ext ((f b).same_index (f c)
      ((edge _ b.property).trans (edge _ c.property).symm) ha hy hh)
  · intro b _ hp
    have ht : (f b).t = v := edge _ b.property
    have eq : (f b).s = s := (f b).suffix_t.eq.symm.trans ((congrArg ternarySuffix ht).trans hs)
    obtain ⟨Y,hpos,hentry,_,hadm⟩ := (f b).index_full (long _ b.property)
    rw [ht,eq] at hpos hentry
    rw [eq] at hadm
    obtain ⟨l,r,he,_,hb⟩ := hpos.position
    obtain ⟨u,hu,_⟩ := hb.split
    have gl : Good l := by
      have g := hg
      rw [he] at g
      exact g.left.left
    rw [hu] at gl
    have hi : s.length ≤ (f b).a := by rw [← eq]; exact (f b).parameters.1
    exact ⟨Y,hentry,⟨hi,gl.right,hb.palette,hadm⟩,amount _ b.property hp Y hpos⟩
  intro i Y k hv
  exact support i Y k hv.1 hv.2.1 hv.2.2.1 hv.2.2.2

end SquareFreeLists.FirstPrice

namespace SquareFreeLists
open Finset FirstPrice
open scoped Classical
variable {α : Type} {n p : ℕ} {β : ℝ} {W ρ : ℕ → ℝ}
  {M : List α → ℕ → ℝ}

/-- The price inequalities for a fixed reset shape. The cost of a key
already includes the discount for the offset of the old outsider. -/
structure ResetPrices (β : ℝ) (p : ℕ) (ρ : ℕ → ℝ) (M : List α → ℕ → ℝ)
    (s : List α) where
  d : ℕ → List α → ℝ
  R : ℕ → List α → ℝ
  keys : ℕ → List α → Finset (List α × ℕ)
  amount : ℕ → List α × ℕ → ℝ
  bounds : Bounds β p s.length (fun Y => Good Y ∧ Y ⊆ s) d R
  cover : ∀ a y h k, share β (M (s ++ y) k) (ρ (k+a+y.length)) p s.length a y.length h ≤
    amount a (y,h)
  support : ∀ i Y z, s.length ≤ i → Good Y → Y ⊆ s →
    Admissible s Y p i z.1 z.2 → 0 < amount i z → z ∈ keys i Y
  nonneg : ∀ i Y, ∀ k ∈ keys i Y, 0 ≤ amount i k
  sum : ∀ i, s.length ≤ i → ∀ Y, Good Y ∧ Y ⊆ s →
    (∑ k ∈ keys i Y, amount i k) ≤ price β p d i Y

noncomputable def ResetPrices.value {s : List α} (T : ResetPrices β p ρ M s)
    (v : List α) : ℝ :=
  stored β p s.length T.d T.R (history s v)

noncomputable def Reset.firstBill {b : List α} (d : Reset b)
    (n p : ℕ) (β : ℝ) (W ρ : ℕ → ℝ) (M : List α → ℕ → ℝ) : ℝ :=
  W (n-d.t.length) *
    share β (M d.U (n-b.length)) (ρ (n-d.echo.length)) p d.c d.a d.r d.h

theorem ResetPrices.budget {s : List α} (T : ResetPrices β p ρ M s)
    (v : List α) (hs : ternarySuffix v = s) (hg : Good v)
    (hw : ∀ j, 0 ≤ W j)
    (B : Finset (List α)) (pay : List α → ℝ)
    (D : ∀ b ∈ B, Reset b)
    (edge : ∀ b hb, (D b hb).t = v)
    (long : ∀ b hb, p < (D b hb).q)
    (size : ∀ b ∈ B, b.length ≤ n)
    (amount : ∀ b hb, pay b = (D b hb).firstBill n p β W ρ M) :
    ∑ b ∈ B, pay b ≤ W (n-v.length) * T.value v := by
  refine resetBudget s v hs hg T.bounds (hw (n-v.length)) B pay D edge long
    T.keys (fun i _ k => T.amount i k) ?_ T.support T.nonneg T.sum
  intro b hb _ _ _
  let d := D b hb
  have ht : d.t = v := edge _ hb
  have hshape : d.s = s := d.suffix_t.eq.symm.trans ((congrArg ternarySuffix ht).trans hs)
  have hle := size b hb
  have htlen := d.parameters
  have heq : n-d.echo.length = n-b.length+d.a+d.r := by omega
  rw [amount b hb]
  change W (n-d.t.length) * share β (M (d.s ++ d.y) (n-b.length))
      (ρ (n-d.echo.length)) p d.s.length d.a d.y.length d.h ≤
    W (n-v.length) * T.amount d.a (d.y,d.h)
  rw [heq,ht,hshape]
  exact mul_le_mul_of_nonneg_left (T.cover d.a d.y d.h (n-b.length)) (hw _)

/-- Extend data of the chosen square by arbitrary defaults off the error set.
No property of those default values will be used. -/
noncomputable def chosen {γ : Type} [Inhabited γ] (p : ℕ)
    (f : ∀ {b : List α}, Reset b → γ) (b : List α) : γ :=
  if h : ∃ d : Reset b, p < d.q then f h.choose else default

theorem chosen_eq {γ : Type} [Inhabited γ] (f : ∀ {b : List α}, Reset b → γ)
    {b : List α} (h : ∃ d : Reset b, p < d.q) : chosen p f b = f h.choose := by
  rw [chosen,dif_pos h]

end SquareFreeLists

namespace SquareFreeLists
open Finset FirstPrice
open scoped Classical
variable {α : Type} {p : ℕ} {β : ℝ} {W ρ : ℕ → ℝ}
  {M : List α → ℕ → ℝ}

/-- The fees and the one-step inequalities suffice for all fixed lists.
All first-error geometry, disjointness and assignment sums have been eliminated. -/
theorem comparison_from_prices (L : List (Finset α))
    (H fee : List α → ℝ)
    (hβ : 1 < β) (hw : ∀ j, 0 ≤ W j) (grow : ∀ j, β * W j ≤ W (j+1))
    (hr : ∀ j, 0 ≤ ρ j)
    (prices : ∀ s : List α, ResetShape s → ResetPrices β p ρ M s)
    (start : (ternary L.length : ℝ) ≤ H [])
    (leaf : ∀ u ∈ words L, Good u → H u ≤ 1)
    (step : ∀ P A R, L = P ++ A :: R → ∀ u ∈ words P, Good u →
      H u ≤ ∑ a ∈ A, if passes p (u ++ [a]) then max (H (u ++ [a]) - fee (u ++ [a])) 0 else 0)
    (cap : ∀ b ∈ firstErrors L (passes p),
      max (H b - fee b) 0 ≤ M (ternarySuffix b) (L.length-b.length) * W (L.length-b.length))
    (second : ∀ v, Good v → echoBudget L.length p W ρ v ≤ fee v)
    (both : ∀ v, Good v → FreshEdge v → p+1 ≤ L.length-v.length →
      ∀ hs : ResetShape (ternarySuffix v),
       W (L.length-v.length) * (prices _ hs).value v +
         echoBudget L.length p W ρ v ≤ fee v) :
    ternary L.length ≤ count L := by
  let t : List α → List α := chosen p (fun d => d.t)
  let echo : List α → List α := chosen p (fun d => d.echo)
  let q : List α → ℕ := chosen p (fun d => d.q)
  let h : List α → ℕ := chosen p (fun d => d.h)
  let pay : List α → ℝ := chosen p (fun d => d.firstBill L.length p β W ρ M)
  have facts (b : List α) (hb : b ∈ firstErrors L (passes p)) :
      ∃ d : Reset b, p < d.q ∧ t b = d.t ∧ echo b = d.echo ∧
        q b = d.q ∧ h b = d.h ∧ pay b = d.firstBill L.length p β W ρ M := by
    have ex := Reset.of_firstErrors hb
    refine ⟨ex.choose,ex.choose_spec,?_,?_,?_,?_,?_⟩ <;>
      simp only [t,echo,q,h,pay,chosen,dif_pos ex]
  have result : H [] ≤ (count L : ℝ) := by
    refine treeBoundEcho L H fee (echoBudget L.length p W ρ) (passes p)
      t echo pay q h (echoStart p) hβ (echoBudget_nonneg hw hr) step leaf ?_ ?_
    · intro b hb
      obtain ⟨d,hp,ht,he,hq,hh,hpay⟩ := facts b hb
      unfold echoPayment
      rw [ht,he,hq,hh,hpay]
      refine ⟨d.proper.1,d.proper.2,d.echo_valid,d.echo_start hp,?_,?_⟩
      · exact mul_nonneg (hw _) (share_nonneg (by linarith) _ _ _ _ _ _ _)
      · have hm := cap b hb
        rw [d.suffix_error.eq] at hm
        exact hm.trans (d.share_covers hp (firstErrorLength hb) hβ hw grow hr _)
    · intro P A R hL u hu hg a ha hk hv
      let v := u ++ [a]
      let B := (firstErrors L (passes p)).filter fun b => t b = v
      have info (b : List α) (hb : b ∈ B) :
          ∃ d : Reset b, d.t = v ∧ p < d.q ∧ pay b = d.firstBill L.length p β W ρ M := by
        obtain ⟨hb,eq⟩ := mem_filter.mp hb
        obtain ⟨d,hp,ht,_,_,_,hpay⟩ := facts b hb
        exact ⟨d,ht.symm.trans eq,hp,hpay⟩
      change (∑ b ∈ B, pay b) + echoBudget L.length p W ρ v ≤ fee v
      by_cases hne : B.Nonempty
      · obtain ⟨b,hb⟩ := hne
        obtain ⟨d,hd,hp,_⟩ := info b hb
        have active := d.first_active hp (firstErrorLength (mem_filter.mp hb).1)
        have hs : ResetShape (ternarySuffix v) := by rw [← hd,d.suffix_t.eq]; exact d.shape
        rw [hd] at active
        refine le_trans (add_le_add ?_ le_rfl) (both v hv active.1 active.2 hs)
        exact (prices _ hs).budget v rfl hv hw B pay
          (fun b hb => (info b hb).choose)
          (fun b hb => (info b hb).choose_spec.1)
          (fun b hb => (info b hb).choose_spec.2.1)
          (fun b hb => firstErrorLength (mem_filter.mp hb).1)
          (fun b hb => (info b hb).choose_spec.2.2)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty,zero_add]
        exact second v hv
  exact_mod_cast start.trans result

end SquareFreeLists


namespace SquareFreeLists
open scoped Classical
variable {α : Type} {b : List α} {p n : ℕ} {W ρ : ℕ → ℝ}

/-- The suffix immediately before a fresh edge already has three letters. -/
theorem FreshEdge.prior_length (h : FreshEdge b) :
    3 ≤ (ternarySuffix b.dropLast).length := by
  obtain ⟨l,z,x,rfl,hc,_⟩ := h
  rw [show (l ++ z ++ [x]).dropLast = l ++ z by simp]
  have hl : 3 ≤ z.length := hc ▸ List.toFinset_card_le (l := z)
  exact hl.trans ((ternarySuffix_spec _).longest z ⟨l,rfl⟩ hc.le)

namespace Reset
variable (d : Reset b)

/-- A word of shape 012 or 0102 cannot be a nontrivial extension of a
different reset. In these two cases the first fresh edge is at the centre. -/
theorem terminal_shape_iff : ResetShape d.U ↔ d.r = 0 := by
  constructor
  · intro hs
    have e : d.s ++ d.y = d.U ++ [] := (List.append_nil _).symm
    have hy := (uniqueShape d.shape hs e).2
    simp [r,hy]
  intro hr
  have hy : d.y = [] := List.length_eq_zero_iff.mp hr
  simpa [U,hy] using d.shape

theorem terminal_fresh (hs : ResetShape d.U) : FreshEdge b := by
  have e : b = (d.P ++ d.X ++ d.D) ++ [d.o] ++ d.U := by
    exact d.square.trans (by rw [d.last]; simp [U,List.append_assoc])
  rw [e]
  exact shape_fresh _ hs d.outsideU

theorem terminal_parent_length (hp : p < d.q) : p < b.dropLast.length := by
  have hl := congrArg List.length d.square
  simp only [List.length_append] at hl
  unfold q at hp
  rw [List.length_dropLast]
  omega

/-- The terminal error itself pays its own echo fee at long horizons. -/
theorem terminal_active (hp : p < d.q) (hs : ResetShape d.U)
    (hk : p ≤ n - b.length) (h3 : 3 ≤ n - b.length) :
    echoBudget n p W ρ b = ρ (n - b.length) * W (n - b.length) := by
  have hf := d.terminal_fresh hs
  exact if_pos ⟨hf,d.terminal_parent_length hp,h3,Nat.add_le_add hk hf.prior_length⟩

end Reset

/-- The exceptional rates are used only at short horizons. -/
def rate13 (j : ℕ) : ℝ :=
  if j = 4 ∨ j = 5 then 0 else if j = 6 then 0.070 else if j = 9 then 0.064 else 0.075

theorem rate13_nonneg (j : ℕ) : 0 ≤ rate13 j := by
  unfold rate13
  split_ifs <;> norm_num

theorem rate13_long (j : ℕ) (hj : 13 ≤ j) : rate13 j = 0.075 := by
  unfold rate13
  split_ifs <;> first | rfl | omega

/-- Keep the exact short ratios for exceptional echo horizons. At and beyond
the cutoff the fee is deducted only for the two reset shapes. -/
noncomputable def netCap (W : ℕ → ℝ) (F M₀ : List α → ℕ → ℝ) (s : List α) (k : ℕ) : ℝ :=
  if k < 13 then F s k / W k
  else if ResetShape s then max (M₀ s k - 0.075) 0 else M₀ s k

/-- The cap hypothesis of comparison_from_prices. The fee inequality is
needed on passing first errors, including the invalid node itself. -/
theorem net_cap (L : List (Finset α)) (H fee : List α → ℝ) (F M₀ : List α → ℕ → ℝ)
    (hw : ∀ k, 0 < W k) (hf : ∀ s k, 0 ≤ F s k) (hm : ∀ s k, 0 ≤ M₀ s k)
    (hr : ∀ k, 0 ≤ ρ k) (rate : ∀ k, 13 ≤ k → ρ k = 0.075)
    (raw : ∀ b ∈ firstErrors L (passes 13),
      H b ≤ M₀ (ternarySuffix b) (L.length-b.length) * W (L.length-b.length))
    (short : ∀ b ∈ firstErrors L (passes 13), L.length-b.length < 13 →
      H b ≤ F (ternarySuffix b) (L.length-b.length))
    (charge : ∀ b ∈ firstErrors L (passes 13), echoBudget L.length 13 W ρ b ≤ fee b) :
    ∀ b ∈ firstErrors L (passes 13),
      max (H b - fee b) 0 ≤ netCap W F M₀ (ternarySuffix b) (L.length-b.length) *
        W (L.length-b.length) := by
  intro b hb
  let k := L.length-b.length
  have hw' := hw k
  have he := charge b hb
  have hn := (echoBudget_nonneg (fun j => (hw j).le) hr b).trans he
  have hu := raw b hb
  unfold netCap
  by_cases hk : k < 13
  · rw [if_pos hk,div_mul_cancel₀ _ hw'.ne']
    exact max_le ((sub_le_self _ hn).trans (short b hb hk)) (hf _ _)
  rw [if_neg hk]
  by_cases hs : ResetShape (ternarySuffix b)
  · rw [if_pos hs]
    obtain ⟨d,hp⟩ := Reset.of_firstErrors hb
    rw [d.suffix_error.eq] at hs
    rw [d.terminal_active hp hs (le_of_not_gt hk) (by omega),rate _ (le_of_not_gt hk)] at he
    apply max_le
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hw'.le)
      rw [sub_mul]
      exact sub_le_sub hu he
    exact mul_nonneg (le_max_right _ _) hw'.le
  rw [if_neg hs]
  exact max_le ((sub_le_self _ hn).trans hu) (mul_nonneg (hm _ _) hw'.le)

/-- Horizon-independent ordinary price in the manuscript, before optional
upward rounding. -/
noncomputable def ordinaryCap (W : ℕ → ℝ) (F : List α → ℕ → ℝ) (M₀ : List α → ℝ)
    (s : List α) : ℝ :=
  if ResetShape s then
    max (M₀ s - 0.075) ((Finset.range 13).sup' ⟨0,by simp⟩ (fun k => F s k / W k))
  else M₀ s

theorem netCap_le_ordinaryCap (F : List α → ℕ → ℝ) (M₀ : List α → ℝ)
    (hw : ∀ k, 0 < W k) (hf : ∀ s k, 0 ≤ F s k)
    (short : ∀ s k, k < 13 → F s k ≤ M₀ s * W k)
    (s : List α) (k : ℕ) :
    netCap W F (fun s _ => M₀ s) s k ≤ ordinaryCap W F M₀ s := by
  unfold netCap ordinaryCap
  by_cases hs : ResetShape s
  · rw [if_pos hs,if_pos hs]
    split
    next hk => exact le_max_of_le_right (Finset.le_sup' (fun j => F s j / W j)
      (Finset.mem_range.mpr hk))
    next =>
      apply max_le (le_max_left _ _)
      apply le_max_of_le_right
      exact (div_nonneg (hf s 0) (hw 0).le).trans
        (Finset.le_sup' (fun j => F s j / W j) (Finset.mem_range.mpr (by decide : 0 < 13)))
  rw [if_neg hs,if_neg hs]
  split
  next hk => exact (div_le_iff₀ (hw k)).mpr (short s k hk)
  next => exact le_rfl

end SquareFreeLists


namespace SquareFreeLists.Scaling

/-- A positive choice of each short scale suffices. The choice of a power of two
only affects the size of the integers in the calculation. -/
structure Scales where
  cut : ℕ
  K : ℕ
  L : ℕ → ℕ
  W : ℕ → ℝ
  a : ℕ
  b : ℕ
  hcut : 0 < cut
  hK : 0 < K
  hL : ∀ j, j < cut → 0 < L j
  hW : ∀ j, 0 < W j
  ha : 0 < a
  hb : 0 < b
  grow : ∀ j, W (j+1) ≤ (a : ℝ) / b * W j

variable (s : Scales)

/-- Real value of a single integer unit at the indicated horizon. -/
noncomputable def unit (j : ℕ) : ℝ :=
  if j < s.cut then 1 / s.L j else s.W j / s.K

noncomputable def weightUnits (j : ℕ) : ℕ :=
  if j < s.cut then ⌈s.W j * s.L j⌉₊ else s.K

def num (j : ℕ) : ℕ :=
  if j+1 < s.cut then s.L (j+1) else if j < s.cut then s.K else s.b

noncomputable def den (j : ℕ) : ℕ :=
  if j+1 < s.cut then s.L j else if j < s.cut then ⌈s.W (j+1) * s.L j⌉₊ else s.a

theorem unit_pos (j : ℕ) : 0 < unit s j := by
  unfold unit
  split
  next hj => exact div_pos one_pos (Nat.cast_pos.mpr (s.hL j hj))
  next => exact div_pos (s.hW _) (Nat.cast_pos.mpr s.hK)

theorem den_pos (j : ℕ) : 0 < den s j := by
  unfold den
  split
  next h => exact s.hL _ (by omega)
  split
  next h => exact Nat.ceil_pos.mpr (mul_pos (s.hW _) (Nat.cast_pos.mpr (s.hL _ h)))
  next => exact s.ha

theorem weight_le (j : ℕ) : s.W j ≤ (weightUnits s j : ℝ) * unit s j := by
  by_cases h : j < s.cut
  · have hp : (0 : ℝ) < s.L j := Nat.cast_pos.mpr (s.hL _ h)
    rw [unit, weightUnits, if_pos h, if_pos h, ← mul_div_assoc, mul_one]
    exact (le_div_iff₀ hp).mpr (Nat.le_ceil _)
  · have hp : (0 : ℝ) < s.K := Nat.cast_pos.mpr s.hK
    rw [unit, weightUnits, if_neg h, if_neg h, mul_div_cancel₀ _ hp.ne']

/-- The short, bridge and stationary conversions all round toward a lower
bound on the child sum. The last case uses the upper growth inequality. -/
theorem factor (j : ℕ) :
    (num s j : ℝ) * unit s (j+1) ≤ (den s j : ℝ) * unit s j := by
  by_cases h : j+1 < s.cut
  · have hj : j < s.cut := by omega
    have hp : (0 : ℝ) < s.L j := Nat.cast_pos.mpr (s.hL _ hj)
    have hq : (0 : ℝ) < s.L (j+1) := Nat.cast_pos.mpr (s.hL _ h)
    simp only [num, den, unit, if_pos h, if_pos hj]
    rw [mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hq.ne']
  by_cases hj : j < s.cut
  · have hp : (0 : ℝ) < s.L j := Nat.cast_pos.mpr (s.hL _ hj)
    have hK : (0 : ℝ) < s.K := Nat.cast_pos.mpr s.hK
    simp only [num, den, unit, if_neg h, if_pos hj]
    rw [mul_div_cancel₀ _ hK.ne', ← mul_div_assoc, mul_one]
    exact (le_div_iff₀ hp).mpr (Nat.le_ceil _)
  · have hp : (0 : ℝ) < s.b := Nat.cast_pos.mpr s.hb
    have hK : (0 : ℝ) < s.K := Nat.cast_pos.mpr s.hK
    simp only [num, den, unit, if_neg h, if_neg hj]
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hK.le
    calc
      _ ≤ (s.b : ℝ) * ((s.a : ℝ) / s.b * s.W j) :=
        mul_le_mul_of_nonneg_left (s.grow j) hp.le
      _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']

/-- The exact integer formula for charging a nonnegative fee in units of 1/D. -/
def roundFee (micro w D : ℕ) : ℕ := (micro * w + D - 1) / D

theorem roundFee_ge (micro w : ℕ) {D : ℕ} (hd : 0 < D) :
    micro * w ≤ roundFee micro w D * D := by
  have h := (Nat.div_lt_iff_lt_mul hd).mp
    (Nat.lt_succ_self ((micro * w + D - 1) / D))
  rw [Nat.succ_mul] at h
  unfold roundFee
  omega

theorem fee_le (j micro : ℕ) {D : ℕ} (hd : 0 < D) {f : ℝ}
    (hf : f ≤ (micro : ℝ) / D) :
    f * s.W j ≤ (roundFee micro (weightUnits s j) D : ℝ) * unit s j := by
  have hD : (0 : ℝ) < D := Nat.cast_pos.mpr hd
  have h : (micro : ℝ) * weightUnits s j ≤
      (roundFee micro (weightUnits s j) D : ℝ) * D := by
    exact_mod_cast roundFee_ge micro (weightUnits s j) hd
  calc
    _ ≤ ((micro : ℝ) / D) * ((weightUnits s j : ℝ) * unit s j) :=
      mul_le_mul hf (weight_le s j) (s.hW j).le (by positivity)
    _ = ((micro : ℝ) * weightUnits s j / D) * unit s j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hD).mpr h) (unit_pos s j).le

theorem fees_separate (j m₁ m₂ : ℕ) {D : ℕ} (hd : 0 < D) {f₁ f₂ : ℝ}
    (hf₁ : f₁ ≤ (m₁ : ℝ) / D) (hf₂ : f₂ ≤ (m₂ : ℝ) / D) :
    (f₁ + f₂) * s.W j ≤
      ((roundFee m₁ (weightUnits s j) D + roundFee m₂ (weightUnits s j) D : ℕ) : ℝ) *
        unit s j := by
  rw [Nat.cast_add, add_mul, add_mul]
  exact add_le_add (fee_le s j m₁ hd hf₁) (fee_le s j m₂ hd hf₂)

theorem fees_joint (j m₁ m₂ : ℕ) {D : ℕ} (hd : 0 < D) {f₁ f₂ : ℝ}
    (hf₁ : f₁ ≤ (m₁ : ℝ) / D) (hf₂ : f₂ ≤ (m₂ : ℝ) / D) :
    (f₁ + f₂) * s.W j ≤
      (roundFee (m₁ + m₂) (weightUnits s j) D : ℝ) * unit s j := by
  apply fee_le s j _ hd
  rw [Nat.cast_add, add_div]
  exact add_le_add hf₁ hf₂

/-- Integer subtraction on naturals implements the positive part. -/
theorem action_cost (j : ℕ) {v fee : ℕ} {H bill : ℝ}
    (child : (v : ℝ) * unit s j ≤ H)
    (charge : bill ≤ (fee : ℝ) * unit s j) :
    ((v-fee : ℕ) : ℝ) * unit s j ≤ max (H - bill) 0 := by
  rcases le_total fee v with h | h
  · rw [Nat.cast_sub h, sub_mul]
    exact (sub_le_sub child charge).trans (le_max_left _ _)
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul]
    exact le_max_right _ _

theorem action (j : ℕ) {v fee : ℕ} {H f : ℝ}
    (child : (v : ℝ) * unit s j ≤ H)
    (charge : f * s.W j ≤ (fee : ℝ) * unit s j) :
    ((v-fee : ℕ) : ℝ) * unit s j ≤ max (H - f * s.W j) 0 :=
  action_cost s j child charge

/-- The pure reset test compares the fresh lower bound with an old upper bound. -/
theorem seed (j : ℕ) {old v fee : ℕ} {O H f : ℝ}
    (old_le : O ≤ (old : ℝ) * unit s j)
    (child : (v : ℝ) * unit s j ≤ H)
    (charge : f * s.W j ≤ (fee : ℝ) * unit s j)
    (test : old ≤ v-fee) :
    O ≤ max (H - f * s.W j) 0 :=
  old_le.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr test)
    (unit_pos s j).le).trans (action s j child charge))

noncomputable def clipped (j cap best : ℕ) : ℕ :=
  min cap (best * num s j / den s j)

/-- Even after lowering a stationary entry, both the cap and the rounded
pair bound certified at the bridge are preserved. -/
theorem clipped_step (j : ℕ) {parent cap best : ℕ}
    (test : parent ≤ clipped s j cap best) :
    parent ≤ cap ∧ (parent : ℝ) * unit s (j+1) ≤ (best : ℝ) * unit s j := by
  obtain ⟨hc,hp⟩ := le_min_iff.mp test
  refine ⟨hc, ?_⟩
  have h : (parent : ℝ) * den s j ≤ (best : ℝ) * num s j := by
    exact_mod_cast (Nat.le_div_iff_mul_le (den_pos s j)).mp hp
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (den_pos s j) : (0 : ℝ) < _)
  calc
    _ = (parent : ℝ) * den s j * unit s (j+1) := by ring
    _ ≤ (best : ℝ) * num s j * unit s (j+1) :=
      mul_le_mul_of_nonneg_right h (unit_pos s _).le
    _ ≤ (best : ℝ) * (den s j * unit s j) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (factor s j) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- At a mixed vertex the integer minimum need only be at most the sum for
the two actual masks. No distinctness of the abstract actions is assumed. -/
theorem pair (j : ℕ) {parent cap best x y : ℕ} {X Y : ℝ}
    (test : parent ≤ clipped s j cap best)
    (allowed : best ≤ x + y)
    (left : (x : ℝ) * unit s j ≤ X)
    (right : (y : ℝ) * unit s j ≤ Y) :
    (parent : ℝ) * unit s (j+1) ≤ X + Y := by
  apply (clipped_step s j test).2.trans
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr allowed) (unit_pos s j).le).trans
  rw [Nat.cast_add, add_mul]
  exact add_le_add left right

theorem pair_net (j : ℕ) {parent cap best x y c d : ℕ} {X Y f g : ℝ}
    (test : parent ≤ clipped s j cap best)
    (allowed : best ≤ (x-c) + (y-d))
    (left : (x : ℝ) * unit s j ≤ X) (right : (y : ℝ) * unit s j ≤ Y)
    (charge₁ : f * s.W j ≤ (c : ℝ) * unit s j)
    (charge₂ : g * s.W j ≤ (d : ℝ) * unit s j) :
    (parent : ℝ) * unit s (j+1) ≤
        max (X - f * s.W j) 0 + max (Y - g * s.W j) 0 :=
  pair s j test allowed (action s j left charge₁) (action s j right charge₂)

theorem short_exact {j : ℕ} (h : j < s.cut) (F : ℕ) :
    ((F * s.L j : ℕ) : ℝ) * unit s j = F := by
  have hp : (0 : ℝ) < s.L j := Nat.cast_pos.mpr (s.hL _ h)
  rw [unit, if_pos h, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ hp.ne', mul_one]

theorem long_exact {j : ℕ} (h : s.cut ≤ j) {v : ℕ} {rate : ℝ}
    (hv : (v : ℝ) = rate * s.K) :
    (v : ℝ) * unit s j = rate * s.W j := by
  have hp : (0 : ℝ) < s.K := Nat.cast_pos.mpr s.hK
  rw [unit, if_neg (not_lt.mpr h), hv, mul_assoc, mul_div_cancel₀ _ hp.ne']

/-- Integer storage of either endpoint of a pure interval. This is exact
when the table denominator divides the permanent scale. -/
theorem stored_rate {D : ℕ} (hd : 0 < D) (hdiv : D ∣ s.K) (micro : ℕ) :
    ((micro * (s.K / D) : ℕ) : ℝ) = (micro : ℝ) / D * s.K := by
  have hD : (0 : ℝ) < D := Nat.cast_pos.mpr hd
  have h : ((s.K / D : ℕ) : ℝ) = (s.K : ℝ) / D := by
    apply (eq_div_iff hD.ne').mpr
    exact_mod_cast Nat.div_mul_cancel hdiv
  rw [Nat.cast_mul, h]
  ring

theorem pure_interval {j D lo hi : ℕ} {H : ℝ}
    (hj : s.cut ≤ j) (hd : 0 < D) (hdiv : D ∣ s.K)
    (lower : (lo : ℝ) / D * s.W j ≤ H) (upper : H ≤ (hi : ℝ) / D * s.W j) :
    ((lo * (s.K / D) : ℕ) : ℝ) * unit s j ≤ H ∧
    H ≤ ((hi * (s.K / D) : ℕ) : ℝ) * unit s j := by
  rw [long_exact s hj (stored_rate s hd hdiv lo),
    long_exact s hj (stored_rate s hd hdiv hi)]
  exact ⟨lower, upper⟩

theorem cap_short {j v F : ℕ} (h : j < s.cut) (hv : v ≤ F * s.L j) :
    (v : ℝ) * unit s j ≤ F :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (unit_pos s j).le).trans_eq
    (short_exact s h F)

theorem cap_long {j v roof : ℕ} {rate : ℝ} (h : s.cut ≤ j)
    (hv : v ≤ roof) (hr : (roof : ℝ) = rate * s.K) :
    (v : ℝ) * unit s j ≤ rate * s.W j :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (unit_pos s j).le).trans_eq
    (long_exact s h hr)

theorem leaf : (s.L 0 : ℝ) * unit s 0 = 1 := by
  simpa using short_exact s s.hcut 1

section Sweeps
variable {ι : Type} [DecidableEq ι]

/-- One in-place update. The candidate at this state may depend on all entries
of the current vector. -/
def relax (step : (ι → ℕ) → ι → ℕ) (v : ι → ℕ) (i : ι) : ι → ℕ :=
  fun k => if k = i then min (v i) (step v i) else v k

def sweep (step : (ι → ℕ) → ι → ℕ) (order : List ι) (v : ι → ℕ) : ι → ℕ :=
  order.foldl (relax step) v

theorem relax_le (step : (ι → ℕ) → ι → ℕ) (v : ι → ℕ) (i k : ι) :
    relax step v i k ≤ v k := by
  by_cases h : k = i
  · subst k
    rw [relax, if_pos rfl]
    exact min_le_left _ _
  · rw [relax, if_neg h]

theorem sweep_le (step : (ι → ℕ) → ι → ℕ) (order : List ι) (v : ι → ℕ)
    (k : ι) : sweep step order v k ≤ v k := by
  induction order generalizing v with
  | nil => exact le_rfl
  | cons i l ih =>
    exact (ih (relax step v i)).trans (relax_le step v i k)

/-- When the final vector is unchanged, no update could have lowered any
entry. Thus every visited row is certified against the original vector,
without assuming that the row function is monotone. -/
theorem fixed_sweep (step : (ι → ℕ) → ι → ℕ) (order : List ι) (v : ι → ℕ)
    (fixed : sweep step order v = v) (k : ι) (hk : k ∈ order) :
    v k ≤ step v k := by
  induction order generalizing v with
  | nil => simp at hk
  | cons i l ih =>
    change sweep step l (relax step v i) = v at fixed
    have h : relax step v i = v := by
      funext z
      exact Nat.le_antisymm (relax_le step v i z)
        ((congrFun fixed.symm z).le.trans (sweep_le step l (relax step v i) z))
    rcases List.mem_cons.mp hk with eq | mem
    · subst k
      have hi := congrFun h i
      rw [relax, if_pos rfl] at hi
      exact hi.ge.trans (min_le_right _ _)
    · rw [h] at fixed
      exact ih v fixed mem

def iterate (step : (ι → ℕ) → ι → ℕ) (order : List ι) (v : ι → ℕ) :
    ℕ → ι → ℕ
  | 0 => v
  | r+1 => sweep step order (iterate step order v r)

theorem iterate_le (step : (ι → ℕ) → ι → ℕ) (order : List ι) (v : ι → ℕ)
    (r : ℕ) (k : ι) : iterate step order v r k ≤ v k := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact (sweep_le step order _ k).trans ih

end Sweeps

variable {ι : Type}

/-- Only the rows up to and including the cutoff are accessed. The short
table at the cutoff is the initial vector before stationary decreases. -/
structure Tables (ι : Type) where
  short : ℕ → ι → ℕ
  cap : ℕ → ι → ℕ
  best : ℕ → (ι → ℕ) → ι → ℕ
  order : List ι
  passes : ℕ

variable (t : Tables ι)

noncomputable def offer (j : ℕ) (v : ι → ℕ) (i : ι) : ℕ :=
  clipped s j (t.cap (min (j+1) s.cut) i) (t.best (min j s.cut) v i)

theorem offer_long {j : ℕ} (h : s.cut ≤ j) :
    offer s t j = offer s t s.cut := by
  funext v i
  have hj : s.cut ≤ j+1 := by omega
  have hc : s.cut ≤ s.cut+1 := by omega
  simp only [offer, clipped, min_eq_right hj, min_eq_right h, min_eq_right hc,
    min_self, num, den, if_neg (not_lt.mpr hj), if_neg (not_lt.mpr hc),
    if_neg (not_lt.mpr h), if_neg (lt_irrefl s.cut)]

variable [DecidableEq ι]

noncomputable def permanent : ι → ℕ :=
  iterate (offer s t s.cut) t.order (t.short s.cut) t.passes

noncomputable def entry (j : ℕ) : ι → ℕ :=
  if j < s.cut then t.short j else permanent s t

noncomputable def potential (j : ℕ) (i : ι) : ℝ :=
  (entry s t j i : ℝ) * unit s j

/-- The checks required from a finite vector computation. -/
structure Verified : Prop where
  start : ∀ i, t.short 0 i = s.L 0
  finite : ∀ j, j < s.cut → ∀ i,
    t.short (j+1) i ≤ offer s t j (t.short j) i
  covers : ∀ i, i ∈ t.order
  fixed : sweep (offer s t s.cut) t.order (permanent s t) = permanent s t

theorem entry_step (check : Verified s t) (j : ℕ) (i : ι) :
    entry s t (j+1) i ≤ offer s t j (entry s t j) i := by
  by_cases h : j < s.cut
  · rw [entry, entry, if_pos h]
    split
    next => exact check.finite j h i
    next hn =>
      have eq : j+1 = s.cut := by omega
      apply le_trans _ (check.finite j h i)
      rw [eq]
      exact iterate_le (offer s t s.cut) t.order (t.short s.cut) t.passes i
  · have hj : ¬ j+1 < s.cut := by omega
    rw [entry, entry, if_neg hj, if_neg h, offer_long s t (le_of_not_gt h)]
    exact fixed_sweep _ _ _ check.fixed i (check.covers i)

theorem entry_cap (check : Verified s t) (j : ℕ) (i : ι) :
    entry s t (j+1) i ≤ t.cap (min (j+1) s.cut) i :=
  (clipped_step s j (entry_step s t check j i)).1

theorem potential_nonneg (j : ℕ) (i : ι) : 0 ≤ potential s t j i :=
  mul_nonneg (Nat.cast_nonneg _) (unit_pos s j).le

theorem potential_zero (check : Verified s t) (i : ι) : potential s t 0 i = 1 := by
  rw [potential, entry, if_pos s.hcut, check.start, leaf]

/-- A single pair of actual actions suffices. They may both be represented
by the same empty mask in the finite calculation. -/
theorem all_pairs (check : Verified s t) (j : ℕ) (i : ι)
    {Action : Type} (allowed : Action → Action → Prop) (credits : Action → ℕ)
    (bound : ∀ a b, allowed a b →
      t.best (min j s.cut) (entry s t j) i ≤ credits a + credits b)
    {x y : Action} (valid : allowed x y) {X Y : ℝ}
    (left : (credits x : ℝ) * unit s j ≤ X)
    (right : (credits y : ℝ) * unit s j ≤ Y) :
    potential s t (j+1) i ≤ X + Y :=
  pair s j (entry_step s t check j i) (bound _ _ valid) left right

theorem potential_short_cap (check : Verified s t) {j : ℕ} (i : ι)
    (hj : j+1 < s.cut) {F : ℕ} (roof : t.cap (j+1) i ≤ F * s.L (j+1)) :
    potential s t (j+1) i ≤ F := by
  have h := entry_cap s t check j i
  rw [min_eq_left hj.le] at h
  exact cap_short s hj (h.trans roof)

theorem potential_long_cap (check : Verified s t) {j : ℕ} (i : ι)
    (hj : s.cut ≤ j+1) {rate : ℝ} (roof : (t.cap s.cut i : ℝ) = rate * s.K) :
    potential s t (j+1) i ≤ rate * s.W (j+1) := by
  have h := entry_cap s t check j i
  rw [min_eq_right hj] at h
  exact cap_long s hj h roof

open Finset

/-- The local inequality for a three-element list. The two actions are
chosen among letters different from the last. A rejected child can be
assigned zero credits with no assumption about its potential. -/
theorem mixed_list (check : Verified s t) (j : ℕ) (i : ι)
    {α Action : Type} [DecidableEq α] (A : Finset α) (size : A.card = 3) (last : α)
    (code : α → Action) (allowed : Action → Action → Prop) (credits : Action → ℕ)
    (pass : α → Prop) [DecidablePred pass] (H bill : α → ℝ)
    (pairs : ∀ a ∈ A, a ≠ last → ∀ b ∈ A, b ≠ last → a ≠ b →
      allowed (code a) (code b))
    (bound : ∀ a b, allowed a b →
      t.best (min j s.cut) (entry s t j) i ≤ credits a + credits b)
    (sound : ∀ a ∈ A, a ≠ last → pass a →
      (credits (code a) : ℝ) * unit s j ≤ max (H a - bill a) 0)
    (reject : ∀ a ∈ A, a ≠ last → ¬ pass a → credits (code a) = 0) :
    potential s t (j+1) i ≤ ∑ a ∈ A, if pass a then max (H a - bill a) 0 else 0 := by
  have hc : 1 < (A.erase last).card := by
    have h := pred_card_le_card_erase (s := A) (a := last)
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hc
  obtain ⟨hxl,hxa⟩ := mem_erase.mp hx
  obtain ⟨hyl,hya⟩ := mem_erase.mp hy
  let value (a : α) := if pass a then max (H a - bill a) 0 else 0
  have value_le (a : α) (ha : a ∈ A) (hl : a ≠ last) :
      (credits (code a) : ℝ) * unit s j ≤ value a := by
    unfold value
    split
    next hp => exact sound _ ha hl hp
    next hp => simp [reject _ ha hl hp]
  have hi := all_pairs s t check j i allowed credits bound
    (pairs x hxa hxl y hya hyl hxy) (value_le x hxa hxl) (value_le y hya hyl)
  have sub : ({x,y} : Finset α) ⊆ A := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hxa
    · rwa [mem_singleton.mp ha]
  have hn (a : α) : 0 ≤ value a := by
    unfold value
    split
    · exact le_max_right _ _
    · exact le_rfl
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := value) sub (fun a _ _ => hn a))
  simpa [hxy] using hi

end SquareFreeLists.Scaling


namespace SquareFreeLists.Pure
open Finset Reversal
open scoped Classical
variable {α : Type} {u s w : List α} {p j : ℕ} {a : α}

/-- Naming the letters of a palette by distinct ternary digits. -/
def Label (s : List α) (e : α → Letter) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, e x = e y → x = y

theorem Label.restrict {e : α → Letter} (h : Label w e) (hs : s ⊆ w) : Label s e :=
  fun x hx y hy => h x (hs hx) y (hs hy)

theorem Label.injOn {e : α → Letter} (h : Label s e) :
    Set.InjOn e (s.toFinset : Set α) := by
  intro x hx y hy
  exact h x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)

theorem exists_label (hs : s.toFinset.card ≤ 3) : ∃ e, Label s e := by
  have h : Fintype.card ↥s.toFinset ≤ Fintype.card Letter := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact hs
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨fun x => if hx : x ∈ s.toFinset then i ⟨x,hx⟩ else 0,?_⟩
  intro x hx y hy he
  simp only [dif_pos (List.mem_toFinset.mpr hx),dif_pos (List.mem_toFinset.mpr hy)] at he
  exact congrArg Subtype.val (i.injective he)

/-- Extend the bijection on the used digits by a permutation, one swap at a time. -/
theorem Label.perm {e d : α → Letter} (he : Label s e) (hd : Label s d) :
    ∃ π : Relabel, ∀ x ∈ s, π (e x) = d x := by
  induction s with
  | nil => exact ⟨Equiv.refl _,by simp⟩
  | cons z t ih =>
    have sub : t ⊆ z :: t := List.subset_cons_of_subset _ (List.Subset.refl _)
    obtain ⟨π,hπ⟩ := ih (he.restrict sub) (hd.restrict sub)
    by_cases hz : z ∈ t
    · exact ⟨π,fun x hx => hπ x ((List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ hz) id)⟩
    refine ⟨π.trans (Equiv.swap (π (e z)) (d z)),?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | ht
    · exact Equiv.swap_apply_left _ _
    have ne : x ≠ z := fun eq => hz (eq ▸ ht)
    have h₁ : π (e x) ≠ π (e z) :=
      fun eq => ne (he x hx z (by simp) (π.injective eq))
    have h₂ : π (e x) ≠ d z := by
      rw [hπ x ht]
      exact fun eq => ne (hd x hx z (by simp) eq)
    exact (Equiv.swap_apply_of_ne_of_ne h₁ h₂).trans (hπ x ht)

theorem label_independent {e d : α → Letter} (he : Label s e) (hd : Label s d) (j : ℕ) :
    F (s.map e) j = F (s.map d) j := by
  obtain ⟨π,hπ⟩ := he.perm hd
  rw [← F_relabel π (s.map e),List.map_map,List.map_inj_left.mpr
    (show ∀ x ∈ s, (π ∘ e) x = d x from hπ)]

/-- F(s,j) over a ternary alphabet, extended by zero outside its domain. -/
noncomputable def value (s : List α) (j : ℕ) : ℝ :=
  if h : s.toFinset.card ≤ 3 then F (s.map (exists_label h).choose) j else 0

theorem value_eq {e : α → Letter} (hs : s.toFinset.card ≤ 3) (he : Label s e) (j : ℕ) :
    value s j = F (s.map e) j := by
  rw [value,dif_pos hs]
  exact label_independent (exists_label hs).choose_spec he j

noncomputable def exactValue (u : List α) (j : ℕ) : ℝ := value (ternarySuffix u) j

theorem exactValue_eq {e : α → Letter} (he : Label (ternarySuffix u) e) (j : ℕ) :
    exactValue u j = F ((ternarySuffix u).map e) j :=
  value_eq (ternarySuffix_spec u).small he j

theorem Label.small {e : α → Letter} (h : Label s e) : s.toFinset.card ≤ 3 := by
  rw [← card_image_of_injOn h.injOn]
  simpa [Letter] using card_le_univ (s.toFinset.image e)

theorem Label.full {e : α → Letter} (h : Label s e) (hs : s.toFinset.card = 3)
    (x : Letter) : ∃ z ∈ s, e z = x := by
  have heq : s.toFinset.image e = univ := eq_univ_of_card _ (by
    rw [card_image_of_injOn h.injOn,hs]
    simp [Letter])
  simpa using (mem_image.mp (show x ∈ s.toFinset.image e by rw [heq]; exact mem_univ _))

theorem value_nonneg (s : List α) (j : ℕ) : 0 ≤ value s j := by
  unfold value
  split
  · exact F_nonneg _ _
  exact le_rfl

theorem value_bad (hs : ¬Good s) (j : ℕ) : value s j = 0 := by
  unfold value
  split
  · rename_i h
    let e := (exists_label h).choose
    apply F_bad
    intro hg
    apply hs
    intro r x t hx he
    exact hg (r.map e) (x.map e) (t.map e) (by simpa) (by simp [he,e])
  rfl

theorem subset_finset (h : s ⊆ w) : s.toFinset ⊆ w.toFinset :=
  fun _ hx => List.mem_toFinset.mpr (h (List.mem_toFinset.mp hx))

theorem value_suffix_le (h : s <:+ w) (j : ℕ) : value w j ≤ value s j := by
  by_cases hw : w.toFinset.card ≤ 3
  · obtain ⟨e,he⟩ := exists_label hw
    have hs := he.restrict h.subset
    rw [value_eq hw he,value_eq hs.small hs]
    exact F_suffix_le (h.map e) j
  rw [value,dif_neg hw]
  exact value_nonneg _ _

theorem suffix_eq_self (h : u.toFinset.card ≤ 3) : ternarySuffix u = u :=
  IsTernarySuffix.eq ⟨⟨[],by simp⟩,h,fun _ hv _ => hv.length_le⟩

theorem root_value (α : Type) (n : ℕ) : exactValue ([] : List α) n = (ternary n : ℝ) := by
  rw [exactValue,suffix_eq_self (by simp),value_eq (by simp) (e := fun _ => 0) (by simp [Label])]
  exact F_empty n

/-- A pure vertex can use the exact ternary value even when it has a nonternary past. -/
def IsPure (p : ℕ) (u : List α) : Prop :=
  u.toFinset.card ≤ 3 ∨ p ≤ (ternarySuffix u).length

/-- Preceding letters retained for the fresh seed in (7). -/
def retained (p : ℕ) (u : List α) := u.drop (u.length - (p-1))

private theorem compare_suffix {v : List α} (hs : s <:+ w) (hv : v <:+ w)
    (hl : s.length ≤ v.length) : s <:+ v := by
  rcases List.suffix_or_suffix_of_suffix hs hv with h|h
  · exact h
  rw [h.eq_of_length_le hl]

theorem small_suffix (hs : s <:+ u) (hc : s.toFinset.card ≤ 3) :
    s <:+ ternarySuffix u :=
  compare_suffix hs (ternarySuffix_spec u).suffix ((ternarySuffix_spec u).longest s hs hc)

theorem IsPure.short (hp : IsPure p u) (hs : s <:+ u) (hl : s.length ≤ p) :
    s <:+ ternarySuffix u := by
  rcases hp with h|h
  · rw [suffix_eq_self h]
    exact hs
  exact compare_suffix hs (ternarySuffix_spec u).suffix (hl.trans h)

theorem IsPure.retained_suffix (hp : IsPure p u) : retained p u <:+ ternarySuffix u := by
  apply hp.short (List.drop_suffix _ _)
  rw [List.length_drop]
  omega

theorem snoc_suffix (h : s <:+ u) (a : α) : s ++ [a] <:+ u ++ [a] := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨r,(List.append_assoc _ _ _).symm⟩

theorem before_suffix (h : s <:+ u ++ [a]) (hn : s ≠ []) : s.dropLast <:+ u := by
  obtain ⟨r,hr⟩ := h
  have he := congrArg List.dropLast hr
  rw [List.dropLast_append_of_ne_nil hn,List.dropLast_concat] at he
  exact ⟨r,he⟩

theorem suffix_snoc (hc : (ternarySuffix u ++ [a]).toFinset.card ≤ 3) :
    ternarySuffix (u ++ [a]) = ternarySuffix u ++ [a] := by
  refine IsTernarySuffix.eq ⟨snoc_suffix (ternarySuffix_spec u).suffix a,hc,?_⟩
  intro v hv h
  by_cases hn : v = []
  · simp [hn]
  have hpre := (ternarySuffix_spec u).longest v.dropLast (before_suffix hv hn)
    ((card_le_card (subset_finset (List.dropLast_prefix v).subset)).trans h)
  simp only [List.length_dropLast,List.length_append,List.length_cons,List.length_nil] at *
  omega

theorem IsPure.snoc (hp : IsPure p u) (hc : (ternarySuffix u ++ [a]).toFinset.card ≤ 3) :
    IsPure p (u ++ [a]) := by
  rcases hp with h|h
  · left
    rwa [suffix_eq_self h] at hc
  right
  rw [suffix_snoc hc,List.length_append]
  exact h.trans (Nat.le_add_right _ _)

theorem fresh_iff : FreshEdge (u ++ [a]) ↔
    (ternarySuffix u).toFinset.card = 3 ∧ a ∉ ternarySuffix u := by
  constructor
  · rintro ⟨r,t,x,he,ht,hx⟩
    have e : a = x := by simpa using List.append_inj_right' he rfl
    have h : t <:+ u := ⟨r,(List.append_inj_left' he rfl).symm⟩
    have eq := eq_of_subset_of_card_le (subset_finset (small_suffix h ht.le).subset)
      ((ternarySuffix_spec u).small.trans ht.ge)
    refine ⟨by rw [← eq,ht],?_⟩
    rw [e,← List.mem_toFinset,← eq,List.mem_toFinset]
    exact hx
  rintro ⟨hc,ha⟩
  obtain ⟨r,hr⟩ := (ternarySuffix_spec u).suffix
  exact ⟨r,ternarySuffix u,a,by rw [hr],hc,ha⟩

theorem nonfresh_iff : ¬FreshEdge (u ++ [a]) ↔
    (ternarySuffix u ++ [a]).toFinset.card ≤ 3 := by
  have hs := (ternarySuffix_spec u).small
  rw [fresh_iff]
  by_cases ha : a ∈ ternarySuffix u
  · simp [ha,hs,Finset.insert_eq_of_mem]
  simp [ha]
  omega

private theorem suffix_good (hu : Good u) (h : s <:+ u) : Good s := by
  obtain ⟨r,rfl⟩ := h
  exact hu.right

/-- In a short terminal square, the previous occurrence of the last letter
is on the pure palette. -/
private theorem square_previous {P X : List α} (he : u ++ [a] = P ++ X ++ X)
    (hn : X ≠ []) : ∃ v, v <:+ u ∧ v.length = X.length ∧ a ∈ v ∧ v.toFinset = X.toFinset := by
  let t := X.dropLast
  have eq : X = t ++ [a] := by
    have eq := he.trans (congrArg (fun w => P ++ X ++ w) (List.dropLast_append_getLast hn).symm)
    rw [← List.append_assoc] at eq
    have hx := List.append_inj_right' eq rfl
    rw [hx]
    exact (List.dropLast_append_getLast hn).symm
  rw [eq,← List.append_assoc] at he
  simp only [← List.append_assoc] at he
  have hu := List.append_inj_left' he rfl
  refine ⟨[a] ++ t,⟨P ++ t,?_⟩,?_,by simp,?_⟩
  · rw [← List.append_assoc]
    exact hu.symm
  · rw [eq]
    simp
  · rw [eq,List.toFinset_append,List.toFinset_append,union_comm]

/-- In a pure parent's filter the short-square test adds no rejection. Both
halves of a short terminal square lie on the same three letters. -/
theorem IsPure.passes_iff (hp : IsPure p u) :
    passes p (u ++ [a]) ↔ Good (ternarySuffix (u ++ [a])) := by
  refine ⟨And.right,fun hg => ⟨?_,hg⟩⟩
  intro P X he hn
  by_contra! hl
  obtain ⟨v,hv,hlen,_,hcard⟩ := square_previous he hn
  have h := (card_le_card (subset_finset (hp.short hv (hlen.trans_le hl)).subset)).trans
    (ternarySuffix_spec u).small
  have hXX : X ++ X <:+ u ++ [a] := ⟨P,by rw [he,List.append_assoc]⟩
  have hc : (X ++ X).toFinset.card ≤ 3 := by
    rw [hcard] at h
    simpa using h
  obtain ⟨r,hr⟩ := small_suffix hXX hc
  exact hg r X [] hn (by rw [← hr,List.append_nil,List.append_assoc])

/-- This also applies to a new letter in a palette of size less than three.
Any terminal square visible on the ternary suffix would put the new letter
on the preceding palette. -/
theorem new_passes (hp : IsPure p u) (hu : Good u) (ha : a ∉ ternarySuffix u) :
    passes p (u ++ [a]) := by
  rw [hp.passes_iff]
  let t := ternarySuffix (u ++ [a])
  have hs := ternarySuffix_spec (u ++ [a])
  by_contra bad
  have hn : t ≠ [] := by
    intro he
    apply bad
    change Good t
    rw [he]
    intro P X Y hX eq
    simp [hX] at eq
  have hg : Good t.dropLast := suffix_good hu (before_suffix hs.suffix hn)
  obtain ⟨q,hq,P,X,he,hx⟩ := LongError.witness hg bad (b := 0) (fun _ _ h => h)
  have hne : X ≠ [] := List.ne_nil_of_length_pos (hx.trans_gt (mem_Ioc.mp hq).1)
  have hX : X <:+ t := ⟨P ++ X,he.symm⟩
  obtain ⟨r,hr⟩ := hs.suffix
  have eq : u ++ [a] = r ++ P ++ X ++ X := by
    rw [← hr]
    change r ++ t = _
    rw [he]
    simp [List.append_assoc]
  obtain ⟨v,hv,_,hav,hc⟩ := square_previous eq hne
  have hc' : v.toFinset.card ≤ 3 := by
    rw [hc]
    exact (card_le_card (subset_finset hX.subset)).trans hs.small
  exact ha ((small_suffix hv hc').subset hav)

/-- A square-free ternary word missing a digit has length at most three. -/
theorem short_binary {t : List Letter} {c : Letter} (hg : Good t) (hc : c ∉ t) :
    t.length ≤ 3 := by
  match t with
  | [] | [_] | [_,_] | [_,_,_] => simp
  | x :: y :: z :: v :: r =>
    have xy : x ≠ y := by
      rintro rfl
      exact hg [] [x] (z :: v :: r) (by simp) rfl
    have yz : y ≠ z := by
      rintro rfl
      exact hg [x] [y] (v :: r) (by simp) rfl
    have zv : z ≠ v := by
      rintro rfl
      exact hg [x,y] [z] r (by simp) rfl
    have three : ∀ a b d e : Fin 3, a ≠ b → b ≠ d → e ≠ a → e ≠ b → e ≠ d → a = d := by decide
    simp only [List.mem_cons,not_or] at hc
    have xz := three x y z c xy yz hc.1 hc.2.1 hc.2.2.1
    have yv := three y z v c yz zv hc.2.1 hc.2.2.1 hc.2.2.2.1
    subst z v
    exact (hg [] [x,y] r (by simp) rfl).elim

private theorem compare_pair {x y c : Letter} (hxy : x ≠ y) (hcx : c ≠ x) (hcy : c ≠ y)
    (h₀ : F ([0,1,0] : List Letter) j ≤ F ([0,1,2] : List Letter) j) :
    F [x,y,x] j ≤ F [x,y,c] j := by
  let σ : Relabel := Equiv.swap 0 x
  let π : Relabel := σ.trans (Equiv.swap (σ 1) y)
  have hs : σ 0 = x := Equiv.swap_apply_left _ _
  have h₁ : π 1 = y := Equiv.swap_apply_left _ _
  have h₀' : π 0 = x :=
    (Equiv.swap_apply_of_ne_of_ne (σ.injective.ne (by decide : (0 : Letter) ≠ 1))
      (hs.trans_ne hxy)).trans hs
  have three : ∀ x y c z : Fin 3, x ≠ y → c ≠ x → c ≠ y → z ≠ x → z ≠ y → z = c := by decide
  have h₂ := three x y c (π 2) hxy hcx hcy
    (by rw [← h₀']; exact π.injective.ne (by decide))
    (by rw [← h₁]; exact π.injective.ne (by decide))
  rw [← F_relabel π [0,1,0],← F_relabel π [0,1,2]] at h₀
  simpa [h₀',h₁,h₂] using h₀

/-- A digit unused in the prefix dominates any continuation. Only the
length-two case needs an estimate, namely 010 versus 012. -/
theorem new_digit {t : List Letter} {c : Letter} (hc : c ∉ t)
    (h₀ : F ([0,1,0] : List Letter) j ≤ F ([0,1,2] : List Letter) j) (x : Letter) :
    F (t ++ [x]) j ≤ F (t ++ [c]) j := by
  by_cases hx : x ∈ t
  · by_cases hg : Good (t ++ [x])
    · have hn : c ≠ x := by rintro rfl; exact hc hx
      have hl := short_binary hg (c := c) (by simp [hc,hn])
      simp only [List.length_append,List.length_cons,List.length_nil] at hl
      match t with
      | [] => simp at hx
      | [a] =>
        simp at hx
        subst x
        exact (hg [] [a] [] (by simp) rfl).elim
      | [a,b] =>
        have hab : a ≠ b := by
          rintro rfl
          exact hg [] [a] [x] (by simp) rfl
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hx hc
        rcases hx with rfl|rfl
        · exact compare_pair hab hc.1 hc.2 h₀
        exact (hg [a] [x] [] (by simp) rfl).elim
      | _ :: _ :: _ :: _ => simp at hl; omega
    rw [F_bad hg]
    exact F_nonneg _ _
  have hfix : t.map (Equiv.swap x c) = t := by
    have e : t.map (Equiv.swap x c) = t.map id := by
      apply List.map_inj_left.mpr
      intro y hy
      exact Equiv.swap_apply_of_ne_of_ne (fun e => hx (e ▸ hy)) (fun e => hc (e ▸ hy))
    simpa using e
  rw [← F_relabel (Equiv.swap x c) (t ++ [x])]
  simp [hfix]

theorem Label.good {e : α → Letter} (h : Label s e) (hs : Good s) : Good (s.map e) := by
  by_cases hn : s = []
  · simpa [hn] using (show Good ([] : List Letter) from by
      intro r x t hx he
      simp [hx] at he)
  let d (x : Letter) := if hy : ∃ y ∈ s, e y = x then hy.choose else s.getLast hn
  have hback : (s.map e).map d = s := by
    rw [List.map_map]
    have heq : s.map (d ∘ e) = s.map id := by
      apply List.map_inj_left.mpr
      intro x hx
      have hy : ∃ y ∈ s, e y = e x := ⟨x,hx,rfl⟩
      change d (e x) = x
      rw [show d (e x) = hy.choose by simp only [d,dif_pos hy]]
      exact h _ hy.choose_spec.1 x hx hy.choose_spec.2
    simpa using heq
  intro r x t hx he
  apply hs (r.map d) (x.map d) (t.map d) (by simpa)
  rw [← hback,he]
  simp

theorem leaf_value (hu : Good u) : exactValue u 0 = 1 := by
  obtain ⟨e,he⟩ := exists_label (ternarySuffix_spec u).small
  rw [exactValue_eq he]
  exact F_zero (he.good (suffix_good hu (ternarySuffix_spec u).suffix))

private theorem old_digit {e : α → Letter} (h : Label s e) (ha : a ∈ s) (j : ℕ) :
    value (s ++ [a]) j = F (s.map e ++ [e a]) j := by
  have hs : s ++ [a] ⊆ s := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact h
    simpa [List.mem_singleton.mp h] using ha
  have h' := h.restrict hs
  rw [value_eq h'.small h']
  simp

private theorem unused_digit {e : α → Letter} (h : Label s e) (ha : a ∉ s)
    (hc : (s ++ [a]).toFinset.card ≤ 3)
    (h₀ : F ([0,1,0] : List Letter) j ≤ F ([0,1,2] : List Letter) j) (x : Letter) :
    F (s.map e ++ [x]) j ≤ value (s ++ [a]) j := by
  obtain ⟨d,hd⟩ := exists_label hc
  have hd' : Label s d := hd.restrict (by intro y hy; simp [hy])
  obtain ⟨π,hπ⟩ := h.perm hd'
  have hc' : d a ∉ s.map d := by
    intro hmem
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hmem
    exact ha ((hd y (by simp [hy]) a (by simp) he) ▸ hy)
  have he : s.map (π ∘ e) = s.map d := List.map_inj_left.mpr hπ
  rw [value_eq hc hd,← F_relabel π (s.map e ++ [x])]
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_map,he]
  exact new_digit hc' h₀ _

/-- A partial injection matches the old letters. Each of the remaining
children can supply any missing ternary contribution. -/
theorem cover {B C : Finset α} {e : α → Letter} (hB : B.card = 3) (hC : C ⊆ B)
    (he : Set.InjOn e (C : Set α)) (R : Letter → ℝ) (V : α → ℝ)
    (hit : ∀ a ∈ C, R (e a) ≤ V a)
    (miss : ∀ a ∈ B, a ∉ C → ∀ x, R x ≤ V a) :
    ∑ x, R x ≤ ∑ a ∈ B, V a := by
  have hi : C.image e ⊆ univ := subset_univ _
  have hc : (univ \ C.image e).card = (B \ C).card := by
    rw [card_sdiff_of_subset hi,card_sdiff_of_subset hC,card_image_of_injOn he,hB]
    simp [Letter]
  rw [← sum_sdiff hi,← sum_sdiff hC,sum_image he]
  refine add_le_add ?_ (sum_le_sum hit)
  obtain ⟨m,_,hm⟩ := exists_max_image univ R univ_nonempty
  calc
    _ ≤ ∑ _x ∈ univ \ C.image e, R m := sum_le_sum (fun x _ => hm x (mem_univ _))
    _ = ∑ _a ∈ B \ C, R m := by rw [sum_const,sum_const,hc]
    _ ≤ _ := sum_le_sum (fun a ha => miss a (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2 m)

/-- Equation (3) at a pure vertex, with j steps left at the children. The
fee is the amount charged (the rate times W j). The only numerical inputs
are (7) on fresh children and the comparison between 010 and 012. -/
theorem local_bound {B : Finset α} {H fee : List α → ℝ}
    (hp : IsPure p u) (hu : Good u) (hB : B.card = 3)
    (hparent : H u = exactValue u (j+1))
    (hexact : ∀ a ∈ B, passes p (u ++ [a]) → IsPure p (u ++ [a]) →
      H (u ++ [a]) = exactValue (u ++ [a]) j)
    (hfree : ∀ a ∈ B, ¬FreshEdge (u ++ [a]) → fee (u ++ [a]) = 0)
    (hseed : ∀ a ∈ B, FreshEdge (u ++ [a]) → ∀ z ∈ ternarySuffix u,
      value (retained p u ++ [z]) j ≤ max (H (u ++ [a]) - fee (u ++ [a])) 0)
    (h₀ : F ([0,1,0] : List Letter) j ≤ F ([0,1,2] : List Letter) j) :
    H u ≤ ∑ a ∈ B, if passes p (u ++ [a]) then max (H (u ++ [a]) - fee (u ++ [a])) 0
      else 0 := by
  let V (a : α) := if passes p (u ++ [a]) then max (H (u ++ [a]) - fee (u ++ [a])) 0
    else 0
  have move (a : α) (h : a ∈ B) (hn : ¬FreshEdge (u ++ [a])) :
      value (ternarySuffix u ++ [a]) j ≤ V a := by
    have hc := nonfresh_iff.mp hn
    have hs := suffix_snoc hc
    unfold V
    by_cases ha : passes p (u ++ [a])
    · rw [if_pos ha,hfree a h hn,sub_zero,hexact a h ha (hp.snoc hc),exactValue,hs]
      exact le_max_left _ _
    rw [if_neg ha]
    rw [hp.passes_iff,hs] at ha
    exact (value_bad ha j).le
  obtain ⟨e,he⟩ := exists_label (ternarySuffix_spec u).small
  let C := B ∩ (ternarySuffix u).toFinset
  have hC : C ⊆ B := inter_subset_left
  have hE : Set.InjOn e (C : Set α) := he.injOn.mono (by
    intro x hx
    exact (mem_inter.mp hx).2)
  rw [hparent,exactValue_eq he,F_step]
  refine cover hB hC hE (fun x => F ((ternarySuffix u).map e ++ [x]) j) V ?_ ?_
  · intro a h
    have ha := List.mem_toFinset.mp (mem_inter.mp h).2
    rw [← old_digit he ha]
    exact move a (hC h) (fun hf => (fresh_iff.mp hf).2 ha)
  intro a h hmiss x
  have ha : a ∉ ternarySuffix u :=
    fun hx => hmiss (mem_inter.mpr ⟨h,List.mem_toFinset.mpr hx⟩)
  by_cases hf : FreshEdge (u ++ [a])
  · obtain ⟨z,hz,rfl⟩ := he.full (fresh_iff.mp hf).1 x
    rw [← old_digit he hz]
    unfold V
    rw [if_pos (new_passes hp hu ha)]
    exact (value_suffix_le (snoc_suffix hp.retained_suffix z) j).trans (hseed a h hf z hz)
  exact (unused_digit he ha (nonfresh_iff.mp hf) h₀ x).trans (move a h hf)

/-- For the numerical seed table (p = 13), the retained suffix sees the
entire palette. Four preceding letters suffice unless the parent is shorter. -/
theorem IsPure.retained_palette (hp : IsPure p u) (hp₅ : 5 ≤ p) (hu : Good u) :
    (retained p u).toFinset = (ternarySuffix u).toFinset := by
  have hs := hp.retained_suffix
  apply Subset.antisymm (subset_finset hs.subset)
  intro z hz
  have hz' := List.mem_toFinset.mp hz
  by_contra h
  obtain ⟨e,he⟩ := exists_label (ternarySuffix_spec u).small
  have hm : e z ∉ (retained p u).map e := by
    intro hmem
    obtain ⟨y,hy,heq⟩ := List.mem_map.mp hmem
    exact h (List.mem_toFinset.mpr ((he y (hs.subset hy) z hz' heq) ▸ hy))
  have hg : Good (retained p u) := suffix_good hu (List.drop_suffix _ _)
  have hl := short_binary ((he.restrict hs.subset).good hg) hm
  rw [List.length_map,retained,List.length_drop] at hl
  have hdrop : u.length - (p-1) = 0 := by omega
  apply h
  rw [retained,hdrop,List.drop_zero]
  exact List.mem_toFinset.mpr ((ternarySuffix_spec u).suffix.subset hz')

theorem seed_shape (hp : IsPure p u) (hp₅ : 5 ≤ p) (hu : Good u)
    (hf : FreshEdge (u ++ [a])) :
    Good (retained p u) ∧ (retained p u).toFinset.card = 3 ∧
    3 ≤ (retained p u).length ∧ (retained p u).length < p ∧ a ∉ retained p u := by
  have he := hp.retained_palette hp₅ hu
  obtain ⟨hc,ha⟩ := fresh_iff.mp hf
  have hcard : (retained p u).toFinset.card = 3 := by rw [he,hc]
  refine ⟨suffix_good hu (List.drop_suffix _ _), hcard,
    hcard.ge.trans (List.toFinset_card_le _), ?_,fun h => ha (hp.retained_suffix.subset h)⟩
  rw [retained,List.length_drop]
  omega

end SquareFreeLists.Pure

namespace SquareFreeLists.Mask
open Finset LongError
open scoped Classical
variable {α : Type} {p : ℕ} {w : List α} {i j : ℕ} {x z : α}

/-- In the retained window, position zero is the most recent letter. -/
noncomputable def positions (p : ℕ) (w : List α) (z : α) : Finset ℕ :=
  (range p).filter fun i => w.reverse[i]? = some z

theorem mem_positions : i ∈ positions p w z ↔ i < p ∧ w.reverse[i]? = some z := by
  simp [positions]

/-- Padding symbols are all distinct. Equalities at distinct indices must
therefore be witnessed by an actual common letter. -/
def Same (w : List α) (i j : ℕ) : Prop :=
  i = j ∨ ∃ z, w.reverse[i]? = some z ∧ w.reverse[j]? = some z

def Forced (known : ℕ → ℕ → Prop) (r : Fin p → ℕ) (i j : ℕ) : Prop :=
  i < p ∧ j < p ∧ (known i j ∨ ∃ q : Fin p, i < r q ∧ j = q.val + 1 + i)

def Joined (known : ℕ → ℕ → Prop) (r : Fin p → ℕ) : ℕ → ℕ → Prop :=
  Relation.EqvGen (Forced known r)

structure Eligible (n : ℕ) (known : ℕ → ℕ → Prop) (r : Fin p → ℕ) (m : Finset ℕ) : Prop where
  inside : m ⊆ range n
  closed : ∀ i j, Joined known r i j → (i ∈ m ↔ j ∈ m)
  adjacent : ∀ i, i ∈ m → i + 1 ∉ m
  mismatch : ∀ q : Fin p, r q ∈ m → q.val + 1 + r q ∉ m
  blocks : ∀ a k : ℕ, 0 < k → a + 2*k ≤ p →
    ¬∀ t < k, Joined known r (a+t) (a+k+t) ∨ (a+t ∈ m ∧ a+k+t ∈ m)

noncomputable def candidates (n : ℕ) (known : ℕ → ℕ → Prop) (r : Fin p → ℕ) :
    Finset (Finset ℕ) := (range n).powerset.filter (Eligible n known r)

def update (r : Fin p → ℕ) (m : Finset ℕ) (q : Fin p) : ℕ :=
  if q.val ∈ m then r q + 1 else 0

def Accepted (r : Fin p → ℕ) (m : Finset ℕ) : Prop :=
  ∀ q : Fin p, update r m q < q.val + 1

theorem positions_disjoint (ne : x ≠ z) : Disjoint (positions p w x) (positions p w z) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact ne (Option.some.inj ((mem_positions.mp hi).2.symm.trans (mem_positions.mp hj).2))

theorem positions_inside (p : ℕ) (w : List α) (z : α) :
    positions p w z ⊆ range (min p w.length) := by
  intro i hi
  obtain ⟨hip,he⟩ := mem_positions.mp hi
  obtain ⟨hil,_⟩ := List.getElem?_eq_some_iff.mp he
  exact mem_range.mpr (lt_min hip (by simpa using hil))

theorem positions_absent (hz : z ∉ w.reverse.take p) : positions p w z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hl,e⟩ := mem_positions.mp hi
  rw [← List.getElem?_take_of_lt hl] at e
  obtain ⟨h,he⟩ := List.getElem?_eq_some_iff.mp e
  exact hz (he ▸ List.getElem_mem h)

theorem Same.symm (h : Same w i j) : Same w j i := by
  rcases h with e | ⟨x,hx,hy⟩
  · exact .inl e.symm
  exact .inr ⟨x,hy,hx⟩

theorem Same.trans {k : ℕ} (h : Same w i j) (h' : Same w j k) : Same w i k := by
  rcases h with rfl | ⟨x,hx,hy⟩
  · exact h'
  rcases h' with rfl | ⟨z,hz,hk⟩
  · exact .inr ⟨x,hx,hy⟩
  have ex := Option.some.inj (hy.symm.trans hz)
  exact .inr ⟨x,hx,by rw [ex]; exact hk⟩

theorem Same.read (h : Same w i j) : w.reverse[i]? = w.reverse[j]? := by
  rcases h with rfl | ⟨x,hx,hy⟩
  · rfl
  exact hx.trans hy.symm

/-- Every position in a recorded overlap matches its translated copy.
Both reads succeed, even if the window is only partially occupied. -/
theorem overlap_letters {q t : ℕ} (ht : t < overlap w q) :
    ∃ z, w.reverse[t]? = some z ∧ w.reverse[q+t]? = some z := by
  obtain ⟨l,a,v,he,hq,ha⟩ := match_pos (Nat.zero_le t |>.trans_lt ht)
  have lt : t < a.reverse.length := by rw [List.length_reverse]; omega
  refine ⟨a.reverse[t],?_,?_⟩
  · rw [he,List.reverse_append,List.getElem?_append_left lt]
    exact List.getElem?_eq_getElem lt
  have hr : w.reverse = (a.reverse ++ v.reverse) ++ (a.reverse ++ l.reverse) := by
    rw [he]
    simp [List.append_assoc]
  have hl : (a.reverse ++ v.reverse).length = q := by simp [hq]
  rw [hr,List.getElem?_append_right (by omega),hl,Nat.add_sub_cancel_left,
      List.getElem?_append_left lt]
  exact List.getElem?_eq_getElem lt

/-- Equality at the first mismatch after a proper overlap would extend it. -/
theorem next_mismatch {q : ℕ} (lt : overlap w q < q)
    (hx : w.reverse[overlap w q]? = some x) :
    w.reverse[q + overlap w q]? ≠ some x := by
  intro hy
  obtain ⟨hlen,_⟩ := List.getElem?_eq_some_iff.mp hy
  rw [List.length_reverse] at hlen
  obtain ⟨l,a,v,he,hq,ha⟩ := attained (show q ≤ w.length by omega)
  have vn : v ≠ [] := List.ne_nil_of_length_pos (by omega)
  have e := congrArg List.length he
  simp only [List.length_append] at e
  have ln : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hv : v = v.dropLast ++ [x] := by
    have eq : w = (l ++ a ++ v.dropLast) ++ [v.getLast vn] ++ a := by
      rw [he,List.append_assoc (l ++ a) v.dropLast,List.dropLast_append_getLast]
    rw [ha,eq, List.reverse_append,List.getElem?_append_right (by rw [List.length_reverse]),
      show a.length - a.reverse.length = 0 by rw [List.length_reverse]; omega] at hx
    have ex : v.getLast vn = x := by simpa using hx
    rw [← ex,List.dropLast_append_getLast]
  have hl : l = l.dropLast ++ [x] := by
    have eq : w = (l.dropLast ++ [l.getLast ln]) ++ (a ++ v ++ a) := by
      rw [List.dropLast_append_getLast,he]
      simp [List.append_assoc]
    rw [ha,eq,List.reverse_append,List.getElem?_append_right
        (by simp only [List.length_reverse,List.length_append]; omega),
      show q + a.length - (a ++ v ++ a).reverse.length = 0 by
        simp only [List.length_reverse,List.length_append]; omega] at hy
    have ex : l.getLast ln = x := by simpa using hy
    rw [← ex,List.dropLast_append_getLast]
  have hm : ShiftMatch w q (overlap w q + 1) := by
    refine ⟨l.dropLast,[x] ++ a,v.dropLast,?_,?_,?_⟩
    · exact he.trans (by conv => lhs; rw [hl,hv]
                         simp [List.append_assoc])
    · simp only [List.length_append,List.length_cons,List.length_nil,List.length_dropLast]
      omega
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  exact (Nat.lt_succ_self _).not_ge (le_overlap hm)


variable {known : ℕ → ℕ → Prop}

/-- Even the full equivalence closure of the recorded equalities is sound. -/
theorem joined_spec (hk : ∀ i j, known i j → Same w i j)
    (h : Joined known (memory p w).2 i j) : Same w i j ∧ (i < p ↔ j < p) := by
  induction h with
  | rel i j h =>
    obtain ⟨hi,hj,hk' | ⟨q,ht,rfl⟩⟩ := h
    · exact ⟨hk i j hk',iff_of_true hi hj⟩
    exact ⟨.inr (overlap_letters (q := q.val+1) ht),iff_of_true hi hj⟩
  | refl => exact ⟨.inl rfl,Iff.rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1,ih.2.trans ih'.2⟩

theorem padded_singleton (hk : ∀ i j, known i j → Same w i j)
    (h : Joined known (memory p w).2 i j) (pad : w.length ≤ i) : i = j := by
  rcases (joined_spec hk h).1 with he | ⟨z,hz,_⟩
  · exact he
  obtain ⟨hl,_⟩ := List.getElem?_eq_some_iff.mp hz
  rw [List.length_reverse] at hl
  omega

/-- An alleged doubled block forces real letters at both ends, even when the
enumeration tries blocks crossing the end of the occupied window. -/
theorem no_double (hg : Good w) (a k : ℕ) (hk : 0 < k) :
    ¬∀ t < k, Same w (a+t) (a+k+t) := by
  intro same
  have hl : a + 2*k ≤ w.reverse.length := by
    rcases same (k-1) (by omega) with he | ⟨z,_,hz⟩
    · omega
    obtain ⟨le,_⟩ := List.getElem?_eq_some_iff.mp hz
    omega
  let r := w.reverse.drop a
  have lr : r.length = w.reverse.length - a := List.length_drop
  have l1 : (r.take k).length = k := by rw [List.length_take]; omega
  have l2 : ((r.drop k).take k).length = k := by
    rw [List.length_take,List.length_drop]; omega
  have eq : r.take k = (r.drop k).take k := by
    apply List.ext_getElem (l1.trans l2.symm)
    intro t ht ht'
    have e := (same t (by omega)).read
    rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)] at e
    simp only [r,List.drop_drop,List.getElem_take,List.getElem_drop]
    exact Option.some.inj e
  apply Reversal.good_reverse hg (w.reverse.take a) (r.take k) ((r.drop k).drop k)
    (List.ne_nil_of_length_pos (by omega))
  rw [List.append_assoc,List.append_assoc]
  have tail : r.take k ++ (r.drop k).drop k = r.drop k := by rw [eq,List.take_append_drop]
  rw [tail,List.take_append_drop]
  exact (List.take_append_drop a w.reverse).symm

theorem eligible (hg : Good w) (known : ℕ → ℕ → Prop)
    (hk : ∀ i j, known i j → Same w i j) (p : ℕ) (z : α) :
    Eligible (min p w.length) known (memory p w).2 (positions p w z) := by
  refine ⟨positions_inside p w z,?_,?_,?_,?_⟩
  · intro i j hij
    have h := joined_spec hk hij
    rw [mem_positions,mem_positions,h.1.read,h.2]
  · intro i hi hj
    apply no_double hg i 1 (by decide)
    intro t ht
    have e : t = 0 := by omega
    rw [e]
    exact .inr ⟨z,(mem_positions.mp hi).2,(mem_positions.mp hj).2⟩
  · intro q hi hj
    exact next_mismatch (q := q.val+1) (safe_iff.mpr (good_pass hg p) q)
      (mem_positions.mp hi).2 (mem_positions.mp hj).2
  intro a k hl _ hm
  apply no_double hg a k hl
  intro t ht
  rcases hm t ht with e | ⟨hi,hj⟩
  · exact (joined_spec hk e).1
  exact .inr ⟨z,(mem_positions.mp hi).2,(mem_positions.mp hj).2⟩

theorem mem_candidates (hg : Good w) (known : ℕ → ℕ → Prop)
    (hk : ∀ i j, known i j → Same w i j) (p : ℕ) (z : α) :
    positions p w z ∈ candidates (min p w.length) known (memory p w).2 :=
  mem_filter.mpr ⟨mem_powerset.mpr (positions_inside p w z),eligible hg known hk p z⟩

/-- Applying the mask update computes exactly the new overlap vector. -/
theorem memory_update (hg : Good w) (p : ℕ) (z : α) :
    (memory p (w ++ [z])).2 = update (memory p w).2 (positions p w z) := by
  rw [memory_snoc (good_pass hg p)]
  funext q
  simp only [advance,update,memory,List.getElem?_take_of_lt q.isLt,
    mem_positions,q.isLt,true_and]

theorem accepted_iff (hg : Good w) :
    Accepted (memory p w).2 (positions p w z) ↔ Pass p (w ++ [z]) := by
  rw [← safe_iff]
  unfold Safe
  rw [memory_update hg]
  rfl

/-- A short ternary suffix needs no second test. Any square in that suffix
must end at the new letter because the old prefix was square-free. -/
theorem passes_iff (hg : Good w) (hs : (ternarySuffix (w ++ [z])).length ≤ p) :
    passes p (w ++ [z]) ↔ Accepted (memory p w).2 (positions p w z) := by
  rw [accepted_iff hg]
  constructor
  · rintro ⟨h,_⟩ i ⟨l,a,he,rfl⟩ hi
    exact h l a he (List.ne_nil_of_length_pos hi)
  intro hp
  refine ⟨fun l a he hn => hp a.length ⟨l,a,he,rfl⟩ (List.length_pos_of_ne_nil hn),?_⟩
  let s := ternarySuffix (w ++ [z])
  obtain ⟨u,hu⟩ := (ternarySuffix_spec (w ++ [z])).suffix
  change u ++ s = w ++ [z] at hu
  have hprev : Good s.dropLast := by
    by_cases e : s = []
    · rw [e]
      intro l a r ha eq
      simp [ha] at eq
    have hh := congrArg List.dropLast hu
    rw [List.dropLast_append_of_ne_nil e] at hh
    exact Good.right (l := u) (by rw [hh]; simpa using hg)
  have hpass : Pass p s := by
    rintro i ⟨l,a,he,rfl⟩ hi
    exact hp a.length ⟨u ++ l,a,by rw [← hu,he]; simp [List.append_assoc],rfl⟩ hi
  by_contra hn
  obtain ⟨i,hi,_⟩ := witness hprev hn hpass
  obtain ⟨lo,up⟩ := mem_Ioc.mp hi
  change s.length ≤ p at hs
  omega

theorem empty_update (r : Fin p → ℕ) : update r ∅ = fun _ => 0 := by
  funext i
  simp [update]

theorem last_rejected (r : Fin p → ℕ) {m : Finset ℕ} (hp : 0 < p) (hm : 0 ∈ m) :
    ¬Accepted r m := by
  intro h
  have bad := h ⟨0,hp⟩
  simp [update,hm] at bad

/-- There are always two distinct letters other than the last. Their masks
are disjoint even when both are empty. Rejected moves remain candidates. -/
theorem two_actions (hg : Good w) (known : ℕ → ℕ → Prop)
    (hk : ∀ i j, known i j → Same w i j) (p : ℕ) (last : α)
    (B : Finset α) (hB : B.card = 3) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ x ≠ last ∧ y ≠ last ∧
      positions p w x ∈ candidates (min p w.length) known (memory p w).2 ∧
      positions p w y ∈ candidates (min p w.length) known (memory p w).2 ∧
      Disjoint (positions p w x) (positions p w y) := by
  have many : 1 < (B.erase last).card := by
    by_cases h : last ∈ B
    · rw [card_erase_of_mem h,hB]; decide
    rw [erase_eq_of_notMem h,hB]; decide
  obtain ⟨x,y,hx,hy,ne⟩ := one_lt_card_iff.mp many
  obtain ⟨xl,xb⟩ := mem_erase.mp hx
  obtain ⟨yl,yb⟩ := mem_erase.mp hy
  exact ⟨x,xb,y,yb,ne,xl,yl,mem_candidates hg known hk p x,mem_candidates hg known hk p y,
    positions_disjoint ne⟩

end SquareFreeLists.Mask


namespace SquareFreeLists.Ranks
open scoped Classical
variable {α : Type} {w s : List α} {x y : α}

/-- Distinct letters seen since the last occurrence of x (all letters if absent). -/
noncomputable def newer (w : List α) (x : α) : Finset α :=
  (w.reverse.takeWhile (fun z => decide (z ≠ x))).toFinset

@[simp] theorem newer_self (w : List α) (x : α) : newer (w ++ [x]) x = ∅ := by
  simp [newer]

theorem newer_snoc (w : List α) (h : x ≠ y) :
    newer (w ++ [x]) y = insert x (newer w y) := by
  simp [newer, h]

theorem newer_of_split (l : List α) (hx : x ∉ s) :
    newer (l ++ [x] ++ s) x = s.toFinset := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s z ih =>
    simp at hx
    rw [← List.append_assoc, newer_snoc _ (Ne.symm hx.2), ih hx.1]
    simp

theorem lastSplit (hx : x ∈ w) : ∃ l s, w = l ++ [x] ++ s ∧ x ∉ s := by
  induction w using List.reverseRecOn with
  | nil => simp at hx
  | append_singleton w z ih =>
    by_cases h : x = z
    · subst z; exact ⟨w, [], by simp⟩
    obtain ⟨l, s, rfl, hs⟩ := ih (by simpa [h] using hx)
    exact ⟨l, s ++ [z], by simp [hs, h]⟩

theorem newer_sub (l : List α) (hx : x ∈ s) : insert x (newer (l ++ s) x) ⊆ s.toFinset := by
  obtain ⟨r, t, rfl, ht⟩ := lastSplit hx
  rw [← List.append_assoc, ← List.append_assoc, newer_of_split _ ht]
  intro z hz
  simp at hz ⊢
  tauto

theorem newer_lt (hy : y ∈ w) (hx : x ∈ newer w y) :
    (newer w x).card < (newer w y).card := by
  obtain ⟨l, t, rfl, ht⟩ := lastSplit hy
  rw [newer_of_split _ ht] at hx ⊢
  have hm := List.mem_toFinset.mp hx
  have hc := Finset.card_le_card (newer_sub (l ++ [y]) hm)
  have hnx : x ∉ newer (l ++ [y] ++ t) x := by
    obtain ⟨r,u,he,hu⟩ := lastSplit (show x ∈ l ++ [y] ++ t from List.mem_append_right _ hm)
    rw [he, newer_of_split _ hu]
    simpa
  rw [Finset.card_insert_of_notMem hnx] at hc
  exact hc

theorem newer_or (hx : x ∈ w) (hy : y ∈ w) (hne : x ≠ y) :
    x ∈ newer w y ∨ y ∈ newer w x := by
  induction w using List.reverseRecOn with
  | nil => simp at hx
  | append_singleton w z ih =>
    by_cases h : z = x
    · subst z
      exact Or.inl (by rw [newer_snoc _ hne]; simp)
    by_cases k : z = y
    · subst z
      exact Or.inr (by rw [newer_snoc _ hne.symm]; simp)
    rw [newer_snoc _ k, newer_snoc _ h]
    exact (ih (by simpa [Ne.symm h] using hx) (by simpa [Ne.symm k] using hy)).imp
      (Finset.mem_insert_of_mem) (Finset.mem_insert_of_mem)

/-- Rank zero is newest, three is the code for every outsider. -/
noncomputable def rank (w : List α) (x : α) : ℕ :=
  if x ∈ w then min 3 (newer w x).card else 3

theorem rank_le (w : List α) (x : α) : rank w x ≤ 3 := by
  unfold rank
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem rank_inj (hx : rank w x < 3) (he : rank w x = rank w y) : x = y := by
  by_contra hne
  unfold rank at hx he
  split at hx
  · rename_i h
    rw [if_pos h] at he
    split at he
    · rename_i k
      rcases newer_or h k hne with hl | hr
      · have := newer_lt k hl
        omega
      · have := newer_lt h hr
        omega
    · omega
  · omega

@[simp] theorem rank_self (w : List α) (x : α) : rank (w ++ [x]) x = 0 := by
  simp [rank]

/-- The selected rank moves to zero. Each more recent letter moves down
one slot, and all older letters stay put. -/
def move (chosen old : ℕ) (hit : Prop) [Decidable hit] : ℕ :=
  if hit then 0 else if old < chosen then old + 1 else old

theorem rank_step (w : List α) (x y : α) :
    rank (w ++ [x]) y = move (rank w x) (rank w y) (y = x) := by
  by_cases h : y = x
  · simp [h, move]
  simp only [move, if_false, rank, List.mem_append, List.mem_singleton, h, or_false,
    newer_snoc _ (Ne.symm h)]
  by_cases hy : y ∈ w
  · simp only [if_pos hy]
    by_cases hx : x ∈ w
    · rw [if_pos hx]
      by_cases hn : x ∈ newer w y
      · rw [Finset.insert_eq_of_mem hn]
        have := newer_lt hy hn
        split <;> omega
      have := newer_lt hx ((newer_or hx hy (Ne.symm h)).resolve_left hn)
      rw [Finset.card_insert_of_notMem hn]
      split <;> omega
    · have hn : x ∉ newer w y := by
        intro hmem
        have hsub := newer_sub [] hy
        rw [List.nil_append] at hsub
        exact hx (List.mem_toFinset.mp (hsub (Finset.mem_insert_of_mem hmem)))
      rw [if_neg hx, Finset.card_insert_of_notMem hn]
      split <;> omega
  · simp only [if_neg hy]
    split_ifs <;> omega

/-- A code outside the alphabet is also used at absent positions.
Equality of two such codes gives no equality information. -/
noncomputable def code (w : List α) (i : ℕ) : ℕ :=
  match w.reverse[i]? with
  | none => 3
  | some z => rank w z

theorem code_of_get {i : ℕ} (h : w.reverse[i]? = some x) : code w i = rank w x := by
  simp [code, h]

theorem same {i j : ℕ} (h : code w i = code w j) (hsmall : code w i < 3) :
    Mask.Same w i j := by
  cases hi : w.reverse[i]? with
  | none => simp [code, hi] at hsmall
  | some z =>
    cases hj : w.reverse[j]? with
    | none => simp [code, hj] at h hsmall; omega
    | some t =>
      rw [code_of_get hi] at hsmall h
      rw [code_of_get hj] at h
      obtain rfl := rank_inj hsmall h
      exact Or.inr ⟨z, hi, hj⟩

theorem old_mask (p : ℕ) (hx : rank w x < 3) :
    Mask.positions p w x = (Finset.range p).filter fun i => code w i = rank w x := by
  ext i
  rw [Mask.mem_positions, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => ⟨h.1, code_of_get h.2⟩
  · rintro ⟨hi,h⟩
    refine ⟨hi, ?_⟩
    cases he : w.reverse[i]? with
    | none => simp [code, he] at h; omega
    | some z =>
      rw [code_of_get he] at h
      rw [rank_inj hx h.symm]

theorem fresh_mask {p : ℕ} (hx : rank w x = 3) :
    Mask.positions p w x ⊆ (Finset.range p).filter fun i => code w i = 3 := by
  intro i hi
  obtain ⟨hp, he⟩ := Mask.mem_positions.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, (code_of_get he).trans hx⟩

/-- The retained window has fixed length; the mask identifies which outsider
occurrences receive code zero even when the chosen letter was not in the palette. -/
noncomputable def window (p : ℕ) (w : List α) : Fin p → ℕ := fun i => code w i.val

def advance {p : ℕ} (old : Fin p → ℕ) (chosen : ℕ) (mask : Finset ℕ) : Fin p → ℕ :=
  fun i => if h : i.val = 0 then 0 else
    move chosen (old ⟨i.val - 1, by omega⟩) (i.val - 1 ∈ mask)

theorem window_step (p : ℕ) (w : List α) (x : α) :
    window p (w ++ [x]) = advance (window p w) (rank w x) (Mask.positions p w x) := by
  funext i
  obtain ⟨_ | j, hj⟩ := i
  · simp [window, advance, code]
  have hp : j < p := by omega
  simp only [window, advance, Nat.succ_ne_zero, ↓reduceDIte, Nat.succ_sub_one, code,
    List.reverse_append, List.reverse_singleton, List.singleton_append, List.getElem?_cons_succ]
  cases he : w.reverse[j]? with
  | none =>
    have := rank_le w x
    simp [move, Mask.mem_positions, he, not_lt_of_ge this]
  | some y => simp [rank_step, move, Mask.mem_positions, hp, he]

/-- Equivalence of the recency palette and the maximal ternary suffix. -/
theorem rank_lt_iff : rank w x < 3 ↔ x ∈ ternarySuffix w := by
  have hs := ternarySuffix_spec w
  constructor
  · intro h
    unfold rank at h
    split at h
    · rename_i hx
      obtain ⟨l, t, rfl, ht⟩ := lastSplit hx
      rw [newer_of_split _ ht] at h
      have suf : x :: t <:+ l ++ [x] ++ t := ⟨l, by simp⟩
      have hc : (x :: t).toFinset.card ≤ 3 := by simp [ht]; omega
      exact (suffixCompare suf hs.suffix (hs.longest _ suf hc)).subset (by simp)
    · omega
  · intro hx
    have hm := hs.suffix.subset hx
    have sub : insert x (newer w x) ⊆ (ternarySuffix w).toFinset := by
      obtain ⟨l,hl⟩ := hs.suffix
      have h := newer_sub l hx
      rwa [hl] at h
    have hle := (Finset.card_le_card sub).trans hs.small
    have hn : x ∉ newer w x := by
      obtain ⟨l,t,rfl,ht⟩ := lastSplit hm
      rw [newer_of_split _ ht]
      simpa
    rw [Finset.card_insert_of_notMem hn] at hle
    rw [rank, if_pos hm]
    omega

theorem rank_eq_three : rank w x = 3 ↔ x ∉ ternarySuffix w := by
  rw [← rank_lt_iff]
  have := rank_le w x
  omega

/-- The ranks alone identify the newest palette segment: everything newer
than its boundary has a true rank, and the boundary itself is an outsider
(or padding when the whole word is ternary). -/
theorem before_boundary {i : ℕ} (hi : i < (ternarySuffix w).length) : code w i < 3 := by
  obtain ⟨l, hl⟩ := (ternarySuffix_spec w).suffix
  have h : i < (ternarySuffix w).reverse.length := by simpa
  have he : w.reverse[i]? = some ((ternarySuffix w).reverse[i]) := by
    have hr := congrArg List.reverse hl
    rw [List.reverse_append] at hr
    rw [← hr, List.getElem?_append_left h, List.getElem?_eq_getElem h]
  rw [code_of_get he, rank_lt_iff]
  exact List.mem_reverse.mp (List.getElem_mem _)

theorem boundary (w : List α) : code w (ternarySuffix w).length = 3 := by
  obtain ⟨l, hl⟩ := (ternarySuffix_spec w).suffix
  cases l using List.reverseRecOn with
  | nil =>
    have he : (ternarySuffix w).length = w.reverse.length := by
      simpa using congrArg List.length hl
    rw [he]
    simp [code]
  | append_singleton l z =>
    have hz : z ∉ ternarySuffix w := by
      intro hm
      have hs : z :: ternarySuffix w <:+ w := ⟨l, by simpa using hl⟩
      have hc : (z :: ternarySuffix w).toFinset.card ≤ 3 := by
        simpa [Finset.insert_eq_of_mem, hm] using (ternarySuffix_spec w).small
      have := (ternarySuffix_spec w).longest _ hs hc
      simp at this
    have he : w.reverse[(ternarySuffix w).length]? = some z := by
      have hr := congrArg List.reverse hl
      rw [List.reverse_append, List.reverse_append] at hr
      rw [← hr, List.getElem?_append_right (by simp)]
      simp
    exact (code_of_get he).trans (rank_eq_three.mpr hz)

/-- A fresh edge resets the suffix to exactly one of the two short shapes. -/
theorem fresh_shape (hg : Good w) (hf : FreshEdge (w ++ [x])) :
    ResetShape (ternarySuffix (w ++ [x])) := by
  obtain ⟨p,t,z,he,hc,hz⟩ := hf
  have h : w = p ++ t := List.append_inj_left' he rfl
  have ht := Good.right (h ▸ hg : Good (p ++ t))
  have hcr : t.reverse.toFinset.card = 3 := by simpa
  obtain ⟨s,y,hs,a,b,c,hab,hac,hbc,shape⟩ := splitShape (Reversal.good_reverse ht) hcr
  have ht' : t = y.reverse ++ s.reverse := by simpa using congrArg List.reverse hs
  have hne : z ∉ s := by
    rw [ht'] at hz
    exact fun hmem => hz (List.mem_append_right _ (List.mem_reverse.mpr hmem))
  rw [he, ht']
  rcases shape with rfl | rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
    have hr : ResetShape [b,a,z] :=
      ⟨b,a,z,hab.symm,Ne.symm hne.2.1,Ne.symm hne.1,Or.inl rfl⟩
    have heq : p ++ (y.reverse ++ [a,b,c].reverse) ++ [z] =
        (p ++ y.reverse) ++ [c] ++ [b,a,z] := by simp [List.append_assoc]
    rw [heq, (ternary_after_outsider _ (o := c) (by simp [Ne.symm hbc, Ne.symm hac,
      Ne.symm hne.2.2]) hr.card).eq]
    exact hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
    have hr : ResetShape [a,b,a,z] :=
      ⟨a,b,z,hab,Ne.symm hne.1,Ne.symm hne.2.1,Or.inr rfl⟩
    have heq : p ++ (y.reverse ++ [a,b,a,c].reverse) ++ [z] =
        (p ++ y.reverse) ++ [c] ++ [a,b,a,z] := by simp [List.append_assoc]
    rw [heq, (ternary_after_outsider _ (o := c) (by simp [Ne.symm hbc, Ne.symm hac,
      Ne.symm hne.2.2.2]) hr.card).eq]
    exact hr

/-- Known equalities for the mask enumeration, computed from the window alone. -/
def known {p : ℕ} (r : Fin p → ℕ) (i j : ℕ) : Prop :=
  ∃ (hi : i < p) (hj : j < p), r ⟨i,hi⟩ = r ⟨j,hj⟩ ∧ r ⟨i,hi⟩ < 3

theorem known_sound (p : ℕ) (w : List α) (i j : ℕ) :
    known (window p w) i j → Mask.Same w i j := by
  rintro ⟨_,_,h,hl⟩
  exact same h hl

/-- Short reset shapes read in the stored order are 012 and 0121. -/
theorem reset_codes (hs : s <:+ w) (hr : ResetShape s) :
    s.reverse.map (rank w) = if s.length = 3 then [0,1,2] else [0,1,2,1] := by
  obtain ⟨p,rfl⟩ := hs
  obtain ⟨a,b,c,ab,ac,bc,rfl | rfl⟩ := hr
  · simp [rank,newer,ab,ac,bc, Ne.symm ab, Ne.symm ac, Ne.symm bc]
  · simp [rank,newer,ab,ac,bc, Ne.symm ab, Ne.symm ac, Ne.symm bc]

/-- Recover the actual palette symbols from their codes. This is used only to
relate the abstract window to the semantic history, never to split outsiders. -/
noncomputable def decode (w : List α) (r : ℕ) : Option α :=
  if h : ∃ x, rank w x = r ∧ r < 3 then some h.choose else none

theorem decode_rank (w : List α) (x : α) :
    decode w (rank w x) = if x ∈ ternarySuffix w then some x else none := by
  unfold decode
  split
  · rename_i h
    have he := h.choose_spec
    rw [if_pos (rank_lt_iff.mp he.2)]
    exact congrArg some (rank_inj he.2 he.1.symm).symm
  · rename_i h
    rw [if_neg (fun hm => h ⟨x,rfl,rank_lt_iff.mpr hm⟩)]

/-- The stored window suffices for the visible part of the first-price scan.
The reset word and the nearest outsider are skipped. -/
theorem visible_history (hs : ternarySuffix w = s) (l : List α) (o : α)
    (he : w = l ++ [o] ++ s) (k : ℕ) :
    (FirstPrice.history s w).take k =
      (List.range (min k l.length)).map (fun j => decode w (code w (s.length + 1 + j))) := by
  have htake : w.take (w.length - (s.length + 1)) = l := by
    rw [he, List.append_assoc, List.length_append]
    simp
  rw [FirstPrice.history, htake, FirstPrice.encode]
  apply List.ext_getElem
  · simp
  intro j hj hj'
  have hjl : j < l.reverse.length := by
    simp at hj
    simpa using hj.2
  have hread : w.reverse[s.length + 1 + j]? = some l.reverse[j] := by
    have hrev := congrArg List.reverse he
    rw [List.reverse_append, List.reverse_append, ← List.append_assoc] at hrev
    rw [hrev, List.getElem?_append_right (by simp)]
    simpa using List.getElem?_eq_getElem hjl
  simp only [List.getElem_take, List.getElem_map, List.getElem_range]
  rw [code_of_get hread, decode_rank, hs]

end SquareFreeLists.Ranks

namespace SquareFreeLists.Certificate
open Finset SquareFreeLists.Pure
open scoped Classical
open OMA.S_square_free_words_from_three_letter_lists

variable {α ι : Type} [DecidableEq ι]

/-- The proof uses only three kinds of inputs: the ternary scale and caps,
the reset price table, and the integer mixed-state graph. -/
structure Data (α ι : Type) where
  scales : Scaling.Scales
  beta : ℝ
  beta_gt : 1 < beta
  growth : ∀ j, beta * scales.W j ≤ scales.W (j+1)
  M : List α → ℝ
  Mnonneg : ∀ s, 0 ≤ M s
  prices : ∀ s : List α, ResetShape s →
    ResetPrices beta 13 rate13 (netCap scales.W value (fun z _ => M z)) s
  table : Scaling.Tables ι
  state : List α → ι

variable (D : Data α ι)

noncomputable def H (u : List α) (j : ℕ) : ℝ :=
  if IsPure 13 u then exactValue u j
  else Scaling.potential D.scales D.table j (D.state u)

noncomputable def first (v : List α) (j : ℕ) : ℝ :=
  if h : FreshEdge v ∧ 14 ≤ j ∧ ResetShape (ternarySuffix v) then
    max (D.scales.W j * (D.prices _ h.2.2).value v) 0
  else 0

/-- Denominated in real counts. This definition applies to a first error too. -/
noncomputable def bill (v : List α) (j : ℕ) : ℝ :=
  first D v j + echoBudget (v.length+j) 13 D.scales.W rate13 v

omit [DecidableEq ι] in
theorem free {v : List α} (hv : ¬ FreshEdge v) (j : ℕ) : bill D v j = 0 := by
  simp [bill,first,echoBudget,hv]

omit [DecidableEq ι] in
theorem echo_le (v : List α) (n : ℕ) :
    echoBudget n 13 D.scales.W rate13 v ≤ bill D v (n-v.length) := by
  have hn : 0 ≤ first D v (n-v.length) := by
    unfold first
    split
    · exact le_max_right _ _
    · exact le_rfl
  unfold bill
  have he : v.length + (n-v.length) - v.length = n-v.length := by omega
  unfold echoBudget
  rw [he]
  exact le_add_of_nonneg_left hn

omit [DecidableEq ι] in
theorem both_le (v : List α) (n : ℕ) (hf : FreshEdge v)
    (hl : 13+1 ≤ n-v.length) (hs : ResetShape (ternarySuffix v)) :
    D.scales.W (n-v.length) * (D.prices _ hs).value v +
      echoBudget n 13 D.scales.W rate13 v ≤ bill D v (n-v.length) := by
  have e : v.length+(n-v.length) = n := by omega
  rw [bill,first,dif_pos ⟨hf,hl,hs⟩,e]
  exact add_le_add (le_max_left _ _) le_rfl

/-- The checked row can use abstract actions. The only information needed about
the offered alphabet is that different actual letters give admissible pairs. -/
structure Row (u : List α) (j : ℕ) where
  last : α
  Action : Type
  code : α → Action
  allowed : Action → Action → Prop
  credits : Action → ℕ
  pairs : ∀ a, a ≠ last → ∀ b, b ≠ last → a ≠ b → allowed (code a) (code b)
  bound : ∀ a b, allowed a b →
    D.table.best (min j D.scales.cut) (Scaling.entry D.scales D.table j) (D.state u) ≤
    credits a + credits b
  sound : ∀ a, a ≠ last → passes 13 (u ++ [a]) →
    (credits (code a) : ℝ) * Scaling.unit D.scales j ≤
      max (H D (u ++ [a]) j - bill D (u ++ [a]) j) 0
  reject : ∀ a, a ≠ last → ¬ passes 13 (u ++ [a]) → credits (code a) = 0

/-- The numerical reference, fee and transition obligations. The cap tests are
only needed at passing children, so the table need not represent malformed words. -/
structure Checks : Prop where
  verified : Scaling.Verified D.scales D.table
  initial : ∀ j, Reversal.F ([0,1,0] : List Reversal.Letter) j ≤
    Reversal.F ([0,1,2] : List Reversal.Letter) j
  seed : ∀ u : List α, IsPure 13 u → Good u → ∀ a, FreshEdge (u ++ [a]) →
    ∀ z ∈ ternarySuffix u, ∀ j, value (retained 13 u ++ [z]) j ≤
      max (H D (u ++ [a]) j - bill D (u ++ [a]) j) 0
  mixed : ∀ u : List α, ¬ IsPure 13 u → Good u → ∀ j, Nonempty (Row D u j)
  cap : ∀ u : List α, Good u → ∀ a, passes 13 (u ++ [a]) → ∀ j,
    H D (u ++ [a]) j ≤ D.M (ternarySuffix (u ++ [a])) * D.scales.W j
  short : ∀ u : List α, Good u → ∀ a, passes 13 (u ++ [a]) → ∀ j, j < 13 →
    H D (u ++ [a]) j ≤ exactValue (u ++ [a]) j

theorem step (c : Checks D) (u : List α) (hu : Good u)
    (B : Finset α) (hB : B.card = 3) (j : ℕ) :
    H D u (j+1) ≤ ∑ a ∈ B, if passes 13 (u ++ [a]) then
      max (H D (u ++ [a]) j - bill D (u ++ [a]) j) 0 else 0 := by
  by_cases hp : IsPure 13 u
  · let G (w : List α) := if w = u then H D u (j+1) else H D w j
    have hne (a : α) : u ++ [a] ≠ u := by
      intro e
      simpa using congrArg List.length e
    have hg (a : α) : G (u ++ [a]) = H D (u ++ [a]) j := if_neg (hne a)
    have e := Pure.local_bound (H := G) (fee := fun v => bill D v j)
      hp hu hB (by simp [G,H,hp])
      (fun a _ _ h => by rw [hg,H,if_pos h]) (fun _ _ h => free D h _)
      (fun a _ h z hz => by rw [hg]; exact c.seed u hp hu a h z hz j) (c.initial j)
    simp only [hg] at e
    rwa [show G u = H D u (j+1) from if_pos rfl] at e
  obtain ⟨r⟩ := c.mixed u hp hu j
  rw [H,if_neg hp]
  exact Scaling.mixed_list D.scales D.table c.verified j (D.state u) B hB r.last
    r.code r.allowed r.credits (fun a => passes 13 (u ++ [a]))
    (fun a => H D (u ++ [a]) j) (fun a => bill D (u ++ [a]) j)
    (fun a _ ha b _ hb => r.pairs a ha b hb) r.bound
    (fun a _ => r.sound a) (fun a _ => r.reject a)


theorem list_comparison (c : Checks D) (L : List (Finset α)) (hL : ∀ B ∈ L, B.card = 3) :
    ternary L.length ≤ count L := by
  let V (u : List α) := H D u (L.length-u.length)
  let f (u : List α) := bill D u (L.length-u.length)
  have hw (j : ℕ) : 0 ≤ D.scales.W j := (D.scales.hW _).le
  refine comparison_from_prices L V f D.beta_gt hw D.growth rate13_nonneg D.prices
    ?_ ?_ ?_ ?_ (fun v _ => echo_le D v _) (fun v _ => both_le D v _)
  · have hp : IsPure 13 ([] : List α) := Or.inl (by simp)
    simp only [V,H,if_pos hp,List.length_nil,Nat.sub_zero,root_value,le_refl]
  · intro u hu hg
    rw [show V u = H D u 0 by simp [V,length_of_mem_words hu],H]
    split
    · exact (leaf_value hg).le
    · exact (Scaling.potential_zero D.scales D.table c.verified _).le
  · intro P B R e u hu hg
    have hb := hL B (by rw [e]; simp)
    have hl : L.length-u.length = R.length+1 := by
      rw [e,length_of_mem_words hu,List.length_append,List.length_cons]; omega
    have ha (a : α) : L.length-(u ++ [a]).length = R.length := by
      simp only [List.length_append,List.length_cons,List.length_nil]; omega
    simp only [V,f,hl,ha]
    exact step D c u hg B hb _
  · refine net_cap L V f value (fun s _ => D.M s) D.scales.hW value_nonneg
      (fun s _ => D.Mnonneg s) rate13_nonneg rate13_long ?_ ?_ (fun v _ => echo_le D v _)
    · intro b hb
      obtain ⟨hk,_,_,_,_,u,a,_,_,hg,_,rfl⟩ := mem_firstErrors.mp hb
      exact c.cap u hg a hk _
    · intro b hb hj
      obtain ⟨hk,_,_,_,_,u,a,_,_,hg,_,rfl⟩ := mem_firstErrors.mp hb
      exact c.short u hg a hk _ hj

/-- The official target, conditional on the reference and mixed table checks. -/
theorem comparison (certified : ∀ α : Type, ∃ D : Data α ι, Checks D) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (α : Type) (L : Fin n → Finset α),
      (∀ i, (L i).card = 3) → ternaryCount n ≤ listCount L := by
  apply comparison_of_lists
  intro α L hL
  obtain ⟨d,c⟩ := certified α
  exact list_comparison d c L hL

end SquareFreeLists.Certificate

namespace SquareFreeLists.PriceCode
open FirstPrice Ranks
open scoped Classical

variable {α : Type} {v s : List α} {β : ℝ} {ρ : ℕ → ℝ} {M : List α → ℕ → ℝ}

abbrev Table := ℕ → ℕ → List ℕ → ℕ

/-- Convert recency rank to first-occurrence order on 012 and 0102. -/
def symbol (c x : ℕ) : ℕ :=
  if c = 3 then 2 - x else if x = 0 then 2 else x - 1

noncomputable def label (s : List α) (x : α) : ℕ := symbol s.length (rank s x)

def shape (w : Fin 13 → ℕ) : ℕ :=
  if w 2 = 0 then 0 else if w 3 = 3 then 3 else if w 4 = 3 ∧ w 3 = 1 then 4 else 0

def visible (c n : ℕ) (w : Fin 13 → ℕ) : List (Option ℕ) :=
  (List.range (n - (c+1))).map fun j =>
    if h : c+1+j < 13 then
      let x := w ⟨c+1+j,h⟩
      if x = 3 then none else some (symbol c x)
    else none

/-- The stored integer rows already include the discount for the absolute offset. -/
def scanNat (d last : ℕ → List ℕ → ℕ) (a : ℕ) (Y : List ℕ) :
    List (Option ℕ) → ℕ
  | [] => last a Y
  | none :: xs => d a Y + scanNat d last (a + (Y.length+1)) [] xs
  | some z :: xs => scanNat d last a (z :: Y) xs

def tag (D R : Table) (n : ℕ) (w : Fin 13 → ℕ) : ℕ :=
  let c := shape w
  if c = 0 then 0 else
    scanNat (D c) (if n = 13 then R c else D c) c [] (visible c n w)

theorem label_shape (hs : ResetShape s) :
    s.map (label s) = if s.length = 3 then [0,1,2] else [0,1,0,2] := by
  have h := reset_codes (List.suffix_refl s) hs
  have e := congrArg (fun l : List ℕ => l.reverse.map (symbol s.length)) h
  simp only [List.map_reverse,List.reverse_reverse,List.map_map] at e
  change s.map (symbol s.length ∘ rank s) = _
  rw [e]
  rcases hs.size with h | h <;> rw [h] <;> rfl

theorem rank_suffix (hs : s <:+ v) {x : α} (hx : x ∈ s) : rank v x = rank s x := by
  obtain ⟨p,rfl⟩ := hs
  rw [rank,rank,if_pos (List.mem_append_right _ hx),if_pos hx]
  obtain ⟨l,r,rfl,hr⟩ := lastSplit hx
  rw [← List.append_assoc, ← List.append_assoc, newer_of_split _ hr,newer_of_split _ hr]

private theorem read_reset (hs : s <:+ v) (i : ℕ) (hi : i < s.length) :
    (s.reverse.map (rank v))[i]? = some (code v i) := by
  obtain ⟨p,hp⟩ := hs
  have h : i < s.reverse.length := by simpa
  have e : v.reverse[i]? = some s.reverse[i] := by
    rw [← hp,List.reverse_append,List.getElem?_append_left h,List.getElem?_eq_getElem h]
  rw [code_of_get e, List.getElem?_map, List.getElem?_eq_getElem h]
  rfl

theorem shape_eq (he : ternarySuffix v = s) (hs : ResetShape s) :
    shape (window 13 v) = s.length := by
  have ht : s <:+ v := he ▸ (ternarySuffix_spec v).suffix
  have h2 := read_reset ht 2 (by have := hs.size; omega)
  have hb := boundary v
  rw [he] at hb
  rw [reset_codes ht hs] at h2
  change (if code v 2 = 0 then 0 else if code v 3 = 3 then 3 else
    if code v 4 = 3 ∧ code v 3 = 1 then 4 else 0) = s.length
  rcases hs.size with h | h
  · rw [h] at h2 hb ⊢
    have h' : 2 = code v 2 := Option.some.inj h2
    simp [← h',hb]
  · have h3 := read_reset ht 3 (by omega)
    rw [reset_codes ht hs] at h3
    rw [h] at h2 h3 hb ⊢
    have h' : 2 = code v 2 := Option.some.inj h2
    have h'' : 1 = code v 3 := Option.some.inj h3
    simp [← h',← h'',hb]

private theorem split_fresh (hf : FreshEdge v) (he : ternarySuffix v = s) :
    ∃ l o, v = l ++ [o] ++ s := by
  obtain ⟨p,hp⟩ := (ternarySuffix_spec v).suffix
  rw [he] at hp
  cases p using List.reverseRecOn with
  | append_singleton l o => exact ⟨l,o,hp.symm⟩
  | nil =>
    have h : s = v := by simpa using hp
    have hsmall := (ternarySuffix_spec v).small
    rw [he,h] at hsmall
    obtain ⟨r,t,z,rfl,hc,hz⟩ := hf
    have hsub : insert z t.toFinset ⊆ (r ++ t ++ [z]).toFinset := by
      intro x hx
      simp at hx ⊢
      tauto
    have hh := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simpa using hz), hc] at hh
    omega

private theorem map_decode (he : ternarySuffix v = s) (j : ℕ) :
    Option.map (label s) (decode v (code v j)) =
      if code v j = 3 then none else some (symbol s.length (code v j)) := by
  cases h : v.reverse[j]? with
  | none =>
    have h3 : Ranks.code v j = 3 := by simp [Ranks.code,h]
    simp [h3, decode]
  | some x =>
    rw [code_of_get h,decode_rank, he]
    by_cases hx : x ∈ s
    · have h3 : rank v x < 3 := rank_lt_iff.mpr (he.symm ▸ hx)
      rw [if_pos hx,if_neg h3.ne,rank_suffix (he ▸ (ternarySuffix_spec v).suffix) hx]
      rfl
    · rw [if_neg hx,if_pos (rank_eq_three.mpr (by rwa [he]))]
      rfl

theorem visible_eq (he : ternarySuffix v = s) (l : List α) (o : α)
    (hv : v = l ++ [o] ++ s) :
    visible s.length (min 13 v.length) (window 13 v) =
      ((history s v).take (13 - (s.length+1))).map (Option.map (label s)) := by
  have hlen : v.length = l.length + 1 + s.length := by simp [hv]; omega
  rw [visible_history he l o hv, List.map_map,visible,
    show min 13 v.length - (s.length+1) = min (13-(s.length+1)) l.length by omega]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  simp only [dif_pos (show s.length+1+j < 13 by omega),window,Function.comp_apply,map_decode he]
  rfl

def legal (s Y : List α) : Prop := Good Y ∧ Y ⊆ s

private theorem encoded (l Y : List α) (hg : Good (l ++ Y)) (hy : Y ⊆ s) :
    Allowed (legal s) Y (encode s l) := by
  induction l using List.reverseRecOn generalizing Y with
  | nil => exact ⟨hg.right,hy⟩
  | append_singleton l z ih =>
    have e : encode s (l ++ [z]) = (if z ∈ s then some z else none) :: encode s l := by
      simp [encode]
    rw [e]
    by_cases hz : z ∈ s
    · rw [if_pos hz,Allowed]
      exact ih _ (by simpa using hg) (List.cons_subset.mpr ⟨hz,hy⟩)
    rw [if_neg hz,Allowed]
    exact ⟨⟨hg.right,hy⟩,ih [] (by simpa using hg.left.left) (List.nil_subset _)⟩

private theorem current {Y : List α} {xs : List (Option α)}
    (h : Allowed (legal s) Y xs) : legal s Y := by
  induction xs generalizing Y with
  | nil => exact h
  | cons x xs ih =>
    cases x with
    | none => exact h.1
    | some z =>
      obtain ⟨hg,hy⟩ := ih (Y := z :: Y) h
      exact ⟨Good.right (l := [z]) hg,(List.cons_subset.mp hy).2⟩

private theorem permitted {Y : List α} {xs : List (Option α)}
    (h : Allowed (legal s) Y xs) (k : ℕ) : Allowed (legal s) Y (xs.take k) := by
  induction k generalizing Y xs with
  | zero => exact current h
  | succ k ih =>
    cases xs with
    | nil => exact h
    | cons x xs =>
      cases x with
      | none => exact ⟨h.1,ih h.2⟩
      | some z => exact ih (Y := z :: Y) h

/-- Only discounted roundings of legal, visible blocks are needed. -/
def Covers (s : List α) (β : ℝ) (d : ℕ → List α → ℝ) (D : Table) : Prop :=
  ∀ a, s.length ≤ a → ∀ Y, Good Y → Y ⊆ s → a + 1 + Y.length ≤ 13 →
    β⁻¹ ^ a * d a Y ≤ (D s.length a (Y.map (label s)) : ℝ) / 1000000

private theorem scan_le {d t : ℕ → List α → ℝ} {D T : Table}
    (hd : Covers s β d D) (ht : Covers s β t T)
    {a : ℕ} {Y : List α} {xs : List (Option α)}
    (ha : s.length ≤ a) (hx : Allowed (legal s) Y xs)
    (hn : a + 1 + Y.length + xs.length ≤ 13) :
    scan β 13 d t a Y xs ≤
      (scanNat (D s.length) (T s.length) a (Y.map (label s))
        (xs.map (Option.map (label s))) : ℝ) / 1000000 := by
  induction xs generalizing a Y with
  | nil =>
    rw [scan,price,min_eq_right (by omega),List.map_nil,scanNat]
    exact ht _ ha _ hx.1 hx.2 (by omega)
  | cons x xs ih =>
    rw [List.length_cons] at hn
    cases x with
    | some z =>
      simp only [scan,List.map_cons,Option.map_some,scanNat]
      exact ih (Y := z :: Y) ha hx (by rw [List.length_cons]; omega)
    | none =>
      simp only [scan,List.map_cons,Option.map_none,scanNat,List.length_map,
        Nat.cast_add,add_div,price,min_eq_right (by omega : a ≤ 13)]
      exact add_le_add (hd _ ha _ hx.1.1 hx.1.2 (by omega))
        (ih (a := a+(Y.length+1)) (Y := []) (by omega) hx.2 (by simp; omega))

theorem value_le_tag (T : ResetPrices β 13 ρ M s) {D R : Table}
    (hd : Covers s β T.d D) (hr : Covers s β T.R R)
    (he : ternarySuffix v = s) (hs : ResetShape s) (hf : FreshEdge v)
    (hg : Good v.dropLast) :
    T.value v ≤ (tag D R (min 13 v.length) (window 13 v) : ℝ) / 1000000 := by
  obtain ⟨l,o,hv⟩ := split_fresh hf he
  have hslen := hs.size
  have hn : s ≠ [] := by intro h; simp [h] at hslen
  have hl : Good l := by
    rw [hv,List.dropLast_append_of_ne_nil hn] at hg
    exact hg.left.left
  have hh : history s v = encode s l := by
    have ht : v.take (v.length - (s.length+1)) = l := by
      rw [hv,List.append_assoc,List.length_append]
      simp
    rw [history,ht]
  have hlen : s.length + 1 + (history s v).length = v.length := by
    rw [hh,hv]
    simp only [encode,List.length_map,List.length_reverse,List.length_append,
      List.length_cons,List.length_nil]
    omega
  have hx : Allowed (legal s) [] ((history s v).take (13 - (s.length+1))) := by
    rw [hh]
    exact permitted (encoded l [] (by simpa using hl) (List.nil_subset _)) _
  have hb : s.length + 1 + ([] : List α).length +
      ((history s v).take (13 - (s.length+1))).length ≤ 13 := by
    rw [List.length_nil,List.length_take]; omega
  simp only [ResetPrices.value,stored,tag,shape_eq he hs,
    if_neg (show s.length ≠ 0 by omega),visible_eq he l o hv,hlen]
  by_cases h : v.length < 13
  · rw [if_pos h, if_neg (by omega : min 13 v.length ≠ 13)]
    exact scan_le hd hd le_rfl hx hb
  · rw [if_neg h, if_pos (by omega : min 13 v.length = 13)]
    exact scan_le hd hr le_rfl hx hb

end SquareFreeLists.PriceCode

namespace SquareFreeLists.Graph
open Finset LongError Ranks SquareFreeLists.Pure
open scoped Classical

/-- Three recent letters have separate ranks. Older occurrences retain only their
forced equalities from the overlaps. -/
structure State (p : ℕ) where
  n : ℕ
  win : Fin p → ℕ
  ov : Fin p → ℕ

variable {p : ℕ} {α : Type} {w : List α} {x : α}

noncomputable def read (p : ℕ) (w : List α) : State p :=
  ⟨min p w.length, window p w, (memory p w).2⟩

abbrev Action := ℕ × Finset ℕ

noncomputable def seen (p : ℕ) (w : List α) (x : α) : Action :=
  (rank w x, Mask.positions p w x)

noncomputable def positionsOf (win : Fin p → ℕ) (x : ℕ) : Finset ℕ :=
  Finset.filter (fun i => ∃ hi : i < p, win ⟨i,hi⟩ = x) (Finset.range p)

def Allowed (s : State p) (a : Action) : Prop :=
  ((a.1 = 1 ∨ a.1 = 2) ∧ a.2 = positionsOf s.win a.1) ∨
  (a.1 = 3 ∧ Mask.Eligible s.n (known s.win) s.ov a.2 ∧
    ∀ i ∈ a.2, ∃ hi : i < p, s.win ⟨i,hi⟩ = 3)

def Pair (s : State p) (a b : Action) : Prop :=
  Allowed s a ∧ Allowed s b ∧ Disjoint a.2 b.2

def go (s : State p) (a : Action) : State p :=
  ⟨min p (s.n + 1), Ranks.advance s.win a.1 a.2, Mask.update s.ov a.2⟩

theorem allowed {z : α} (p : ℕ) (hg : Good (w ++ [z])) (hx : x ≠ z) :
    Allowed (read p (w ++ [z])) (seen p (w ++ [z]) x) := by
  let u := w ++ [z]
  have hn : rank u x ≠ 0 := by
    intro h
    exact hx (rank_inj (by omega : rank u x < 3) (h.trans (rank_self w z).symm))
  by_cases he : rank u x < 3
  · left
    refine ⟨show rank u x = 1 ∨ rank u x = 2 by omega, ?_⟩
    change Mask.positions p u x = positionsOf (window p u) (rank u x)
    rw [old_mask _ he]
    apply Finset.ext
    intro i
    rw [positionsOf,Finset.mem_filter,Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1,Finset.mem_range.mp h.1,h.2⟩
    · rintro ⟨h,_,he⟩
      exact ⟨h,he⟩
  right
  have h3 : rank u x = 3 := by have := rank_le u x; omega
  refine ⟨h3,Mask.eligible hg _ (known_sound _ _) p x,?_⟩
  intro i hi
  obtain ⟨h,hi⟩ := Mask.mem_positions.mp hi
  exact ⟨h,(code_of_get hi).trans h3⟩

theorem go_read (p : ℕ) (hg : Good w) (x : α) :
    go (read p w) (seen p w x) = read p (w ++ [x]) := by
  simp only [go,read,seen,window_step,Mask.memory_update hg,List.length_append,
    List.length_cons,List.length_nil]
  congr 1
  omega

theorem palette (hu : ¬IsPure p w) : (ternarySuffix w).toFinset.card = 3 := by
  obtain ⟨l,h⟩ := (ternarySuffix_spec w).suffix
  have hs := (ternarySuffix_spec w).small
  cases l using List.reverseRecOn with
  | nil =>
    rw [List.nil_append] at h
    exfalso
    exact hu (Or.inl (h ▸ hs))
  | append_singleton l a =>
    by_contra hn
    have hc : (a :: ternarySuffix w).toFinset.card ≤ 3 := by
      rw [List.toFinset_cons]
      have := card_insert_le a (ternarySuffix w).toFinset
      omega
    have ht : a :: ternarySuffix w <:+ w := ⟨l,by simpa using h⟩
    have := (ternarySuffix_spec w).longest _ ht hc
    simp at this

theorem child_width (hp : 5 ≤ p) (hu : ¬IsPure p w) (hg : Good w) (x : α) :
    (ternarySuffix (w ++ [x])).length ≤ p := by
  by_cases hf : FreshEdge (w ++ [x])
  · have := (fresh_shape hg hf).size
    omega
  rw [suffix_snoc (nonfresh_iff.mp hf),List.length_append,List.length_singleton]
  have : ¬p ≤ (ternarySuffix w).length := fun h => hu (Or.inr h)
  omega

theorem accepted (hp : 5 ≤ p) (hu : ¬IsPure p w) (hg : Good w) (x : α) :
    passes p (w ++ [x]) ↔ Mask.Accepted (read p w).ov (seen p w x).2 :=
  Mask.passes_iff hg (child_width hp hu hg x)

theorem fresh (hu : ¬IsPure p w) (x : α) :
    FreshEdge (w ++ [x]) ↔ (seen p w x).1 = 3 := by
  rw [fresh_iff, and_iff_right (palette hu)]
  exact rank_eq_three.symm

/-- Number of visible letters before the first outsider or padding symbol. -/
noncomputable def depth (s : State p) : ℕ :=
  ((range p).filter fun i => ∀ j : Fin p, j.val ≤ i → s.win j < 3).card

theorem depth_read (p : ℕ) (w : List α) :
    depth (read p w) = min p (ternarySuffix w).length := by
  unfold depth
  suffices h : ((range p).filter fun i => ∀ j : Fin p, j.val ≤ i →
      (read p w).win j < 3) = range (min p (ternarySuffix w).length) by
    rw [h,card_range]
  ext i
  rw [mem_filter,mem_range,mem_range,lt_min_iff]
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨hi,?_⟩
    by_contra! hn
    have e : code w (ternarySuffix w).length < 3 := h ⟨_,lt_of_le_of_lt hn hi⟩ hn
    rw [boundary] at e
    omega
  rintro ⟨hi,he⟩
  exact ⟨hi,fun j hj => before_boundary (lt_of_le_of_lt hj he)⟩

theorem child_pure (hu : ¬IsPure p w) (x : α) :
    IsPure p (w ++ [x]) ↔ depth (read p (w ++ [x])) = p := by
  have hn : ¬(w ++ [x]).toFinset.card ≤ 3 := by
    intro h
    exact hu (Or.inl ((card_le_card (subset_finset (List.prefix_append w [x]).subset)).trans h))
  rw [IsPure,or_iff_right hn,depth_read,min_eq_left_iff]

theorem rank_suffix {s : List α} (hs : s <:+ w) (hx : x ∈ s) :
    rank w x = rank s x := by
  obtain ⟨b,rfl⟩ := hs
  rw [rank,rank,if_pos (List.mem_append_right b hx),if_pos hx]
  obtain ⟨l,t,rfl,h⟩ := lastSplit hx
  rw [← List.append_assoc b,← List.append_assoc b,newer_of_split _ h,newer_of_split _ h]

theorem window_suffix {s : List α} (hs : s <:+ w) (hc : min p w.length ≤ s.length) :
    window p w = window p s := by
  funext i
  by_cases hi : i.val < s.length
  · have hr : i.val < s.reverse.length := by simpa
    have hi' : w.reverse[i.val]? = s.reverse[i.val]? := by
      obtain ⟨l,rfl⟩ := hs
      rw [List.reverse_append,List.getElem?_append_left hr]
    simp only [window,Ranks.code,hi',List.getElem?_eq_getElem hr]
    exact rank_suffix hs (List.mem_reverse.mp (List.getElem_mem _))
  have h : w = s := (hs.eq_of_length_le (by omega)).symm
  rw [h]

theorem pure_absent (hp : IsPure p w) (hf : FreshEdge (w ++ [x])) :
    Mask.positions p w x = ∅ := by
  apply Mask.positions_absent
  intro hm
  let s := (w.reverse.take p).reverse
  have ht : s <:+ w := by
    have hh := congrArg List.reverse (List.take_append_drop p w.reverse)
    rw [List.reverse_append,List.reverse_reverse] at hh
    exact ⟨_,hh⟩
  have hl : s.length ≤ p := by simp [s]
  exact (fresh_iff.mp hf).2 ((hp.short ht hl).subset (List.mem_reverse.mpr hm))

/-- All older letters have disappeared from the window after a pure reset,
and all overlap lengths are zero. The initial graph therefore needs seeds
only for good histories of lengths three through twelve. -/
theorem seed_read (hp : IsPure p w) (hg : Good w) (hf : FreshEdge (w ++ [x])) :
    read p (w ++ [x]) = read p (retained p w ++ [x]) := by
  have hm : Mask.positions p (retained p w) x = ∅ := by
    apply Mask.positions_absent
    intro h
    exact (fresh_iff.mp hf).2 (hp.retained_suffix.subset
      (List.mem_reverse.mp (List.mem_of_mem_take h)))
  have hs := snoc_suffix (show retained p w <:+ w from List.drop_suffix _ _) x
  have hu : min p (w ++ [x]).length ≤ (retained p w ++ [x]).length := by
    simp only [retained,List.length_append,List.length_singleton,List.length_drop]
    omega
  have hn : min p (w ++ [x]).length = min p (retained p w ++ [x]).length := by
    have := hs.length_le
    omega
  have hr : Good (retained p w) := by
    obtain ⟨l,hl⟩ := show retained p w <:+ w from List.drop_suffix _ _
    exact Good.right (hl.symm ▸ hg : Good (l ++ retained p w))
  unfold read
  rw [hn,window_suffix hs hu,Mask.memory_update hg,Mask.memory_update hr,
    pure_absent hp hf,hm,Mask.empty_update,Mask.empty_update]

end SquareFreeLists.Graph
