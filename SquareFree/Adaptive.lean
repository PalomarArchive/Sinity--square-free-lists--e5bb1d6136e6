module

public import SquareFree.Core

@[expose] public section

/-!
# Choices that depend on the entire prefix

The list used at a vertex may be an arbitrary function of the path so far.
We embed the tree in a product of finite alphabets for the purpose of
indexing potential errors. At each vertex we sum only over the available
children. All charges are nonnegative, so bounding them on the larger
product is sufficient.
-/

namespace SquareFreeLists.Adaptive

open Finset FirstPrice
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

private theorem count_step (choices : List α → Finset α) (u : List α) (n : ℕ) :
    (countFrom choices u (n+1) : ℝ) =
      ∑ a ∈ choices u, (countFrom choices (u ++ [a]) n : ℝ) := by
  unfold countFrom
  rw [continuations, filter_biUnion, card_biUnion, Nat.cast_sum]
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

def levels (choices : List α → Finset α) (P : List (Finset α)) :
    ℕ → List (Finset α)
  | 0 => []
  | n+1 =>
    let A := (words P).biUnion choices
    A :: levels choices (P ++ [A]) n

private theorem level_length (choices : List α → Finset α) (P : List (Finset α)) (n : ℕ) :
    (levels choices P n).length = n := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih => simp [levels, ih]

private theorem at_level (choices : List α → Finset α) (P : List (Finset α)) (n : ℕ)
    (Q : List (Finset α)) (A : Finset α) (R : List (Finset α))
    (he : levels choices P n = Q ++ A :: R) :
    ∀ u ∈ words (P ++ Q), choices u ⊆ A := by
  induction n generalizing P Q with
  | zero => simpa [levels] using congrArg List.length he
  | succ n ih =>
    rw [levels] at he
    cases Q with
    | nil =>
      rw [List.append_nil]
      have hh : (words P).biUnion choices = A := (List.cons.inj he).1
      intro u hu a ha
      rw [← hh]
      exact mem_biUnion.mpr ⟨u,hu,ha⟩
    | cons B Q =>
      have h := List.cons.inj he
      have h' := ih (P ++ [(words P).biUnion choices]) Q h.2
      rw [h.1,List.append_assoc,List.singleton_append] at h'
      exact h'

def Covers (choices : List α → Finset α) (L : List (Finset α)) : Prop :=
  ∀ P A R, L = P ++ A :: R → ∀ u ∈ words P, choices u ⊆ A

variable (choices : List α → Finset α)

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

/-- A filtered tree bound with charges on incoming edges. The set B may
overcount the first errors. No positivity of H is needed. The maximum in
the step inequality prunes a child when its edge costs more than it earns.
The last edge of a first error pays its own fee before the proper prefixes
are charged. Only a valid child needs a budget for its descendants. -/
private theorem treeBound (L : List (Finset α)) (hcovers : Covers choices L) (H fee : List α → ℝ) (keep : List α → Prop)
    (B : Finset (List α)) (charge : List α → List α → ℝ)
    (step : ∀ P A R, L = P ++ A :: R → ∀ u ∈ words P, Good u →
      H u ≤ ∑ a ∈ choices u, if keep (u ++ [a]) then max (H (u ++ [a]) - fee (u ++ [a])) 0 else 0)
    (leaf : ∀ u ∈ words L, Good u → H u ≤ 1)
    (bad : ∀ b ∈ firstErrors L keep, b ∈ B ∧
      max (H b - fee b) 0 ≤ ∑ t ∈ properPrefixes b, charge b t)
    (hn : ∀ b ∈ B, ∀ t ∈ nonemptyPrefixes b, 0 ≤ charge b t)
    (paid : ∀ P A R, L = P ++ A :: R → ∀ u ∈ words P, Good u → ∀ a ∈ A, keep (u ++ [a]) →
      Good (u ++ [a]) → (∑ b ∈ B with u ++ [a] <+: b, charge b (u ++ [a])) ≤ fee (u ++ [a])) :
    H [] ≤ (countFrom choices [] L.length : ℝ) := by
  have bound (R P : List (Finset α)) (hL : L = P ++ R) (u : List α)
      (hu : u ∈ words P) (hg : Good u) :
      H u ≤ (countFrom choices u R.length : ℝ) + treeCredit B charge u u := by
    induction R generalizing P u with
    | nil =>
      rw [List.append_nil] at hL
      have hl : (countFrom choices u 0 : ℝ) = 1 := by
        simp [countFrom,continuations,filter_singleton,hg]
      change _ ≤ (countFrom choices u 0 : ℝ) + _
      rw [hl]
      exact (leaf u (hL.symm ▸ hu) hg).trans
        (le_add_of_nonneg_right (treeCredit_nn hn (List.prefix_refl u)))
    | cons A R ih =>
      apply (step P A R hL u hu hg).trans
      rw [List.length_cons,count_step]
      apply le_trans _ (add_le_add le_rfl (treeCredit_split hn u (choices u)))
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro a hf
      have ha := hcovers P A R hL u hu hf
      have hl : 0 ≤ (countFrom choices (u ++ [a]) R.length : ℝ) := Nat.cast_nonneg _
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
  simpa [treeCredit, nonemptyPrefixes] using h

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
private theorem treeBoundTwo (L : List (Finset α)) (hcovers : Covers choices L) (H fee : List α → ℝ) (keep : List α → Prop)
    (p q : List α → List α) (d e : List α → ℝ)
    (step : ∀ P A R, L = P ++ A :: R → ∀ u ∈ words P, Good u →
      H u ≤ ∑ a ∈ choices u, if keep (u ++ [a]) then max (H (u ++ [a]) - fee (u ++ [a])) 0 else 0)
    (leaf : ∀ u ∈ words L, Good u → H u ≤ 1)
    (assign : ∀ b ∈ firstErrors L keep, p b ∈ properPrefixes b ∧ q b ∈ properPrefixes b ∧
      0 ≤ d b ∧ 0 ≤ e b ∧ max (H b - fee b) 0 ≤ d b + e b)
    (paid : ∀ P A R, L = P ++ A :: R → ∀ u ∈ words P, Good u → ∀ a ∈ A, keep (u ++ [a]) →
      Good (u ++ [a]) →
      (∑ b ∈ firstErrors L keep with p b = u ++ [a], d b) +
      (∑ b ∈ firstErrors L keep with q b = u ++ [a], e b) ≤ fee (u ++ [a])) :
    H [] ≤ (countFrom choices [] L.length : ℝ) := by
  refine treeBound choices L hcovers H fee keep (firstErrors L keep)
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

/-- The entire echo part of the argument, leaving just the bounds at the first
edge and the finite state potential as separate obligations. -/
private theorem treeBoundEcho (L : List (Finset α)) (hcovers : Covers choices L) (H fee budget : List α → ℝ)
    (keep : List α → Prop) (t echo : List α → List α) (d : List α → ℝ)
    (q h m : List α → ℕ) {β : ℝ} (hβ : 1 < β)
    (nonneg : ∀ v, 0 ≤ budget v)
    (step : ∀ P A R, L = P ++ A :: R → ∀ u ∈ words P, Good u →
      H u ≤ ∑ a ∈ choices u, if keep (u ++ [a]) then max (H (u ++ [a]) - fee (u ++ [a])) 0 else 0)
    (leaf : ∀ u ∈ words L, Good u → H u ≤ 1)
    (assign : ∀ b ∈ firstErrors L keep, t b ∈ properPrefixes b ∧
      echo b ∈ properPrefixes b ∧ Echo (echo b) b (q b) (h b) ∧ m (echo b) ≤ q b ∧
      0 ≤ d b ∧ max (H b - fee b) 0 ≤ d b + echoPayment β budget m echo q h b)
    (paid : ∀ P A R, L = P ++ A :: R → ∀ u ∈ words P, Good u → ∀ a ∈ A, keep (u ++ [a]) →
      Good (u ++ [a]) →
      (∑ b ∈ firstErrors L keep with t b = u ++ [a], d b) +
        budget (u ++ [a]) ≤ fee (u ++ [a])) :
    H [] ≤ (countFrom choices [] L.length : ℝ) := by
  have hp : 0 < β := by linarith
  refine treeBoundTwo choices L hcovers H fee keep t echo d (echoPayment β budget m echo q h) step leaf ?_ ?_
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

variable {p : ℕ} {β : ℝ} {W ρ : ℕ → ℝ} {M : List α → ℕ → ℝ}

private theorem comparison_from_prices (L : List (Finset α)) (hcovers : Covers choices L)
    (H fee : List α → ℝ)
    (hβ : 1 < β) (hw : ∀ j, 0 ≤ W j) (grow : ∀ j, β * W j ≤ W (j+1))
    (hr : ∀ j, 0 ≤ ρ j)
    (prices : ∀ s : List α, ResetShape s → ResetPrices β p ρ M s)
    (start : (ternary L.length : ℝ) ≤ H [])
    (leaf : ∀ u ∈ words L, Good u → H u ≤ 1)
    (step : ∀ P A R, L = P ++ A :: R → ∀ u ∈ words P, Good u →
      H u ≤ ∑ a ∈ choices u, if passes p (u ++ [a]) then max (H (u ++ [a]) - fee (u ++ [a])) 0 else 0)
    (cap : ∀ b ∈ firstErrors L (passes p),
      max (H b - fee b) 0 ≤ M (ternarySuffix b) (L.length-b.length) * W (L.length-b.length))
    (second : ∀ v, Good v → echoBudget L.length p W ρ v ≤ fee v)
    (both : ∀ v, Good v → FreshEdge v → p+1 ≤ L.length-v.length →
      ∀ hs : ResetShape (ternarySuffix v),
       W (L.length-v.length) * (prices _ hs).value v +
         echoBudget L.length p W ρ v ≤ fee v) :
    ternary L.length ≤ countFrom choices [] L.length := by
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
  have result : H [] ≤ (countFrom choices [] L.length : ℝ) := by
    refine treeBoundEcho choices L hcovers H fee (echoBudget L.length p W ρ) (passes p)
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

open Certificate SquareFreeLists.Pure OMA.S_square_free_words_from_three_letter_lists
variable {ι : Type} [DecidableEq ι]

/-- The total number of good root-to-leaf words for an arbitrary rule. -/
theorem comparison (D : Certificate.Data α ι) (c : Checks D)
    (n : ℕ) (hchoices : ∀ u : List α, u.length < n → (choices u).card = 3) :
    ternaryCount n ≤ countFrom choices [] n := by
  let L := levels choices [] n
  have cover : Covers choices L := by
    intro P A R he
    exact at_level choices [] n P A R he
  have hn : L.length = n := level_length choices [] n
  rw [← ternary_eq_ternaryCount, ← hn]
  let V (u : List α) := H D u (L.length-u.length)
  let f (u : List α) := bill D u (L.length-u.length)
  have hw (j : ℕ) : 0 ≤ D.scales.W j := (D.scales.hW _).le
  refine comparison_from_prices choices L cover V f D.beta_gt hw D.growth rate13_nonneg D.prices
    ?_ ?_ ?_ ?_ (fun v _ => echo_le D v _) (fun v _ => both_le D v _)
  · have hp : IsPure 13 ([] : List α) := Or.inl (by simp)
    simp only [V,H,if_pos hp,List.length_nil,Nat.sub_zero,root_value,le_refl]
  · intro u hu hg
    rw [show V u = H D u 0 by simp [V,length_of_mem_words hu],H]
    split
    · exact (leaf_value hg).le
    · exact (Scaling.potential_zero D.scales D.table c.verified _).le
  · intro P B R e u hu hg
    have hb := hchoices u (by rw [← hn,e,length_of_mem_words hu,List.length_append,List.length_cons]; omega)
    have hl : L.length-u.length = R.length+1 := by
      rw [e,length_of_mem_words hu,List.length_append,List.length_cons]; omega
    have ha (a : α) : L.length-(u ++ [a]).length = R.length := by
      simp only [List.length_append,List.length_cons,List.length_nil]; omega
    simp only [V,f,hl,ha]
    exact step D c u hg (choices u) hb _
  · refine net_cap L V f value (fun s _ => D.M s) D.scales.hW value_nonneg
      (fun s _ => D.Mnonneg s) rate13_nonneg rate13_long ?_ ?_ (fun v _ => echo_le D v _)
    · intro b hb
      obtain ⟨hk,_,_,_,_,u,a,_,_,hg,_,rfl⟩ := mem_firstErrors.mp hb
      exact c.cap u hg a hk _
    · intro b hb hj
      obtain ⟨hk,_,_,_,_,u,a,_,_,hg,_,rfl⟩ := mem_firstErrors.mp hb
      exact c.short u hg a hk _ hj

end
end SquareFreeLists.Adaptive
