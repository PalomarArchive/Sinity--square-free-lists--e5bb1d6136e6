module

public import SquareFree.Final
public import SquareFree.QueryBatchAll
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Reducing list comparison to the first departure from a ternary alphabet

Name each letter already seen by a different ternary digit. As long as the
map extends, recurse on a longer history. The only genuinely new boundary
is the first appearance of a fourth letter. At a node with two letters,
using the spare digit may have to replace a return to the first letter.
This leaves one comparison in the ordinary ternary language.

The fresh-letter comparison and induction by matching available letters
were proposed by @BeiningWu on the problem desk on 19 December 2026.
The stronger suffix comparison discussed there is not assumed here.
-/

namespace OMA.R_square_free_words_from_three_letter_lists_R2
open OMA.S_square_free_words_from_three_letter_lists Finset
open scoped Classical

/-- The two possible initial triples on a fixed alphabet. -/
def H1 : Prop :=
  ∀ k : ℕ,
    let good := fun w : List (Fin 3) => ∀ x u y : List (Fin 3), u ≠ [] → w ≠ x ++ u ++ u ++ y
    let F := fun t : List (Fin 3) =>
      (Finset.univ.filter (fun f : Fin k → Fin 3 => good (t ++ List.ofFn f))).card
    F [0,1,0] ≤ F [0,1,2]

/-- Rooted comparison at the first fourth letter. A fixed history t
uses exactly the three letters named by e. After the new letter d, count
continuations on arbitrary lists. This count dominates the number of
ternary continuations after any single old digit c. -/
def H2 : Prop :=
  ∀ (α : Type) (t : List α) (e : α → Fin 3) (d : α),
    (∀ a ∈ t, ∀ b ∈ t, e a = e b → a = b) →
    (∀ i : Fin 3, i ∈ t.map e) → d ∉ t →
    ∀ (c : Fin 3) (k : ℕ) (L : Fin k → Finset α), (∀ i, (L i).card = 3) →
      let good := fun {β : Type} (w : List β) => ∀ x u y : List β, u ≠ [] → w ≠ x ++ u ++ u ++ y
      (Finset.univ.filter (fun f : Fin k → Fin 3 =>
        good (t.map e ++ [c] ++ List.ofFn f))).card ≤
      (Finset.univ.filter (fun f : (i : Fin k) → ↥(L i) =>
        good (t ++ [d] ++ List.ofFn (fun i => (f i).val)))).card

variable {α : Type} {n : ℕ}

/-- Partition continuations by their first letter, including the empty tail. -/
private theorem sumBranches (L : Fin (n+1) → Finset α) (P : List α → Prop) :
    (univ.filter (fun f : (i : Fin (n+1)) → ↥(L i) =>
      P (List.ofFn (fun i => (f i).val)))).card =
      ∑ a ∈ L 0, (univ.filter (fun f : (i : Fin n) → ↥(L i.succ) =>
        P (a :: List.ofFn (fun i => (f i).val)))).card := by
  let tail (a : α) := univ.filter fun f : (i : Fin n) → ↥(L i.succ) =>
    P (a :: List.ofFn (fun i => (f i).val))
  let T (a : ↥(L 0)) := (tail a.val).image
    (fun g => Fin.cons (α := fun i => ↥(L i)) a g)
  have e : (univ.filter (fun f : (i : Fin (n+1)) → ↥(L i) =>
      P (List.ofFn (fun i => (f i).val)))) = (L 0).attach.biUnion T := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_attach, T, mem_image, tail]
    constructor
    · intro h
      refine ⟨f 0, fun i => f i.succ, ?_, ?_⟩
      · rwa [List.ofFn_succ] at h
      · funext i
        cases i using Fin.cases <;> simp
    · rintro ⟨a,g,h,rfl⟩
      simpa [List.ofFn_succ] using h
  rw [e, card_biUnion]
  · refine Eq.trans ?_ (sum_attach (L 0) (fun a => (tail a).card))
    refine sum_congr rfl (fun a _ => card_image_of_injective _ ?_)
    intro g h he
    funext i
    simpa using congrFun he i.succ
  · intro a _ b _ h
    apply disjoint_left.mpr
    intro f hf hg
    obtain ⟨x,_,rfl⟩ := mem_image.mp hf
    obtain ⟨y,_,he⟩ := mem_image.mp hg
    exact h (by simpa using (congrFun he 0).symm)

/-- Replacing a partial injection on the available set by a bound on its
complement avoids choosing a bijection separately for each vertex. -/
private theorem cover {B C : Finset α} {e : α → Fin 3} (hB : B.card = 3) (hC : C ⊆ B)
    (he : Set.InjOn e (C : Set α)) (R : Fin 3 → ℕ) (V : α → ℕ)
    (hit : ∀ a ∈ C, R (e a) ≤ V a)
    (miss : ∀ a ∈ B, a ∉ C → ∀ x, R x ≤ V a) :
    ∑ x, R x ≤ ∑ a ∈ B, V a := by
  have hi : C.image e ⊆ univ := subset_univ _
  have hc : (univ \ C.image e).card = (B \ C).card := by
    rw [card_sdiff_of_subset hi,card_sdiff_of_subset hC,card_image_of_injOn he,hB]
    simp
  rw [← sum_sdiff hi,← sum_sdiff hC,sum_image he]
  refine add_le_add ?_ (sum_le_sum hit)
  obtain ⟨m,_,hm⟩ := exists_max_image univ R univ_nonempty
  calc
    _ ≤ ∑ _x ∈ univ \ C.image e, R m := sum_le_sum (fun x _ => hm x (mem_univ _))
    _ = ∑ _a ∈ B \ C, R m := by rw [sum_const,sum_const,hc]
    _ ≤ _ := sum_le_sum (fun a ha => miss a (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2 m)

theorem good_ofFn_iff (w : Fin n → α) :
    (∀ x u y : List α, u ≠ [] → List.ofFn w ≠ x ++ u ++ u ++ y) ↔ SquareFree w := by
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

private theorem short_binary {t : List (Fin 3)} {c : Fin 3}
    (hg : ∀ x u y : List (Fin 3), u ≠ [] → t ≠ x ++ u ++ u ++ y)
    (hc : c ∉ t) : t.length ≤ 3 := by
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

private theorem new_digit (F : List (Fin 3) → ℕ)
    (bad : ∀ t, ¬ (∀ x u y : List (Fin 3), u ≠ [] → t ≠ x ++ u ++ u ++ y) → F t = 0)
    (rename : ∀ (π : Equiv.Perm (Fin 3)) t, F (t.map π) = F t)
    (h₀ : F [0,1,0] ≤ F [0,1,2])
    {t : List (Fin 3)} {c : Fin 3} (hc : c ∉ t) (x : Fin 3) :
    F (t ++ [x]) ≤ F (t ++ [c]) := by
  have compare_pair {x y c : Fin 3} (hxy : x ≠ y) (hcx : c ≠ x) (hcy : c ≠ y) :
      F [x,y,x] ≤ F [x,y,c] := by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 x
    let π : Equiv.Perm (Fin 3) := σ.trans (Equiv.swap (σ 1) y)
    have hs : σ 0 = x := Equiv.swap_apply_left _ _
    have h₁ : π 1 = y := Equiv.swap_apply_left _ _
    have h₀' : π 0 = x :=
      (Equiv.swap_apply_of_ne_of_ne (σ.injective.ne (by decide : (0 : Fin 3) ≠ 1))
        (hs.trans_ne hxy)).trans hs
    have three : ∀ x y c z : Fin 3, x ≠ y → c ≠ x → c ≠ y → z ≠ x → z ≠ y → z = c := by decide
    have h₂ := three x y c (π 2) hxy hcx hcy
      (by rw [← h₀']; exact π.injective.ne (by decide))
      (by rw [← h₁]; exact π.injective.ne (by decide))
    rw [← rename π [0,1,0],← rename π [0,1,2]] at h₀
    simpa [h₀',h₁,h₂] using h₀
  by_cases hx : x ∈ t
  · by_cases hg : ∀ r u y : List (Fin 3), u ≠ [] → t ++ [x] ≠ r ++ u ++ u ++ y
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
        · exact compare_pair hab hc.1 hc.2
        exact (hg [a] [x] [] (by simp) rfl).elim
      | _ :: _ :: _ :: _ => simp only [List.length_cons] at hl; omega
    rw [bad _ hg]
    exact Nat.zero_le _
  have hfix : t.map (Equiv.swap x c) = t := by
    have e : t.map (Equiv.swap x c) = t.map id := by
      apply List.map_inj_left.mpr
      intro y hy
      exact Equiv.swap_apply_of_ne_of_ne (fun e => hx (e ▸ hy)) (fun e => hc (e ▸ hy))
    simpa using e
  rw [← rename (Equiv.swap x c) (t ++ [x])]
  simp [hfix]

/-- A family of square-free continuations is invariant under relabelling. -/
private theorem renameCount (π : Equiv.Perm (Fin 3)) (t : List (Fin 3)) (k : ℕ) :
    let good := fun w : List (Fin 3) => ∀ x u y : List (Fin 3), u ≠ [] → w ≠ x ++ u ++ u ++ y
    let F := fun s : List (Fin 3) =>
      (univ.filter (fun f : Fin k → Fin 3 => good (s ++ List.ofFn f))).card
    F (t.map π) = F t := by
  intro good F
  have back {w : List (Fin 3)} (p : Equiv.Perm (Fin 3)) (h : good (w.map p)) : good w := by
    intro x u y hu e
    apply h (x.map p) (u.map p) (y.map p) (by simpa)
    rw [e]
    simp
  unfold F
  apply card_bij (fun f _ i => π.symm (f i))
  · intro f hf
    refine mem_filter.mpr ⟨mem_univ _, back π ?_⟩
    simpa [List.map_ofFn, Function.comp_def] using (mem_filter.mp hf).2
  · intro f _ g _ e
    exact funext fun i => π.symm.injective (congrFun e i)
  · intro f hf
    refine ⟨fun i => π (f i), mem_filter.mpr ⟨mem_univ _,back π.symm ?_⟩, ?_⟩
    · simpa [List.map_ofFn,Function.comp_def] using (mem_filter.mp hf).2
    · ext; simp

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → (∀ (n : ℕ), 1 ≤ n → ∀ (α : Type) (L : Fin n → Finset α),
      (∀ i, (L i).card = 3) → ternaryCount n ≤ listCount L) := by
  intro h₁ h₂ n _ α L hL
  let good := fun {β : Type} (w : List β) => ∀ x u y : List β, u ≠ [] → w ≠ x ++ u ++ u ++ y
  let F (t : List (Fin 3)) (k : ℕ) :=
    (univ.filter (fun f : Fin k → Fin 3 => good (t ++ List.ofFn f))).card
  let C {β : Type} (t : List β) {k : ℕ} (R : Fin k → Finset β) :=
    (univ.filter (fun f : (i : Fin k) → ↥(R i) =>
      good (t ++ List.ofFn (fun i => (f i).val)))).card
  have bad (k : ℕ) (t : List (Fin 3)) (h : ¬ good t) : F t k = 0 := by
    unfold F
    rw [card_eq_zero, filter_eq_empty_iff]
    intro f _ hf
    apply h
    intro x u y hu e
    exact hf x u (y ++ List.ofFn f) hu (by rw [e,List.append_assoc])
  have uniform (t : List (Fin 3)) (k : ℕ) :
      C t (fun _ : Fin k => univ) = F t k := by
    unfold F C
    apply card_bij (fun f _ i => (f i).val)
    · intro f hf
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩
    · intro f _ g _ e
      exact funext fun i => Subtype.ext (congrFun e i)
    · intro f hf
      exact ⟨fun i => ⟨f i,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩,rfl⟩
  have step {β : Type} (t : List β) {k : ℕ} (R : Fin (k+1) → Finset β) :
      C t R = ∑ a ∈ R 0, C (t ++ [a]) (fun i : Fin k => R i.succ) := by
    simpa only [C,List.append_assoc,List.singleton_append] using
      sumBranches R (fun s => good (t ++ s))
  have fstep (t : List (Fin 3)) (k : ℕ) :
      F t (k+1) = ∑ a, F (t ++ [a]) k := by
    simp only [← uniform]
    exact step t (fun _ => univ)
  -- Introduce a new digit only if the current naming permits it.
  have rooted (k : ℕ) (R : Fin k → Finset α) (hR : ∀ i, (R i).card = 3)
      (t : List α) (e : α → Fin 3) (he : ∀ a ∈ t, ∀ b ∈ t, e a = e b → a = b) :
      F (t.map e) k ≤ C t R := by
    induction k generalizing t e with
    | zero =>
      unfold F C
      apply card_le_card_of_injOn (fun _ i => Fin.elim0 i)
      · intro f hf
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hg : good (t.map e) := by simpa using (mem_filter.mp hf).2
        change good (t ++ List.ofFn (fun i : Fin 0 => (Fin.elim0 i : ↥(R i)).val))
        simp only [List.ofFn_zero,List.append_nil]
        intro x u y hu et
        exact hg (x.map e) (u.map e) (y.map e) (by simpa) (by rw [et]; simp)
      · intro f _ g _ _
        exact funext fun i => Fin.elim0 i
    | succ k ih =>
      let A := R 0 ∩ t.toFinset
      let S (i : Fin k) := R i.succ
      have hs (i : Fin k) : (S i).card = 3 := hR _
      have used {a : α} (ha : a ∈ A) : a ∈ t :=
        List.mem_toFinset.mp (mem_inter.mp ha).2
      have hi : Set.InjOn e (A : Set α) :=
        fun _ ha _ hb => he _ (used ha) _ (used hb)
      rw [fstep, step]
      refine cover (hR 0) (show A ⊆ R 0 from inter_subset_left) hi
        (fun c => F (t.map e ++ [c]) k) (fun a => C (t ++ [a]) S) ?_ ?_
      · intro a ha
        have sub : t ++ [a] ⊆ t := by
          intro x hx
          rcases List.mem_append.mp hx with h|h
          · exact h
          simpa [List.mem_singleton.mp h] using used ha
        have h := ih S hs (t ++ [a]) e (fun x hx y hy => he x (sub hx) y (sub hy))
        simpa only [List.map_append,List.map_cons,List.map_nil] using h
      · intro a ha hn c
        have fresh : a ∉ t := fun h => hn (mem_inter.mpr ⟨ha,List.mem_toFinset.mpr h⟩)
        by_cases all : ∀ i, i ∈ t.map e
        · exact h₂ α t e a he all fresh c k S hs
        push Not at all
        obtain ⟨b,hb⟩ := all
        let d (x : α) := if x = a then b else e x
        have same : t.map d = t.map e := by
          apply List.map_inj_left.mpr
          intro x hx
          exact ite_eq_right (show x ≠ a from fun eq => fresh (eq ▸ hx))
        have dis (x : α) (hx : x ∈ t) : e x ≠ b :=
          fun eq => hb (List.mem_map.mpr ⟨x,hx,eq⟩)
        have hd : ∀ x ∈ t ++ [a], ∀ y ∈ t ++ [a], d x = d y → x = y := by
          simp only [List.mem_append,List.mem_singleton]
          intro x hx y hy
          rcases hx with hx|hx <;> rcases hy with hy|hy
          · simpa [d,show x ≠ a from fun eq => fresh (eq ▸ hx),
              show y ≠ a from fun eq => fresh (eq ▸ hy)] using he x hx y hy
          · subst y
            simp [d,show x ≠ a from fun eq => fresh (eq ▸ hx),dis _ hx]
          · subst x
            simp [d,show y ≠ a from fun eq => fresh (eq ▸ hy),(dis _ hy).symm]
          · exact fun _ => hx.trans hy.symm
        have h := ih S hs (t ++ [a]) d hd
        have h₃ : d a = b := ite_eq_left rfl
        rw [List.map_append,same,List.map_singleton,h₃] at h
        exact (new_digit (fun s => F s k) (bad k) (fun π s => renameCount π s k)
          (h₁ k) hb c).trans h
  have h := rooted n L hL [] (fun _ => 0) (by simp)
  simpa only [F,C,good,List.map_nil,List.nil_append,good_ofFn_iff,ternaryCount,listCount] using h

end OMA.R_square_free_words_from_three_letter_lists_R2

namespace SquareFreeLists.Rooted
open Finset FirstPrice SquareFreeLists.Pure Certificate
open scoped Classical
variable {α : Type}

/-- The same charge estimate as in comparison_from_prices with an arbitrary
root value. The final substitution of the ternary count is omitted. -/
private theorem charged {p : ℕ} {β : ℝ} {W ρ : ℕ → ℝ}
    {M : List α → ℕ → ℝ} (L : List (Finset α))
    (H fee : List α → ℝ)
    (hβ : 1 < β) (hw : ∀ j, 0 ≤ W j) (grow : ∀ j, β * W j ≤ W (j+1))
    (hr : ∀ j, 0 ≤ ρ j)
    (prices : ∀ s : List α, ResetShape s → ResetPrices β p ρ M s)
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
    H [] ≤ (count L : ℝ) := by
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
      simp only [t,echo,q,h,pay,chosen,dite_eq_left ex]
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
  exact result

/-- The lists that allow only the word `t`. -/
def forced (t : List α) := t.map (fun a => ({a} : Finset α))

private theorem forced_words (t : List α) (L : List (Finset α)) :
    words (forced t ++ L) = (words L).image (fun w => t ++ w) := by
  induction t with
  | nil => simp [forced]
  | cons a t ih =>
    change ({a} : Finset α).biUnion (fun x =>
      (words (forced t ++ L)).image (List.cons x)) = _
    rw [singleton_biUnion,ih,image_image]
    rfl

/-- At each split either the history is still being read, the distinguished
fresh edge is next, or this is a genuine list of the continuation. -/
private theorem split_forced (t : List α) (d : α) (L P : List (Finset α))
    (A : Finset α) (R : List (Finset α)) (u : List α)
    (e : forced t ++ {d} :: L = P ++ A :: R) (hu : u ∈ words P) :
    (∃ a, A = {a} ∧ u ++ [a] <+: t) ∨
      (u = t ∧ A = {d}) ∨ (t.length < u.length ∧ A ∈ L) := by
  induction t generalizing P u with
  | nil =>
    cases P with
    | nil =>
      exact .inr (.inl ⟨mem_singleton.mp hu,(List.cons.inj e).1.symm⟩)
    | cons B P =>
      have len := length_of_mem_words hu
      exact .inr (.inr ⟨by simp [len], by rw [(List.cons.inj e).2]; simp⟩)
  | cons x t ih =>
    cases P with
    | nil =>
      obtain rfl : u = [] := mem_singleton.mp hu
      exact .inl ⟨x,(List.cons.inj e).1.symm,t,rfl⟩
    | cons B P =>
      change {x} :: (forced t ++ {d} :: L) = B :: (P ++ A :: R) at e
      obtain ⟨rfl,eqtail⟩ := List.cons.inj e
      change u ∈ ({x} : Finset α).biUnion
        (fun a => (words P).image (List.cons a)) at hu
      rw [singleton_biUnion] at hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      rcases ih P v eqtail hv with ⟨a,rfl,w,hw⟩|⟨rfl,rfl⟩|⟨hl,ha⟩
      · exact .inl ⟨a,rfl,w,congrArg (List.cons x) hw⟩
      · exact .inr (.inl ⟨rfl,rfl⟩)
      · exact .inr (.inr ⟨Nat.succ_lt_succ hl,ha⟩)

private theorem reference_count (s : List (Fin 3)) (k : ℕ) :
    (univ.filter (fun f : Fin k → Fin 3 => Good (s ++ List.ofFn f))).card =
      (Reversal.continuations s k).card := by
  apply card_bij fun f _ => List.ofFn f
  · intro f hf
    exact Reversal.mem_continuations.mpr ⟨List.length_ofFn,(mem_filter.mp hf).2⟩
  · intro f _ g _ h
    exact List.ofFn_injective h
  · intro w hw
    obtain ⟨len,hg⟩ := Reversal.mem_continuations.mp hw
    subst k
    refine ⟨w.get,mem_filter.mpr ⟨mem_univ _,?_⟩,List.ofFn_get w⟩
    rwa [List.ofFn_get]

private theorem actual_count (t : List α) {k : ℕ} (L : Fin k → Finset α) :
    (univ.filter (fun f : (i : Fin k) → ↥(L i) =>
      Good (t ++ List.ofFn (fun i => (f i).val)))).card =
      count (forced t ++ List.ofFn L) := by
  unfold count
  rw [forced_words]
  apply card_bij (fun f _ => t ++ List.ofFn (fun i => (f i).val))
  · intro f hf
    exact mem_filter.mpr ⟨mem_image.mpr ⟨_,(mem_words_ofFn_iff L _).mpr ⟨f,rfl⟩,rfl⟩,
      (mem_filter.mp hf).2⟩
  · intro f _ g _ e
    funext i
    exact Subtype.ext (congrFun (List.ofFn_injective (List.append_cancel_left e)) i)
  · intro w hw
    obtain ⟨hw,hg⟩ := mem_filter.mp hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨f,rfl⟩ := (mem_words_ofFn_iff L v).mp hv
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,hg⟩,rfl⟩

private theorem inside {t u : List α} {x : α}
    (ht : t.toFinset.card ≤ 3) (hg : Good t) (h : u ++ [x] <+: t) :
    Good (u ++ [x]) ∧ ¬ FreshEdge (u ++ [x]) ∧ passes 13 (u ++ [x]) := by
  have hs : (u ++ [x]).toFinset.card ≤ 3 := (card_le_card (show
      (u ++ [x]).toFinset ⊆ t.toFinset from
    fun _ hm => List.mem_toFinset.mpr (h.subset (List.mem_toFinset.mp hm)))).trans ht
  have hu : u.toFinset.card ≤ 3 := (card_le_card (show
      u.toFinset ⊆ (u ++ [x]).toFinset from fun a ha =>
    List.mem_toFinset.mpr (List.mem_append.mpr (.inl (List.mem_toFinset.mp ha))))).trans hs
  have good : Good (u ++ [x]) := by
    obtain ⟨v,hv⟩ := h
    intro r z y hz eq
    apply hg r z (y ++ v) hz
    rw [← hv,eq,List.append_assoc]
  have hp : IsPure 13 u := Or.inl hu
  rw [nonfresh_iff,hp.passes_iff,suffix_eq_self hu,suffix_eq_self hs]
  exact ⟨good,hs,good⟩

variable {ι : Type} [DecidableEq ι]

set_option maxHeartbeats 1500000 in
/-- A bound from the fresh child after charging its own edge is valid at
the root of a tree whose initial path is forced. -/
theorem first_departure (D : Certificate.Data α ι) (chk : Checks D)
    (t : List α) (ht : t.toFinset.card = 3) (hg : Good t)
    (d : α) (hd : d ∉ t) (z : α) (hz : z ∈ t)
    (L : List (Finset α)) (hL : ∀ A ∈ L, A.card = 3) :
    value (t ++ [z]) L.length ≤ (count (forced t ++ {d} :: L) : ℝ) := by
  let Q := forced t ++ {d} :: L
  let X := value (t ++ [z]) L.length
  let V (u : List α) := if u.length ≤ t.length ∧ Good u then X
    else H D u (Q.length-u.length)
  let f (u : List α) := bill D u (Q.length-u.length)
  have root : V [] = X := ite_eq_left ⟨by simp, by intro r s y h e; simp [h] at e⟩
  have hw (j : ℕ) : 0 ≤ D.scales.W j := (D.scales.hW _).le
  change X ≤ (count Q : ℝ)
  rw [← root]
  refine charged Q V f D.beta_gt hw D.growth rate13_nonneg D.prices
    ?_ ?_ ?_ (fun v _ => echo_le D v _) (fun v _ => both_le D v _)
  · intro u hu gu
    have hl : t.length < u.length := by
      rw [length_of_mem_words hu]
      simp [Q,forced]
    rw [show V u = H D u 0 by unfold V; rw [ite_eq_right (fun h => hl.not_ge h.1),length_of_mem_words hu,Nat.sub_self]]
    rw [H]
    split
    · exact (leaf_value gu).le
    · exact (Scaling.potential_zero D.scales D.table chk.verified _).le
  · intro P B R eq u hu gu
    have hlen (a : α) : Q.length-(u ++ [a]).length = R.length := by
      simp [eq,length_of_mem_words hu]; omega
    rcases split_forced t d L P B R u eq hu with ⟨a,rfl,h⟩|⟨ut,rfl⟩|⟨hl,hB⟩
    · obtain ⟨gn,nf,hp⟩ := inside ht.le hg h
      have hle : u.length ≤ t.length := by
        have := h.length_le
        simp only [List.length_append,List.length_singleton] at this
        omega
      rw [sum_singleton, ite_eq_left hp]
      have zf : f (u ++ [a]) = 0 := free D nf _
      rw [zf,sub_zero]
      change V u ≤ max (V (u ++ [a])) 0
      unfold V
      rw [ite_eq_left ⟨hle,gu⟩,ite_eq_left ⟨h.length_le,gn⟩]
      exact le_max_left _ _
    · subst u
      have hp : IsPure 13 t := Or.inl ht.le
      have hn : d ∉ ternarySuffix t := by simpa [suffix_eq_self ht.le]
      have hf : FreshEdge (t ++ [d]) :=
        fresh_iff.mpr ⟨by rwa [suffix_eq_self ht.le],hn⟩
      have hs : z ∈ ternarySuffix t := by simpa [suffix_eq_self ht.le]
      have qlen : Q.length-(t ++ [d]).length = L.length := by
        simp [Q,forced]; omega
      have htop : t.length < (t ++ [d]).length := by simp
      rw [sum_singleton,ite_eq_left (new_passes hp hg hn)]
      simp only [V,f,ite_eq_left (show t.length ≤ t.length ∧ Good t from ⟨le_rfl,hg⟩),
        ite_eq_right (show ¬((t ++ [d]).length ≤ t.length ∧ Good (t ++ [d])) from
          fun h => htop.not_ge h.1),qlen]
      have hsuf : retained 13 t <:+ t := List.drop_suffix _ _
      exact (value_suffix_le (snoc_suffix hsuf z) L.length).trans (chk.seed t hp hg d hf z hs _)
    · have hu' : Q.length-u.length = R.length+1 := by
        rw [eq,length_of_mem_words hu]
        simp
      have hleft : V u = H D u (R.length+1) := by simp [V,hl.not_ge,hu']
      have hright (a : α) : V (u ++ [a]) = H D (u ++ [a]) R.length := by
        have h : ¬ (u ++ [a]).length ≤ t.length := by simp; omega
        exact (ite_eq_right (fun h' => h h'.1)).trans (congrArg (H D (u ++ [a])) (hlen a))
      simp only [hleft, hright, f, hlen]
      exact step D chk u gu B (hL _ hB) _
  · refine net_cap Q V f value (fun s _ => D.M s) D.scales.hW value_nonneg
      (fun s _ => D.Mnonneg s) rate13_nonneg rate13_long ?_ ?_ (fun v _ => echo_le D v _)
    · intro b hb
      obtain ⟨hk,hbad,_,_,_,u,a,_,_,gu,_,rfl⟩ := mem_firstErrors.mp hb
      unfold V
      rw [ite_eq_right (fun h => hbad h.2)]
      exact chk.cap u gu a hk _
    · intro b hb hj
      obtain ⟨hk,hbad,_,_,_,u,a,_,_,gu,_,rfl⟩ := mem_firstErrors.mp hb
      unfold V
      rw [ite_eq_right (fun h => hbad h.2)]
      exact chk.short u gu a hk _ hj

/-- Specialization of the checked certificate to the proposed second
hypothesis. No appeal to the unrooted list comparison is needed. -/
theorem h2 : OMA.R_square_free_words_from_three_letter_lists_R2.H2 := by
  intro α t e d he hall hd c k L hL
  change (univ.filter (fun f : Fin k → Fin 3 =>
      Good (t.map e ++ [c] ++ List.ofFn f))).card ≤
    (univ.filter (fun f : (i : Fin k) → ↥(L i) =>
      Good (t ++ [d] ++ List.ofFn (fun i => (f i).val)))).card
  rw [reference_count,actual_count]
  have label : Label t e := he
  have ht : t.toFinset.card = 3 := by
    have img : t.toFinset.image e = univ := by
      ext i
      simp only [mem_image, List.mem_toFinset, mem_univ, iff_true]
      exact List.mem_map.mp (hall i)
    rw [← card_image_of_injOn label.injOn,img]
    simp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (hall c)
  have hs : t ++ [z] ⊆ t := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact h
    simpa [List.mem_singleton.mp h] using hz
  have hz' := label.restrict hs
  have h : value (t ++ [z]) (List.ofFn L).length ≤
      (count (forced t ++ {d} :: List.ofFn L) : ℝ) := by
    by_cases hg : Good t
    · apply first_departure (Actual.certificate α) (Actual.ready QueryBatch.all10 α)
        t ht hg d hd z hz
      intro A hA
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
      exact hL i
    · have hn : ¬ Good (t ++ [z]) := by
        intro hy
        apply hg
        intro x u y hu eq
        exact hy x u (y ++ [z]) hu (by rw [eq,List.append_assoc])
      rw [value_bad hn]
      exact Nat.cast_nonneg _
  have en : forced (t ++ [d]) ++ List.ofFn L = forced t ++ {d} :: List.ofFn L :=
    by simp [forced]
  rw [value_eq hz'.small hz',List.map_append,List.map_singleton,List.length_ofFn,
    ← en,Reversal.F] at h
  exact_mod_cast h


open OMA.R_square_free_words_from_three_letter_lists_R2
theorem h1 : H1 := by
  intro k
  change (univ.filter (fun f : Fin k → Fin 3 =>
      Good ([0,1,0] ++ List.ofFn f))).card ≤
    (univ.filter (fun f : Fin k → Fin 3 =>
      Good ([0,1,2] ++ List.ofFn f))).card
  rw [reference_count,reference_count]
  have h := Q18.reference_initial k
  unfold Reversal.F at h
  exact_mod_cast h

open OMA.S_square_free_words_from_three_letter_lists
theorem by_reduction : ∀ (n : ℕ), 1 ≤ n → ∀ (α : Type) (L : Fin n → Finset α),
      (∀ i, (L i).card = 3) → ternaryCount n ≤ listCount L :=
  OMA.R_square_free_words_from_three_letter_lists_R2.main h1 h2

end SquareFreeLists.Rooted

/-! ## Thue's theorem -/

namespace Thue

def tm (n : Nat) : Nat :=
  if n = 0 then 0
  else if n % 2 = 0 then tm (n / 2)
  else 1 - tm (n / 2)
termination_by n

theorem tm_le_one (n : Nat) : tm n ≤ 1 := by
  unfold tm
  split
  · omega
  · split
    · have := tm_le_one (n / 2)
      omega
    · omega
termination_by n

theorem tm_two_mul (k : Nat) : tm (2 * k) = tm k := by
  by_cases hk : k = 0
  · subst hk; rfl
  · conv => lhs; unfold tm
    have h1 : ¬ (2 * k = 0) := by omega
    have h2 : (2 * k) % 2 = 0 := by omega
    have h3 : (2 * k) / 2 = k := by omega
    simp [h1, h2, h3]

theorem tm_two_mul_add_one (k : Nat) : tm (2 * k + 1) = 1 - tm k := by
  conv => lhs; unfold tm
  have h3 : (2 * k + 1) / 2 = k := by omega
  simp [h3]

theorem tm_even_pair (k : Nat) : tm (2 * k) + tm (2 * k + 1) = 1 := by
  rw [tm_two_mul, tm_two_mul_add_one]
  have := tm_le_one k
  omega

def TmOverlap (L i : Nat) : Prop :=
  ∀ m, m ≤ L → tm (i + m) = tm (i + L + m)

theorem tm_no_overlap (L : Nat) (hL : 0 < L) : ∀ i, ¬ TmOverlap L i := by
  by_cases hodd : L % 2 = 1
  · intro i hov
    have hstep : ∀ m, m < L → tm (i + m) + tm (i + m + 1) = 1 := by
      intro m hm
      by_cases he : (i + m) % 2 = 0
      · let k := (i + m) / 2
        have hk0 : i + m = 2 * k := by omega
        rw [hk0]
        exact tm_even_pair k
      · let k := (i + L + m) / 2
        have hk0 : i + L + m = 2 * k := by omega
        have hk1 : i + L + (m + 1) = 2 * k + 1 := by omega
        have e0 := hov m (by omega)
        have e1 := hov (m + 1) (by omega)
        have heq1 : i + m + 1 = i + (m + 1) := by omega
        rw [e0, heq1, e1, hk0, hk1]
        exact tm_even_pair k
    have halt : ∀ m, m ≤ L →
        (m % 2 = 0 → tm (i + m) = tm i) ∧ (m % 2 = 1 → tm (i + m) + tm i = 1) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp
      | succ m ih =>
        intro hm
        have ⟨ih0, ih1⟩ := ih (by omega)
        have hs := hstep m (by omega)
        have heq : i + (m + 1) = i + m + 1 := by omega
        rw [heq]
        omega
    have hL1 := (halt L (Nat.le_refl L)).2 hodd
    have h0 := hov 0 (by omega)
    simp only [Nat.add_zero] at h0
    omega
  · intro i hov
    let M := L / 2
    have hLM : L = 2 * M := by omega
    have hMpos : 0 < M := by omega
    have hMlt : M < L := by omega
    let j := i / 2
    have hsub : TmOverlap M j := by
      by_cases hi : i % 2 = 0
      · have hij : i = 2 * j := by omega
        intro s hs
        have e := hov (2 * s) (by omega)
        have a1 : i + 2 * s = 2 * (j + s) := by omega
        have a2 : i + L + 2 * s = 2 * (j + M + s) := by omega
        rw [a1, a2, tm_two_mul, tm_two_mul] at e
        exact e
      · have hij : i = 2 * j + 1 := by omega
        intro s hs
        by_cases hsM : s < M
        · have e := hov (2 * s) (by omega)
          have a1 : i + 2 * s = 2 * (j + s) + 1 := by omega
          have a2 : i + L + 2 * s = 2 * (j + M + s) + 1 := by omega
          rw [a1, a2, tm_two_mul_add_one, tm_two_mul_add_one] at e
          have b1 := tm_le_one (j + s)
          have b2 := tm_le_one (j + M + s)
          omega
        · have hs_eq : s = M := by omega
          rw [hs_eq]
          have e := hov (2 * M - 1) (by omega)
          have a1 : i + (2 * M - 1) = 2 * (j + M) := by omega
          have a2 : i + L + (2 * M - 1) = 2 * (j + M + M) := by omega
          rw [a1, a2, tm_two_mul, tm_two_mul] at e
          exact e
    exact tm_no_overlap M hMpos j hsub
termination_by L

def thueWord (n : Nat) : Fin 3 :=
  ⟨tm (n + 1) + 1 - tm n, by
    have := tm_le_one n
    have := tm_le_one (n + 1)
    omega⟩

theorem thueWord_squareFree (start len : Nat) (hlen : 0 < len) :
    ∃ j : Fin len, thueWord (start + j.val) ≠ thueWord (start + len + j.val) := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ k, k < len → (thueWord (start + k)).val = (thueWord (start + len + k)).val := by
    intro k hk
    apply Classical.byContradiction
    intro hne
    apply hno
    refine ⟨⟨k, hk⟩, ?_⟩
    intro heq
    exact hne (congrArg Fin.val heq)
  have htele : ∀ m, m ≤ len →
      tm (start + m) + tm (start + len) = tm (start + len + m) + tm start := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [Nat.add_comm]
    | succ m ih =>
      intro hm
      have ihm := ih (by omega)
      have eqm := hall m (by omega)
      simp only [thueWord] at eqm
      have b1 := tm_le_one (start + m)
      have b2 := tm_le_one (start + m + 1)
      have b3 := tm_le_one (start + len + m)
      have b4 := tm_le_one (start + len + m + 1)
      have a1 : start + (m + 1) = start + m + 1 := by omega
      have a2 : start + len + (m + 1) = start + len + m + 1 := by omega
      rw [a1, a2]
      omega
  have htop := htele len (Nat.le_refl len)
  have b0 := tm_le_one start
  have b1 := tm_le_one (start + len)
  have b2 := tm_le_one (start + len + len)
  have hsame : tm (start + len) = tm start := by omega
  have hov : TmOverlap len start := by
    intro m hm
    have hm_eq := htele m hm
    omega
  exact tm_no_overlap len hlen start hov

end Thue

namespace SquareFreeRigidity
open OMA.R_square_free_words_from_three_letter_lists_R2
open OMA.S_square_free_words_from_three_letter_lists Finset
open scoped Classical

/-- No nonempty block is immediately repeated. -/
def good {β : Type} (w : List β) : Prop := ∀ x u y : List β, u ≠ [] → w ≠ x ++ u ++ u ++ y

/-- Ternary square-free continuations of a history. -/
noncomputable def F (t : List (Fin 3)) (k : ℕ) : ℕ :=
  (univ.filter (fun f : Fin k → Fin 3 => good (t ++ List.ofFn f))).card

/-- Square-free continuations of a history that respect the lists. -/
noncomputable def C {β : Type} (t : List β) {k : ℕ} (R : Fin k → Finset β) : ℕ :=
  (univ.filter (fun f : (i : Fin k) → ↥(R i) =>
    good (t ++ List.ofFn (fun i => (f i).val)))).card

theorem bad (k : ℕ) (t : List (Fin 3)) (h : ¬ good t) : F t k = 0 := by
  unfold F
  rw [card_eq_zero, filter_eq_empty_iff]
  intro f _ hf
  apply h
  intro x u y hu e
  exact hf x u (y ++ List.ofFn f) hu (by rw [e,List.append_assoc])

theorem uniform (t : List (Fin 3)) (k : ℕ) :
    C t (fun _ : Fin k => univ) = F t k := by
  unfold F C
  apply card_bij (fun f _ i => (f i).val)
  · intro f hf
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩
  · intro f _ g _ e
    exact funext fun i => Subtype.ext (congrFun e i)
  · intro f hf
    exact ⟨fun i => ⟨f i,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩,rfl⟩

theorem step {β : Type} (t : List β) {k : ℕ} (R : Fin (k+1) → Finset β) :
    C t R = ∑ a ∈ R 0, C (t ++ [a]) (fun i : Fin k => R i.succ) := by
  simpa only [C,good,List.append_assoc,List.singleton_append] using
    sumBranches R (fun s => good (t ++ s))

theorem fstep (t : List (Fin 3)) (k : ℕ) :
    F t (k+1) = ∑ a, F (t ++ [a]) k := by
  simp only [← uniform]
  exact step t (fun _ => univ)

/-- A letter absent from the history is at least as good as any ternary digit,
given the rooted comparison at the same length. -/
theorem fresh_of (h₁ : H1) (h₂ : H2) {α : Type} (k : ℕ)
    (ih : ∀ (R : Fin k → Finset α), (∀ i, (R i).card = 3) → ∀ (t : List α) (e : α → Fin 3),
      (∀ a ∈ t, ∀ b ∈ t, e a = e b → a = b) → F (t.map e) k ≤ C t R)
    (S : Fin k → Finset α) (hs : ∀ i, (S i).card = 3) (t : List α) (e : α → Fin 3)
    (he : ∀ a ∈ t, ∀ b ∈ t, e a = e b → a = b) (a : α) (fresh : a ∉ t) (c : Fin 3) :
    F (t.map e ++ [c]) k ≤ C (t ++ [a]) S := by
  by_cases all : ∀ i, i ∈ t.map e
  · exact h₂ α t e a he all fresh c k S hs
  push Not at all
  obtain ⟨b,hb⟩ := all
  let d (x : α) := if x = a then b else e x
  have same : t.map d = t.map e := by
    apply List.map_inj_left.mpr
    intro x hx
    exact ite_eq_right (show x ≠ a from fun eq => fresh (eq ▸ hx))
  have dis (x : α) (hx : x ∈ t) : e x ≠ b :=
    fun eq => hb (List.mem_map.mpr ⟨x,hx,eq⟩)
  have hd : ∀ x ∈ t ++ [a], ∀ y ∈ t ++ [a], d x = d y → x = y := by
    simp only [List.mem_append,List.mem_singleton]
    intro x hx y hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · simpa [d,show x ≠ a from fun eq => fresh (eq ▸ hx),
        show y ≠ a from fun eq => fresh (eq ▸ hy)] using he x hx y hy
    · subst y
      simp [d,show x ≠ a from fun eq => fresh (eq ▸ hx),dis _ hx]
    · subst x
      simp [d,show y ≠ a from fun eq => fresh (eq ▸ hy),(dis _ hy).symm]
    · exact fun _ => hx.trans hy.symm
  have h := ih S hs (t ++ [a]) d hd
  have h₃ : d a = b := ite_eq_left rfl
  rw [List.map_append,same,List.map_singleton,h₃] at h
  exact (new_digit (fun s => F s k) (bad k) (fun π s => renameCount π s k)
    (h₁ k) hb c).trans h

/-- The rooted comparison of the reduction. -/
theorem rooted (h₁ : H1) (h₂ : H2) {α : Type} (k : ℕ) (R : Fin k → Finset α)
    (hR : ∀ i, (R i).card = 3)
    (t : List α) (e : α → Fin 3) (he : ∀ a ∈ t, ∀ b ∈ t, e a = e b → a = b) :
    F (t.map e) k ≤ C t R := by
  induction k generalizing t e with
  | zero =>
    unfold F C
    apply card_le_card_of_injOn (fun _ i => Fin.elim0 i)
    · intro f hf
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hg : good (t.map e) := by simpa using (mem_filter.mp hf).2
      change good (t ++ List.ofFn (fun i : Fin 0 => (Fin.elim0 i : ↥(R i)).val))
      simp only [List.ofFn_zero,List.append_nil]
      intro x u y hu et
      exact hg (x.map e) (u.map e) (y.map e) (by simpa) (by rw [et]; simp)
    · intro f _ g _ _
      exact funext fun i => Fin.elim0 i
  | succ k ih =>
    let A := R 0 ∩ t.toFinset
    let S (i : Fin k) := R i.succ
    have hs (i : Fin k) : (S i).card = 3 := hR _
    have used {a : α} (ha : a ∈ A) : a ∈ t :=
      List.mem_toFinset.mp (mem_inter.mp ha).2
    have hi : Set.InjOn e (A : Set α) :=
      fun _ ha _ hb => he _ (used ha) _ (used hb)
    rw [fstep, step]
    refine cover (hR 0) (show A ⊆ R 0 from inter_subset_left) hi
      (fun c => F (t.map e ++ [c]) k) (fun a => C (t ++ [a]) S) ?_ ?_
    · intro a ha
      have sub : t ++ [a] ⊆ t := by
        intro x hx
        rcases List.mem_append.mp hx with h|h
        · exact h
        simpa [List.mem_singleton.mp h] using used ha
      have h := ih S hs (t ++ [a]) e (fun x hx y hy => he x (sub hx) y (sub hy))
      simpa only [List.map_append,List.map_cons,List.map_nil] using h
    · intro a ha hn c
      have fresh : a ∉ t := fun h => hn (mem_inter.mpr ⟨ha,List.mem_toFinset.mpr h⟩)
      exact fresh_of h₁ h₂ k ih S hs t e he a fresh c

theorem fresh_bound (h₁ : H1) (h₂ : H2) {α : Type} (k : ℕ)
    (S : Fin k → Finset α) (hs : ∀ i, (S i).card = 3) (t : List α) (e : α → Fin 3)
    (he : ∀ a ∈ t, ∀ b ∈ t, e a = e b → a = b) (a : α) (fresh : a ∉ t) (c : Fin 3) :
    F (t.map e ++ [c]) k ≤ C (t ++ [a]) S :=
  fresh_of h₁ h₂ k (rooted h₁ h₂ k) S hs t e he a fresh c

/-- Equality along a ternary path. Fix a bijection `g` from the digits to a
set `B` with inverse `e`. Let the lists after a history `t` on `B` attain the
ternary count. Follow any square-free ternary continuation `f`. If the lists
before position `i` all equal `B`, then the letter preceding position `i` on
that path belongs to the list at `i`. -/
theorem path {α : Type} (h₁ : H1) (h₂ : H2) (B : Finset α) (g : Fin 3 → α) (e : α → Fin 3)
    (hg : ∀ x, g x ∈ B) (heg : ∀ x, e (g x) = x) (hge : ∀ a ∈ B, g (e a) = a) :
    ∀ (k : ℕ) (R : Fin k → Finset α), (∀ i, (R i).card = 3) → ∀ (t : List α),
      (∀ a ∈ t, a ∈ B) → C t R = F (t.map e) k →
      ∀ (f : Fin k → Fin 3), good (t.map e ++ List.ofFn f) →
      ∀ (i : Fin k), (∀ j : Fin k, j < i → R j = B) → 0 < t.length + i.val →
      ∀ p, (t ++ (List.ofFn f).map g)[t.length + i.val - 1]? = some p → p ∈ R i := by
  have ginj : Function.Injective g := fun x y h => by rw [← heg x, ← heg y, h]
  have einj : ∀ a ∈ B, ∀ b ∈ B, e a = e b → a = b := by
    intro a ha b hb hab
    rw [← hge a ha, ← hge b hb, hab]
  intro k
  induction k with
  | zero => intro R _ t _ _ f _ i; exact i.elim0
  | succ k ih =>
    intro R hR t ht heq f hf i hprev hpos p hp
    have he : ∀ a ∈ t, ∀ b ∈ t, e a = e b → a = b :=
      fun a ha b hb => einj a (ht a ha) b (ht b hb)
    let S (j : Fin k) := R j.succ
    have hs (j : Fin k) : (S j).card = 3 := hR _
    let V (a : α) := C (t ++ [a]) S
    let Rr (x : Fin 3) := F (t.map e ++ [x]) k
    have hsumV : C t R = ∑ a ∈ R 0, V a := step t R
    have hsumR : F (t.map e) (k+1) = ∑ x, Rr x := fstep _ _
    have hit : ∀ a ∈ B, Rr (e a) ≤ V a := by
      intro a ha
      have hmem : ∀ x ∈ t ++ [a], x ∈ B := by
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact ht x h
        · rw [List.mem_singleton.mp h]; exact ha
      have h := rooted h₁ h₂ k S hs (t ++ [a]) e
        (fun x hx y hy => einj x (hmem x hx) y (hmem y hy))
      simpa only [List.map_append,List.map_cons,List.map_nil] using h
    have miss : ∀ a, a ∉ B → ∀ x, Rr x ≤ V a := fun a ha x =>
      fresh_bound h₁ h₂ k S hs t e he a (fun h => ha (ht a h)) x
    have tail : t.map e ++ [f 0] ++ List.ofFn (fun j : Fin k => f j.succ) =
        t.map e ++ List.ofFn f := by
      rw [List.ofFn_succ, List.append_assoc]; rfl
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · -- The repeated letter must be offered.
      simp only [Fin.val_zero, add_zero] at hpos hp
      rw [List.getElem?_append_left (by omega)] at hp
      by_contra hpR
      have hpt : p ∈ t := List.mem_of_getElem? hp
      have hpB : p ∈ B := ht p hpt
      have hfpos : 0 < Rr (f 0) := by
        change 0 < F (t.map e ++ [f 0]) k
        unfold F
        apply card_pos.mpr
        exact ⟨fun j => f j.succ, mem_filter.mpr ⟨mem_univ _, by rw [tail]; exact hf⟩⟩
      have hzero : Rr (e p) = 0 := by
        apply bad
        intro hgood
        have hlast : ∃ l, t = l ++ [p] := by
          refine ⟨t.take (t.length - 1), ?_⟩
          have h1 : t = t.take (t.length - 1) ++ t.drop (t.length - 1) :=
            (List.take_append_drop _ _).symm
          have h2 : t.drop (t.length - 1) = [p] := by
            apply List.ext_getElem?
            intro m
            rcases m with _ | m
            · simpa using hp
            · simp
              omega
          rw [h2] at h1
          exact h1
        obtain ⟨l, rfl⟩ := hlast
        exact hgood (l.map e) [e p] [] (by simp) (by simp)
      let Rr' (x : Fin 3) := if x = e p then Rr (f 0) else Rr x
      have key : ∑ x, Rr' x ≤ ∑ a ∈ R 0, V a := by
        refine cover (e := e) (hR 0) (show R 0 ∩ B ⊆ R 0 from inter_subset_left) ?_ Rr' V ?_ ?_
        · intro a ha b hb
          exact einj a (mem_inter.mp (mem_coe.mp ha)).2 b (mem_inter.mp (mem_coe.mp hb)).2
        · intro a ha
          have haB := (mem_inter.mp ha).2
          have hne : e a ≠ e p := by
            intro h
            apply hpR
            rw [← einj a haB p hpB h]
            exact (mem_inter.mp ha).1
          simp only [Rr', ite_eq_right hne]
          exact hit a haB
        · intro a ha hn x
          have haB : a ∉ B := fun h => hn (mem_inter.mpr ⟨ha, h⟩)
          by_cases hx : x = e p
          · simp only [Rr', ite_eq_left hx]
            exact miss a haB (f 0)
          · simp only [Rr', ite_eq_right hx]
            exact miss a haB x
      have hsum' : ∑ x, Rr' x = ∑ x, Rr x + Rr (f 0) := by
        have hx : ∀ x, Rr' x = Rr x + if x = e p then Rr (f 0) else 0 := by
          intro x
          by_cases hx : x = e p
          · simp only [Rr', ite_eq_left hx]
            rw [hx, hzero, zero_add]
          · simp only [Rr', ite_eq_right hx, add_zero]
        rw [sum_congr rfl (fun x _ => hx x), sum_add_distrib, sum_ite_eq' univ (e p)]
        simp
      rw [hsum', ← hsumR, ← hsumV, heq] at key
      omega
    · -- All letters of `B` are offered, so equality passes to every child.
      have hR0 : R 0 = B := hprev 0 (Fin.succ_pos i')
      have hBcard : B.card = 3 := hR0 ▸ hR 0
      have hBimg : univ.image g = B := by
        apply eq_of_subset_of_card_le
        · intro a ha
          obtain ⟨x, _, rfl⟩ := mem_image.mp ha
          exact hg x
        · rw [card_image_of_injective _ ginj, hBcard]
          simp
      have hre : ∑ a ∈ B, Rr (e a) = ∑ x, Rr x := by
        rw [← hBimg, sum_image (fun x _ y _ h => ginj h)]
        exact sum_congr rfl (fun x _ => by rw [heg])
      have hEq : ∑ a ∈ B, V a = ∑ a ∈ B, Rr (e a) := by
        rw [hre, ← hsumR, ← heq, hsumV, hR0]
      have hterm : ∀ a ∈ B, V a = Rr (e a) := by
        intro a ha
        by_contra hne
        have hlt : Rr (e a) < V a := lt_of_le_of_ne (hit a ha) (Ne.symm hne)
        have := sum_lt_sum hit ⟨a, ha, hlt⟩
        omega
      have hchild : C (t ++ [g (f 0)]) S = F ((t ++ [g (f 0)]).map e) k := by
        have h := hterm _ (hg (f 0))
        simpa only [V, Rr, heg, List.map_append, List.map_cons, List.map_nil] using h
      have hgood' : good ((t ++ [g (f 0)]).map e ++ List.ofFn (fun j : Fin k => f j.succ)) := by
        rw [List.map_append, List.map_singleton, heg, tail]
        exact hf
      have hmem' : ∀ a ∈ t ++ [g (f 0)], a ∈ B := by
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact ht x h
        · rw [List.mem_singleton.mp h]; exact hg _
      have hl : (t ++ [g (f 0)]) ++ (List.ofFn fun j : Fin k => f j.succ).map g =
          t ++ (List.ofFn f).map g := by
        rw [List.ofFn_succ, List.map_cons, List.append_assoc]; rfl
      refine ih S hs (t ++ [g (f 0)]) hmem' hchild (fun j => f j.succ) hgood' i' ?_ ?_ p ?_
      · intro j hj
        exact hprev j.succ (Fin.succ_lt_succ_iff.mpr hj)
      · simp
      · rw [hl]
        have hidx : (t ++ [g (f 0)]).length + i'.val - 1 = t.length + i'.succ.val - 1 := by
          simp
        rw [hidx]
        exact hp

/-- Thue's theorem in the catalogue definitions: ternary square-free words of
every length exist. -/
theorem ternaryCount_pos (n : ℕ) : 0 < ternaryCount n := by
  unfold ternaryCount
  refine card_pos.mpr ⟨fun i => Thue.thueWord i.val, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  intro start len hlen _
  exact Thue.thueWord_squareFree start len hlen

/-- **Rigidity.** If fixed three-letter lists leave exactly as many square-free
words as one ternary alphabet does, then all the lists coincide. -/
theorem rigidity (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 1 ≤ n) (α : Type) (L : Fin n → Finset α)
    (hL : ∀ i, (L i).card = 3)
    (heq : listCount L = ternaryCount n) : ∀ i : Fin n, L i = L ⟨0, hn⟩ := by
  obtain ⟨a, b, c, hab, hac, hbc, hB⟩ := card_eq_three.mp (hL ⟨0, hn⟩)
  let g : Fin 3 → α := ![a, b, c]
  let e : α → Fin 3 := fun x => if x = a then 0 else if x = b then 1 else 2
  have hg : ∀ x, g x ∈ L ⟨0, hn⟩ := by
    intro x
    rw [hB]
    fin_cases x <;> simp [g]
  have heg : ∀ x, e (g x) = x := by
    intro x
    fin_cases x
    · simp [g, e]
    · simp [g, e, hab.symm]
    · simp [g, e, hac.symm, hbc.symm]
  have hge : ∀ q ∈ L ⟨0, hn⟩, g (e q) = q := by
    intro q hq
    rw [hB] at hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · simp [g, e]
    · simp [g, e, hab.symm]
    · simp [g, e, hac.symm, hbc.symm]
  have heq' : C ([] : List α) L = F [] n := by
    simpa only [F,C,good,List.nil_append,good_ofFn_iff,ternaryCount,listCount] using heq
  obtain ⟨w, hw⟩ : ∃ w : Fin n → Fin 3, good (List.ofFn w) := by
    have hpos := ternaryCount_pos n
    unfold ternaryCount at hpos
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    exact ⟨w, (good_ofFn_iff w).mpr (mem_filter.mp hw).2⟩
  have all : ∀ m : ℕ, ∀ i : Fin n, i.val = m → L i = L ⟨0, hn⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      by_cases hm : m = 0
      · have h0 : i = ⟨0, hn⟩ := Fin.ext (by simp [hi, hm])
        rw [h0]
      · symm
        apply eq_of_subset_of_card_le
        · intro q hq
          have hlt : i.val - 1 < n := by omega
          let π : Equiv.Perm (Fin 3) := Equiv.swap (w ⟨i.val - 1, hlt⟩) (e q)
          let f : Fin n → Fin 3 := fun r => π (w r)
          have hf : good (([] : List α).map e ++ List.ofFn f) := by
            simp only [List.map_nil, List.nil_append]
            intro x u y hu he'
            apply hw (x.map π.symm) (u.map π.symm) (y.map π.symm) (by simpa using hu)
            have hwf : List.ofFn w = (List.ofFn f).map π.symm := by
              simp [f, List.map_ofFn, Function.comp_def]
            rw [hwf, he']
            simp
          have hfj : f ⟨i.val - 1, hlt⟩ = e q := Equiv.swap_apply_left _ _
          have hres := path h₁ h₂ (L ⟨0, hn⟩) g e hg heg hge n L hL [] (by simp) heq' f hf i
            (fun j hj => ih j.val (by omega) j rfl) (by simp; omega) q
          apply hres
          simp only [List.nil_append, List.length_nil, zero_add]
          have hidx : i.val - 1 < ((List.ofFn f).map g).length := by simp; omega
          rw [List.getElem?_eq_getElem hidx]
          simp only [List.getElem_map, List.getElem_ofFn]
          rw [hfj, hge q hq]
        · rw [hL i, hL ⟨0, hn⟩]
  exact fun i => all i.val i rfl

/-- With both rooted comparisons proved from the certificate, constant lists
are the only fixed lists that attain the ternary count. -/
theorem unconditional (n : ℕ) (hn : 1 ≤ n) (α : Type) (L : Fin n → Finset α)
    (hL : ∀ i, (L i).card = 3)
    (heq : listCount L = ternaryCount n) : ∀ i : Fin n, L i = L ⟨0, hn⟩ :=
  rigidity SquareFreeLists.Rooted.h1 SquareFreeLists.Rooted.h2 n hn α L hL heq

end SquareFreeRigidity
