module

public import SquareFree.DAG

@[expose] public section

namespace SquareFreeLists.GraphDag
open Graph Ranks SquareFreeLists.Pure

/-- After appending an outsider every overlap vanishes and the old ranks
advance by one. Older letters and unused positions both have rank three. -/
def seedState (u : List ℕ) : State 13 :=
  ⟨min 13 (u.length+1), fun i =>
    if i.val = 0 then 0 else min 3 (u[i.val-1]?.getD 3 + 1),fun _ => 0⟩

private theorem seedShape (u : List ℕ) : Shape (seedState (0::u)) := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro i
    simp only [W,seedState]
    split_ifs <;> omega
  · intro q hq hl
    simp [W,O,seedState,hl,show q ≠ 0 by omega]

def seeds := PriceSupport.grow [0,1,2] 9 ++ PriceSupport.grow [0,1,0,2] 8

set_option maxHeartbeats 2000000 in
private theorem check_seeds : seeds.all (fun u => simple.node (seedState u) 13 == 1) = true := by
  decide +kernel

open scoped Classical
variable {α : Type} {z : List α}

private theorem seed_read_eq {a : α} (hg : Good z) (ha : a ∉ z) (hl : z.length < 13) :
    read 13 (z ++ [a]) = seedState (z.reverse.map (rank z)) := by
  have hr : rank z a = 3 := by simp [rank,ha]
  have hm : Mask.positions 13 z a = ∅ := by
    apply Mask.positions_absent
    exact fun h => ha (List.mem_reverse.mp (List.mem_of_mem_take h))
  rw [← go_read 13 hg a]
  simp only [seen,hr,hm,go,Graph.read,min_eq_right hl.le,Mask.empty_update,
    seedState,List.length_map,List.length_reverse]
  congr 1
  funext i
  by_cases hi : i.val = 0
  · simp [advance,hi]
  have hx : Ranks.code z (i.val-1) ≤ 3 := by
    unfold Ranks.code
    split
    · exact le_rfl
    · exact rank_le _ _
  have he : ((z.reverse.map (rank z))[i.val-1]?).getD 3 = Ranks.code z (i.val-1) := by
    rw [List.getElem?_map,Ranks.code]
    cases z.reverse[i.val-1]? <;> rfl
  rw [he]
  simp [advance,hi,move,window]
  have aux (r : ℕ) (hr : r ≤ 3) : (if r < 3 then r+1 else r) = min 3 (r+1) := by
    split <;> omega
  exact aux _ hx

section
variable {α : Type} {u : List α}
open scoped Classical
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
end

private theorem seed_pattern (hg : Good z) (hc : z.toFinset.card = 3) :
    [0,1,2] <+: z.reverse.map (rank z) ∨ [0,1,0,2] <+: z.reverse.map (rank z) := by
  obtain ⟨s,t,he,a,b,c,ab,ac,bc,hs⟩ :=
    splitShape (Reversal.good_reverse hg) (by simpa using hc)
  have e : z = t.reverse ++ s.reverse := by simpa using congrArg List.reverse he
  rw [he,List.map_append,e]
  rcases hs with rfl|rfl
  · left
    apply List.IsPrefix.trans _ (List.prefix_append _ _)
    refine ⟨[],?_⟩
    simp [rank,newer,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc]
  · right
    apply List.IsPrefix.trans _ (List.prefix_append _ _)
    refine ⟨[],?_⟩
    simp [rank,newer,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc]

theorem seed {α : Type} (z : List α) (a : α) (hg : Good z) (hc : z.toFinset.card = 3)
    (_h3 : 3 ≤ z.length) (hl : z.length < 13) (ha : a ∉ z) :
    simple.contains (read 13 (z ++ [a])) := by
  rw [seed_read_eq hg ha hl]
  let u := z.reverse.map (rank z)
  have hlen : u.length ≤ 12 := by simp only [u,List.length_map,List.length_reverse]; omega
  have hp : [0,1,2] <+: u ∨ [0,1,0,2] <+: u := seed_pattern hg hc
  have hd : ∀ x ∈ u, x < 3 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact rank_lt_iff.mpr (by rw [suffix_eq_self hc.le]; exact List.mem_reverse.mp hy)
  have hu : Good u := by
    let f := fun i => (decode z i).getD a
    have he : u.map f = z.reverse := by
      unfold u
      rw [List.map_map]
      have hh : z.reverse.map (f ∘ rank z) = z.reverse.map id := by
        apply List.map_inj_left.mpr
        intro y hy
        simp [f,decode_rank,suffix_eq_self hc.le,List.mem_reverse.mp hy]
      simpa using hh
    intro p x q hx eq
    apply Reversal.good_reverse hg (p.map f) (x.map f) (q.map f) (by simpa)
    rw [← he,eq]
    simp
  have hm : u ∈ seeds := by
    apply List.mem_append.mpr
    rcases hp with hp|hp
    · exact Or.inl (PriceSupport.mem_grow hu hd hp hlen)
    · exact Or.inr (PriceSupport.mem_grow hu hd hp hlen)
  refine ⟨?_,beq_iff_eq.mp (List.all_eq_true.mp check_seeds u hm)⟩
  change Shape (seedState u)
  rcases hp with ⟨t,ht⟩|⟨t,ht⟩ <;> rw [← ht] <;> exact seedShape _

end SquareFreeLists.GraphDag
