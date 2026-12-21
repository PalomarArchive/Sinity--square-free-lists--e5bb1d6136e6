module

public import SquareFree.DAG

@[expose] public section

namespace SquareFreeLists.GraphDag.Cut
open Graph

structure Row where
  src : ℕ
  dst : ℕ
  mask : ℕ
  win : ℕ := 0

def Row.add (r u : Row) : Row := ⟨r.src + u.src,r.dst + u.dst,r.mask ||| u.mask,r.win + u.win⟩

structure Prefix where
  f : Frame
  r : Row

structure Query where
  r : Row
  ok : Bool
  mixed : Bool

def init (D : Dag) (w : ℕ → ℕ) : List Prefix :=
  (D.links D.root).flatMap fun e =>
    [1,2,3].map fun x =>
      ⟨start D e.1 e.2 x,⟨before w e.1 (D.links D.root),
        before w (min 13 (e.1+1)) (D.links D.root),0,4⟩⟩

def rejected (src choice : ℕ) : Frame := ⟨src,0,choice,4,0,false⟩

def advance (D : Dag) (q : ℕ) (f : Frame) (d src : ℕ) : List Frame :=
  if f.incoming == 4 || pruned q f d then [rejected src f.choice] else
    let dst := stepTarget D q f d
    if q = 13 then [⟨src,dst,f.choice,0,0,f.saw⟩] else
      descend f d src dst (forced f d) :: (if optional f d then [descend f d src dst true] else [])

def delta (D : Dag) (w : ℕ → ℕ) (q : ℕ) (f : Frame) (d : ℕ) : Row :=
  ⟨before w d (D.links f.src),before w (output q d f.incoming) (D.links f.dst),
    if f.incoming = 0 then 2^(q-1) else 0,if q < 13 then 4^q * f.incoming else 0⟩

def steps (D : Dag) (w : ℕ → ℕ) (q : ℕ) (f : Frame) : List Prefix :=
  (D.links f.src).flatMap fun e =>
    (advance D q f e.1 e.2).map fun g => ⟨g,delta D w q f e.1⟩

def layer (D : Dag) (w : ℕ → ℕ) : ℕ → List Prefix
  | 0 => init D w
  | k+1 => (layer D w k).flatMap fun p =>
      (steps D w (k+2) p.f).map fun t => ⟨t.f,p.r.add t.r⟩

def rows (D : Dag) (w : ℕ → ℕ) (q : ℕ) (f : Frame) :=
  ((layer D w (q-2)).filter fun p => p.f.same f).map Prefix.r

def suffixes (D : Dag) (w : ℕ → ℕ) : ℕ → ℕ → Frame → List Query
  | 0, _, f => [⟨⟨0,0,0,0⟩,f.incoming != 4,f.saw⟩]
  | k+1, q, f => (steps D w q f).flatMap fun t =>
      (suffixes D w k (q+1) t.f).map fun u => ⟨t.r.add u.r,u.ok,u.mixed⟩

def queries (D : Dag) (w : ℕ → ℕ) (q : ℕ) (f : Frame) := suffixes D w (14-q) q f

variable {D : Dag} {s : State 13} {a : Action} {q : ℕ} {w : ℕ → ℕ}

def Safe (s : State 13) (a : Action) (q : ℕ) : Prop :=
  ∀ i : Fin 13, i.val + 1 < q → Mask.update s.ov a.2 i < i.val + 1

instance (s : State 13) (a : Action) (q : ℕ) : Decidable (Safe s a q) := by
  unfold Safe; infer_instance

def marked (s : State 13) (a : Action) (i : ℕ) := decide (Safe s a (i+1) ∧ i ∈ a.2)

def stage (D : Dag) (s : State 13) (a : Action) (q : ℕ) : Frame :=
  if Safe s a q then
    if q = 14 then ⟨D.node s 13,D.node (go s a) 13,a.1,0,0,seenThree (go s a) 13⟩
    else frame D s a q
  else rejected (D.node s (q-1)) a.1

def pos (D : Dag) (w : ℕ → ℕ) (s : State 13) (q : ℕ) := D.offset w D.root (keys s (q-1))

structure Match (D : Dag) (w : ℕ → ℕ) (s : State 13) (a : Action) (q : ℕ) (r : Row) : Prop where
  src : r.src = pos D w s q
  mask : r.mask = MaskExec.bits (q-1) (marked s a)
  dst : Safe s a q → r.dst = pos D w (go s a) q
  win : Safe s a q → r.win = Packed.pack 4 (min 13 q) (W (go s a))

theorem offset_append (D : Dag) (w : ℕ → ℕ) (ks : List ℕ) (i d : ℕ) :
    D.offset w i (ks ++ [d]) = D.offset w i ks + before w d (D.links (D.walk i ks)) := by
  induction ks generalizing i with
  | nil => simp [Dag.offset,Dag.walk]
  | cons k ks ih => simp only [List.cons_append,Dag.offset,Dag.walk,ih,Nat.add_assoc]

theorem pos_step (D : Dag) (w : ℕ → ℕ) (s : State 13) (hq : 2 ≤ q) :
    pos D w s (q+1) = pos D w s q + before w (digit s q) (D.links (D.node s (q-1))) := by
  have e : keys s q = keys s (q-1) ++ [digit s q] := by
    obtain _|k := q
    · omega
    simp only [keys,Nat.add_sub_cancel,List.range'_1_concat,List.map_append,List.map_singleton,
      Nat.add_comm 1 k,key,if_neg (show k+1 ≠ 1 by omega)]
  rw [pos,pos,Nat.add_sub_cancel,e,offset_append,walk_keys]

theorem pack_step (c : ℕ → ℕ) (k : ℕ) :
    Packed.pack 4 (k+1) c = Packed.pack 4 k c + 4^k * c k := by
  induction k generalizing c with
  | zero => simp [Packed.pack]
  | succ k ih => rw [Packed.pack,ih (fun t => c (t+1)), Packed.pack]; ring

theorem safe_step (D : Dag) (hs : Shape s) (ha : Loose s a) (hq : 2 ≤ q) (hl : q ≤ 13) :
    Safe s a (q+1) ↔ Safe s a q ∧ pruned q (frame D s a q) (digit s q) ≠ true := by
  have hu : q-1 < 13 := by omega
  simp only [ne_eq,pruned,frame,Bool.and_eq_true,beq_iff_eq,next_zero ha,ov_digit hs,
    decide_eq_true_eq,O,dif_pos hu]
  constructor
  · intro h
    refine ⟨fun i hi => h i (by omega),?_⟩
    rintro ⟨hm,he⟩
    have ht := h ⟨q-1,hu⟩ (by simp; omega)
    simp only [Mask.update,if_pos hm] at ht
    omega
  · rintro ⟨h,hp⟩ i hi
    by_cases e : i.val+1 < q
    · exact h i e
    rw [show i = ⟨q-1,hu⟩ from Fin.ext (by simp; omega)]
    simp only [Mask.update]
    split
    · rename_i hm; rw [Nat.sub_add_cancel (by omega)]; exact Nat.lt_of_not_ge (fun he => hp ⟨hm,he⟩)
    · omega

theorem stage_src (D : Dag) (s : State 13) (a : Action) (hl : q ≤ 13) :
    (stage D s a q).src = D.node s (q-1) := by
  simp [stage,show q ≠ 14 by omega,frame,rejected]; split <;> rfl

theorem stage_step (hs : D.contains s) (ha : Loose s a) (hq : 2 ≤ q) (hl : q ≤ 13) :
    stage D s a (q+1) ∈ advance D q (stage D s a q) (digit s q) (D.node s q) := by
  have hi : (frame D s a q).incoming ≠ 4 := by
    have := hs.1.small (q-1)
    have := ha.rank
    simp only [frame,nextRank,Ranks.move]
    split_ifs <;> omega
  rw [stage,stage,if_neg (show q ≠ 14 by omega)]
  by_cases e : Safe s a q
  · rw [if_pos e]
    by_cases hp : pruned q (frame D s a q) (digit s q) = true
    · have hn : ¬Safe s a (q+1) := fun h => ((safe_step D hs.1 ha hq hl).mp h).2 hp
      simp [hn,advance,hp]; rfl
    rw [if_pos ((safe_step D hs.1 ha hq hl).mpr ⟨e,hp⟩)]
    simp only [advance,Bool.or_eq_true,beq_iff_eq,hi,hp]
    by_cases he : q = 13
    · subst q
      rw [if_pos rfl,if_pos rfl,target_eq hs.1 ha hq hl]
      exact List.mem_singleton_self _
    rw [if_neg he,if_neg (show q+1 ≠ 14 by omega),← descend_eq hs.1 ha hq (by omega)]
    rcases hit_rule (D:=D) hs.1 ha hq (by omega) with h | ⟨h,ho⟩
    · rw [h]; exact List.mem_cons_self
    · rw [h,if_pos ho]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  · have hn : ¬Safe s a (q+1) := fun h => e ((safe_step D hs.1 ha hq hl).mp h).1
    simp [e,hn,advance,rejected]

theorem step_mem (w : ℕ → ℕ) (hs : D.contains s) (ha : Loose s a) (hq : 2 ≤ q) (hl : q ≤ 13) :
    (⟨stage D s a (q+1),delta D w q (stage D s a q) (digit s q)⟩ : Prefix) ∈
      steps D w q (stage D s a q) := by
  apply List.mem_flatMap.mpr
  refine ⟨(digit s q,D.node s q),?_,List.mem_map.mpr ⟨_,stage_step hs ha hq hl,rfl⟩⟩
  rw [stage_src D s a hl,Dag.links,if_neg (node_ne hs (by omega) (by omega))]
  exact node_mem hs hq hl

structure Route (D : Dag) (w : ℕ → ℕ) (s : State 13) (a : Action) (p : Prefix) (u : Query) : Prop where
  choice : p.f.choice = a.1
  src : p.r.src + u.r.src = D.offset w D.root (keys s 13)
  mask : p.r.mask ||| u.r.mask = MaskExec.bits 13 (marked s a)
  ok : u.ok = true ↔ Mask.Accepted s.ov a.2
  full : Mask.Accepted s.ov a.2 → p.r.mask ||| u.r.mask = MaskExec.pack 13 a.2
  mixed : Mask.Accepted s.ov a.2 → (u.mixed = true ↔ depth (go s a) < 13)
  dst : Mask.Accepted s.ov a.2 → p.r.dst + u.r.dst = D.offset w D.root (keys (go s a) 13)
  win : Mask.Accepted s.ov a.2 → p.r.win + u.r.win =
    Packed.pack 4 13 (GraphExec.extend (go s a).win)

theorem initial (w : ℕ → ℕ) (hs : D.contains s) (ha : Loose s a) :
    ∃ r, (⟨stage D s a 2,r⟩ : Prefix) ∈ init D w ∧ Match D w s a 2 r := by
  have h0 := miss_zero hs.1 ha
  have hb : Safe s a 2 := by
    intro i hi
    simp [Mask.update,show i.val = 0 by omega,h0]
  have hm : (s.n,D.node s 1) ∈ D.links D.root := by
    have h := node_ne hs (q:=1) (by decide) (by decide)
    rw [Dag.node,child_eq] at h ⊢
    exact follow_mem h
  refine ⟨⟨before w s.n (D.links D.root),before w (min 13 (s.n+1)) (D.links D.root),0,4⟩,
    List.mem_flatMap.mpr ⟨_,hm,List.mem_map.mpr ⟨a.1,by simpa using ha.rank,?_⟩⟩,?_⟩
  · simp [stage,hb,frame_start hs.1 ha]
  · have hg := shape_go hs.1 ha
    refine ⟨?_,?_,fun _ => ?_,fun _ => ?_⟩
    · simp [pos,keys,key,Dag.offset]
    · simp [MaskExec.bits,marked,h0]
    · simp [pos,keys,key,Dag.offset,go]
    · simp [Packed.pack,hg.zero,hg.one]

theorem match_step {r : Row} (hs : D.contains s) (ha : Loose s a) (hq : 2 ≤ q) (hl : q ≤ 13)
    (hr : Match D w s a q r) :
    Match D w s a (q+1) (r.add (delta D w q (stage D s a q) (digit s q))) := by
  have ene : q ≠ 14 := by omega
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Row.add,delta,stage_src D s a hl,hr.src,pos_step D w s hq]
  · have hm : marked s a (q-1) = true ↔ (stage D s a q).incoming = 0 := by
      by_cases e : Safe s a q <;>
        simp [marked,Nat.sub_add_cancel (show 1 ≤ q by omega),stage,ene,e,frame,rejected,next_zero ha]
    have hb : MaskExec.bits q (marked s a) = if marked s a (q-1) then
        MaskExec.bits (q-1) (marked s a) ||| 2^(q-1) else MaskExec.bits (q-1) (marked s a) := by
      obtain _|n := q
      · omega
      rfl
    simp only [Row.add,delta,hr.mask,Nat.add_sub_cancel,hb,hm]
    split <;> simp
  · intro h
    have h' := ((safe_step D hs.1 ha hq hl).mp h).1
    simp only [Row.add,delta,hr.dst h',stage,if_pos h',if_neg ene,frame,
      output_eq hs.1 ha hq hl,pos_step D w (go s a) hq]
  · intro h
    have h' := ((safe_step D hs.1 ha hq hl).mp h).1
    simp only [Row.add,delta,hr.win h',stage,if_pos h',if_neg ene,frame,min_eq_right hl]
    by_cases e : q < 13
    · rw [if_pos e,min_eq_right (by omega),pack_step,next_win (by omega) e]
    · simp [show q = 13 by omega]

set_option maxHeartbeats 2000000 in
theorem prefix_mem (w : ℕ → ℕ) (hs : D.contains s) (ha : Loose s a) {k : ℕ} (hl : k+2 ≤ 14) :
    ∃ r, (⟨stage D s a (k+2),r⟩ : Prefix) ∈ layer D w k ∧ Match D w s a (k+2) r := by
  induction k with
  | zero => exact initial w hs ha
  | succ k ih =>
    obtain ⟨r,hp,hr⟩ := ih (by omega)
    rw [layer]
    exact ⟨_,List.mem_flatMap.mpr ⟨_,hp,List.mem_map.mpr
      ⟨_,step_mem w hs ha (q:=k+2) (by omega) (by omega),rfl⟩⟩,
      match_step hs ha (by omega) (by omega) hr⟩

set_option maxHeartbeats 2000000 in
theorem suffix_mem {k : ℕ} {r : Row} (hs : D.contains s) (ha : Loose s a) (hq : 2 ≤ q)
    (hl : q+k = 14) (hr : Match D w s a q r) :
    ∃ u ∈ suffixes D w k q (stage D s a q), Match D w s a 14 (r.add u.r) ∧
      u.ok = ((stage D s a 14).incoming != 4) ∧ u.mixed = (stage D s a 14).saw := by
  induction k generalizing q r with
  | zero =>
    rw [show q = 14 by omega] at hr ⊢
    rw [suffixes]
    exact ⟨_,List.mem_singleton_self _,by simpa [Row.add] using hr,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨u,hu,hm,ho,hx⟩ := ih (q:=q+1) (by omega) (by omega)
      (match_step hs ha hq (by omega) hr)
    rw [suffixes]
    refine ⟨_,List.mem_flatMap.mpr ⟨_,step_mem w hs ha hq (by omega),
      List.mem_map.mpr ⟨_,hu,rfl⟩⟩,?_,ho,hx⟩
    simpa only [Row.add,Nat.add_assoc,Nat.or_assoc] using hm

theorem mixed_iff (hs : Shape s) : seenThree s 13 = true ↔ depth s < 13 := by
  refine ⟨fun h => ?_,seen_mixed hs⟩
  have aux : ∀ n, seenThree s n = true → ∃ i < n, W s i = 3 := by
    intro n
    induction n with
    | zero => simp [seenThree]
    | succ n ih =>
      simp only [seenThree,Bool.or_eq_true,beq_iff_eq]
      rintro (h | h)
      · obtain ⟨i,hi,he⟩ := ih h
        exact ⟨i,by omega,he⟩
      · exact ⟨n,by omega,h⟩
  obtain ⟨i,hi,he⟩ := aux 13 h
  unfold depth
  apply lt_of_lt_of_eq _ (Finset.card_range 13)
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _,fun heq => ?_⟩
  have hl := (Finset.mem_filter.mp (heq (Finset.mem_range.mpr hi))).2 ⟨i,hi⟩ le_rfl
  simp [W,hi] at he
  omega

theorem route (w : ℕ → ℕ) (hs : D.contains s) (ha : Loose s a) (hq : 2 ≤ q) (hl : q ≤ 13) :
    ∃ p ∈ layer D w (q-2), ∃ u ∈ queries D w q p.f, Route D w s a p u := by
  obtain ⟨r,hp,hr⟩ := prefix_mem w hs ha (k:=q-2) (by omega)
  rw [Nat.sub_add_cancel hq] at hp hr
  obtain ⟨u,hu,hm,ho,hx⟩ := suffix_mem (k:=14-q) hs ha hq (by omega) hr
  have e : Safe s a 14 ↔ Mask.Accepted s.ov a.2 :=
    ⟨fun h i => h i (by omega),fun h i _ => h i⟩
  refine ⟨_,hp,u,hu,?_,hm.src,hm.mask,?_,?_,?_,fun h => hm.dst (e.mpr h),fun h => hm.win (e.mpr h)⟩
  · simp [stage,show q ≠ 14 by omega]; split <;> rfl
  · rw [ho,← e]; by_cases h : Safe s a 14 <;> simp [stage,h,rejected]
  · intro h
    have he : marked s a = (fun i => decide (i ∈ a.2)) := by
      funext i
      have ht : Safe s a (i+1) := fun j _ => h j
      simp [marked,ht]
    exact hm.mask.trans (by rw [he]; rfl)
  · intro h
    rw [hx]
    simpa [stage,e.mpr h] using mixed_iff (shape_go hs.1 ha)


theorem Route.sub {p : Prefix} {u : Query} (h : Route D w s a p u) :
    MaskExec.sub (p.r.mask ||| u.r.mask) (MaskExec.pack 13 a.2) = true := by
  rw [h.mask,MaskExec.sub_iff]
  intro i hi
  simp only [MaskExec.test_bits,marked,decide_eq_true_eq] at hi
  exact MaskExec.test_pack.mpr ⟨hi.1,hi.2.2⟩

theorem Route.subset {p : Prefix} {u : Query} (h : Route D w s a p u) :
    MaskExec.unpack 13 (p.r.mask ||| u.r.mask) ⊆ a.2 := by
  intro i hi
  exact (MaskExec.test_pack.mp (MaskExec.sub_iff.mp h.sub i (Finset.mem_filter.mp hi).2)).2

end SquareFreeLists.GraphDag.Cut
