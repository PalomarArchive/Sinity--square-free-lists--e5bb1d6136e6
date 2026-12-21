module

public import Mathlib.Data.LawfulXor.Basic
public import SquareFree.CoreBase

@[expose] public section

namespace SquareFreeLists.MaskExec
open Mask Graph
variable {p i j x y : ℕ}

def bits : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, f => if f k then bits k f ||| 2^k else bits k f

theorem test_bits (f : ℕ → Bool) : (bits p f).testBit i = true ↔ i < p ∧ f i = true := by
  induction p with
  | zero => simp [bits]
  | succ p ih =>
    by_cases h : f p = true
    · simp only [bits, h, if_true, Nat.testBit_or, Bool.or_eq_true, ih,
        Nat.testBit_two_pow, decide_eq_true_eq]
      by_cases e : p = i
      · subst i; simp [h]
      · simp [e, show i < p+1 ↔ i < p by omega]
    · simp only [bits, if_neg h, ih]
      by_cases e : p = i
      · subst i; simp [h]
      · rw [show i < p+1 ↔ i < p by omega]

def pack (p : ℕ) (m : Finset ℕ) := bits p fun i => decide (i ∈ m)
def unpack (p b : ℕ) := (Finset.range p).filter (fun i => b.testBit i)

theorem test_pack {m : Finset ℕ} : (pack p m).testBit i = true ↔ i < p ∧ i ∈ m := by
  simp [pack, test_bits]

theorem unpack_pack {m : Finset ℕ} (h : m ⊆ Finset.range p) : unpack p (pack p m) = m := by
  ext i
  simp [unpack, test_pack]
  exact fun hi => Finset.mem_range.mp (h hi)

def sub (x y : ℕ) := x &&& y == x

theorem sub_iff : sub x y = true ↔ ∀ i, x.testBit i = true → y.testBit i = true := by
  simp only [sub, beq_iff_eq]
  constructor
  · intro h i hi
    have e := congrArg (fun z : ℕ => z.testBit i) h
    simpa [Nat.testBit_and, hi] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : x.testBit i = true
    · simp [Nat.testBit_and, hi, h i hi]
    · simp [Nat.testBit_and, hi]

def code (win : Fin p → ℕ) (i : ℕ) := if hi : i < p then win ⟨i,hi⟩ else 3

/-- Equal letters of ranks zero through two share a tag. All other positions,
including padding, start in distinct classes. -/
def initial (win : Fin p → ℕ) (i : ℕ) :=
  let r := code win i
  if r < 3 then r else i+3

def edges (ov : Fin p → ℕ) :=
  (List.finRange p).flatMap fun q =>
    (List.range (min (ov q) (p - (q.val+1)))).map fun i => (i,q.val+1+i)

def merge (c : ℕ → ℕ) (e : ℕ × ℕ) (i : ℕ) :=
  if c i = c e.2 then c e.1 else c i

def labels (win ov : Fin p → ℕ) := (edges ov).foldl merge (initial win)

theorem merged (es : List (ℕ × ℕ)) (c : ℕ → ℕ) (h : c i = c j ∨ (i,j) ∈ es) :
    es.foldl merge c i = es.foldl merge c j := by
  induction es generalizing c with
  | nil => simpa using h
  | cons a es ih =>
    apply ih
    rcases h with h | h
    · left; simp [merge,h]
    · rcases List.mem_cons.mp h with h | h
      · subst a; left; simp [merge]
      · exact .inr h

theorem merged_sound (R : ℕ → ℕ → Prop) (es : List (ℕ × ℕ))
    (he : ∀ e ∈ es, Relation.EqvGen R e.1 e.2)
    (c : ℕ → ℕ) (hc : ∀ i j, c i = c j → Relation.EqvGen R i j) :
    ∀ i j, es.foldl merge c i = es.foldl merge c j → Relation.EqvGen R i j := by
  induction es generalizing c with
  | nil => exact hc
  | cons a es ih =>
    apply ih (fun e h => he e (List.mem_cons_of_mem _ h))
    have ha := he a (by simp)
    intro i j h
    unfold merge at h
    split_ifs at h with hi hj hj
    · exact .trans _ _ _ (hc i _ hi) (.symm _ _ (hc j _ hj))
    · exact .trans _ _ _ (hc i _ hi) (.trans _ _ _ (.symm _ _ ha) (hc _ j h))
    · exact .trans _ _ _ (hc i _ h) (.trans _ _ _ ha (.symm _ _ (hc j _ hj)))
    · exact hc i j h

theorem labels_iff (win ov : Fin p → ℕ) :
    labels win ov i = labels win ov j ↔ Joined (Ranks.known win) ov i j := by
  constructor
  · apply merged_sound
    · intro e he
      simp only [edges, List.mem_flatMap, List.mem_map, List.mem_range, lt_min_iff] at he
      obtain ⟨q, _, z, ⟨hz, hb⟩, rfl⟩ := he
      exact .rel _ _ ⟨by dsimp; omega, by dsimp; omega, .inr ⟨q,hz,rfl⟩⟩
    · intro a b h
      simp only [initial] at h
      split_ifs at h with ha hb hb
      · by_cases ea : a < p
        · by_cases eb : b < p
          · exact .rel _ _ ⟨ea,eb,.inl ⟨ea,eb,by simpa [code,ea,eb] using h,
              by simpa [code,ea] using ha⟩⟩
          · simp [code,eb] at hb
        · simp [code,ea] at ha
      · omega
      · omega
      · have e : a = b := by omega
        subst b; exact .refl _
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨ea,eb,h|⟨q,hq,rfl⟩⟩ := h
      · obtain ⟨_,_,e,he⟩ := h
        apply merged
        left
        simp [initial,code,ea,eb,← e,he]
      · apply merged
        right
        simp only [edges,List.mem_flatMap,List.mem_map,List.mem_range,lt_min_iff]
        exact ⟨q,List.mem_finRange _,a,⟨hq,by omega⟩,rfl⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem sub_trans {z : ℕ} (h : sub x y = true) (g : sub y z = true) : sub x z = true :=
  sub_iff.mpr fun i hi => sub_iff.mp g i (sub_iff.mp h i hi)

theorem sub_or {z : ℕ} : sub (x ||| y) z = true ↔ sub x z = true ∧ sub y z = true := by
  simp only [sub_iff,Nat.testBit_or,Bool.or_eq_true]
  exact ⟨fun h => ⟨fun i a => h i (.inl a), fun i a => h i (.inr a)⟩,
    fun ⟨a,b⟩ i e => e.elim (a i) (b i)⟩

theorem sub_pow : sub (2^i) x = true ↔ x.testBit i = true := by
  simp [sub_iff,Nat.testBit_two_pow]

def pair (i j : ℕ) := 2^i ||| 2^j

/-- A doubled block is forced exactly when the fresh mask covers both
endpoints of every pair whose labels are still unequal. -/
def block (c : ℕ → ℕ) (a k : ℕ) :=
  (List.range k).foldr (fun t acc =>
    if c (a+t) = c (a+k+t) then acc else pair (a+t) (a+k+t) ||| acc) 0

theorem sub_block (c : ℕ → ℕ) (a k : ℕ) :
    sub (block c a k) x = true ↔ ∀ t < k,
      c (a+t) = c (a+k+t) ∨ (x.testBit (a+t) = true ∧ x.testBit (a+k+t) = true) := by
  simp only [block, ← List.mem_range]
  generalize List.range k = ts
  induction ts with
  | nil => simp [sub_iff]
  | cons t ts ih =>
    by_cases h : c (a+t) = c (a+k+t)
    · simp [h,ih]
    · simp only [List.foldr_cons,if_neg h,sub_or,ih]; simp [h,pair,sub_or,sub_pow]

def bans (c : ℕ → ℕ) (ov : Fin p → ℕ) : List ℕ :=
  ((List.finRange p).filterMap fun q =>
    let j := q.val+1+ov q
    if j < p then some (pair (ov q) j) else none) ++
  (List.range (p/2)).flatMap fun d =>
    let k := d+1
    (List.range (p+1-2*k)).map fun a => block c a k

def available (n : ℕ) (win : Fin p → ℕ) :=
  bits p fun i => decide (i < n ∧ code win i = 3)

def valid (pool : ℕ) (bad : List ℕ) (b : ℕ) :=
  sub b pool && bad.all fun m => !(sub m b)

theorem valid_iff {pool : ℕ} {bad : List ℕ} :
    valid pool (bad.filter (fun b => sub b pool)) x = true ↔
    sub x pool = true ∧ ∀ b ∈ bad, ¬ sub b x = true := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,List.mem_filter,Bool.not_eq_true',
    ← Bool.not_eq_true]
  exact ⟨fun ⟨h,g⟩ => ⟨h,fun b hb e => g b ⟨hb,sub_trans e h⟩ e⟩,
    fun ⟨h,g⟩ => ⟨h,fun b hb => g b hb.1⟩⟩

theorem valid_mono {pool : ℕ} {bad : List ℕ}
    (h : valid pool bad y = true) (e : sub x y = true) : valid pool bad x = true := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',← Bool.not_eq_true] at *
  exact ⟨sub_trans e h.1, fun b hb f => h.2 b hb (sub_trans f e)⟩

theorem bans_iff (win ov : Fin p → ℕ) (hb : ∀ i, x.testBit i = true → i < p) :
    (∀ b ∈ bans (labels win ov) ov, ¬ sub b x = true) ↔
    (∀ q : Fin p, x.testBit (ov q) = true → ¬ x.testBit (q.val+1+ov q) = true) ∧
    (∀ a k : ℕ, 0 < k → a + 2*k ≤ p →
      ¬∀ t < k, Joined (Ranks.known win) ov (a+t) (a+k+t) ∨
        (x.testBit (a+t) = true ∧ x.testBit (a+k+t) = true)) := by
  simp only [bans,List.mem_append,List.mem_filterMap,List.mem_finRange,true_and,
    List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · intro h
    constructor
    · intro q hq hj
      exact h _ (.inl ⟨q, if_pos (hb _ hj)⟩) (sub_or.mpr ⟨sub_pow.mpr hq,sub_pow.mpr hj⟩)
    · intro a k hk he ht
      obtain _|d := k
      · omega
      refine h _ (.inr ⟨d, by omega,a,by omega,rfl⟩) ?_
      simpa only [sub_block,labels_iff] using ht
  · rintro ⟨h,g⟩ b (⟨q,eq⟩|⟨d,hd,a,ha,rfl⟩)
    · split at eq
      · cases eq
        simpa only [pair,sub_or,sub_pow,not_and] using h q
      · contradiction
    · rw [sub_block]
      simp only [labels_iff]
      exact g a (d+1) (by omega) (by omega)

def group (p : ℕ) (c : ℕ → ℕ) (i : ℕ) := bits p (fun j => c i == c j)

/-- Keep the first occurrence of each class, in order of least position. -/
def groups (p pool : ℕ) (c : ℕ → ℕ) :=
  (((List.range p).filter pool.testBit).map (group p c)).reverse.dedup.reverse

theorem mem_groups {pool : ℕ} {c : ℕ → ℕ} :
    x ∈ groups p pool c ↔ ∃ i, (i < p ∧ pool.testBit i = true) ∧ group p c i = x := by
  simp [groups]

/-- Exclude the current class first. Only the include branch needs a new
validity check, since each forbidden pattern persists under inclusion. -/
def choices (v : ℕ → Bool) : List ℕ → List ℕ
  | [] => if v 0 then [0] else []
  | g :: gs =>
    let tail := choices v gs
    tail ++ tail.filterMap fun x => let y := g ||| x; if v y then some y else none

def part (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | g :: gs => if sub g x then g ||| part x gs else part x gs

theorem test_part (gs : List ℕ) : (part x gs).testBit i = true ↔
    ∃ g ∈ gs, sub g x = true ∧ g.testBit i = true := by
  induction gs with
  | nil => simp [part]
  | cons g gs ih =>
    by_cases h : sub g x = true <;> simp [part,h,Nat.testBit_or,ih]

theorem part_sub (gs : List ℕ) : sub (part x gs) x = true := by
  apply sub_iff.mpr
  intro i hi
  obtain ⟨g,_,h,e⟩ := (test_part gs).mp hi
  exact sub_iff.mp h i e

theorem mem_choices {v : ℕ → Bool} (gs : List ℕ)
    (h : ∀ b, sub b x = true → v b = true) : part x gs ∈ choices v gs := by
  induction gs with
  | nil => simp [part,choices,h 0 (by simp [sub_iff])]
  | cons g gs ih =>
    simp only [choices,List.mem_append,List.mem_filterMap]
    by_cases e : sub g x = true
    · right
      exact ⟨_,ih,by rw [part,if_pos e]; exact if_pos (h _ (sub_or.mpr ⟨e,part_sub gs⟩))⟩
    · left; rwa [part,if_neg e]

theorem choices_spec {v : ℕ → Bool} {gs : List ℕ} (h : x ∈ choices v gs) :
    v x = true ∧ ∀ i j, (∀ g ∈ gs, g.testBit i = true → g.testBit j = true) →
      x.testBit i = true → x.testBit j = true := by
  induction gs generalizing x with
  | nil =>
    simp only [choices] at h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      simp_all
    · contradiction
  | cons g gs ih =>
    simp only [choices,List.mem_append,List.mem_filterMap] at h
    rcases h with h|⟨b,h,e⟩
    · exact ⟨(ih h).1, fun i j a => (ih h).2 i j fun k hk => a k (List.mem_cons_of_mem _ hk)⟩
    · split at e
      · cases e
        refine ⟨by assumption,fun i j a => ?_⟩
        simp only [Nat.testBit_or,Bool.or_eq_true]
        exact Or.imp (a g (by simp)) ((ih h).2 i j fun k hk => a k (List.mem_cons_of_mem _ hk))
      · contradiction

def fresh (n : ℕ) (win ov : Fin p → ℕ) :=
  let c := labels win ov
  let pool := available n win
  let bad := (bans c ov).filter fun b => sub b pool
  choices (valid pool bad) (groups p pool c)

def old (win : Fin p → ℕ) (r : ℕ) := bits p (fun i => code win i == r)

/-- Packed actions in rank order. The length n counts real positions and
the width p includes padding. -/
def enumerate (n : ℕ) (win ov : Fin p → ℕ) : List (ℕ × ℕ) :=
  (1,old win 1) :: (2,old win 2) :: (fresh n win ov).map (fun b => (3,b))

theorem test_available {n : ℕ} {win : Fin p → ℕ} :
    (available n win).testBit i = true ↔ i < n ∧ ∃ hi : i < p, win ⟨i,hi⟩ = 3 := by
  by_cases hi : i < p <;> simp [available,test_bits,code,hi]

theorem test_unpack {m : Finset ℕ} (h : m ⊆ Finset.range p) :
    (pack p m).testBit i = true ↔ i ∈ m :=
  test_pack.trans ⟨And.right,fun hi => ⟨Finset.mem_range.mp (h hi),hi⟩⟩

theorem fresh_of_allowed {s : State p} {m : Finset ℕ}
    (h : Eligible s.n (Ranks.known s.win) s.ov m)
    (hw : ∀ i ∈ m, ∃ hi : i < p, s.win ⟨i,hi⟩ = 3) :
    pack p m ∈ fresh s.n s.win s.ov := by
  have hp : m ⊆ Finset.range p := fun i hi => Finset.mem_range.mpr (hw i hi).choose
  have hs : sub (pack p m) (available s.n s.win) = true := by
    apply sub_iff.mpr
    intro i hi
    have e := (test_unpack hp).mp hi
    exact test_available.mpr ⟨Finset.mem_range.mp (h.inside e),hw i e⟩
  have hv := valid_iff.mpr ⟨hs, (bans_iff s.win s.ov (fun _ h => (test_pack.mp h).1)).mpr
    (by simpa only [test_unpack hp] using And.intro h.mismatch h.blocks)⟩
  let gs := groups p (available s.n s.win) (labels s.win s.ov)
  have he : part (pack p m) gs = pack p m := by
    apply Nat.eq_of_testBit_eq
    intro i
    refine Bool.eq_iff_iff.mpr ⟨sub_iff.mp (part_sub _) _, fun hi => ?_⟩
    have ei := test_pack.mp hi
    refine (test_part _).mpr ⟨_,mem_groups.mpr ⟨i,⟨ei.1,sub_iff.mp hs _ hi⟩,rfl⟩,
      sub_iff.mpr ?_,test_bits _ |>.mpr ⟨ei.1,by simp⟩⟩
    intro j hj
    have ej := (test_bits _).mp hj
    exact (test_unpack hp).mpr ((h.closed i j ((labels_iff _ _).mp (beq_iff_eq.mp ej.2))).mp ei.2)
  rw [← he]
  exact mem_choices gs fun _ => valid_mono hv

theorem joined_lt {win ov : Fin p → ℕ} (h : Joined (Ranks.known win) ov i j) :
    i < p ↔ j < p := by
  induction h with
  | rel _ _ h => exact iff_of_true h.1 h.2.1
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem allowed_of_fresh {s : State p} (h : x ∈ fresh s.n s.win s.ov) :
    Allowed s (3,unpack p x) ∧ pack p (unpack p x) = x := by
  obtain ⟨hv,hc⟩ := choices_spec h
  obtain ⟨ha,hb⟩ := valid_iff.mp hv
  have hw := fun i hi => test_available.mp (sub_iff.mp ha i hi)
  have hp : ∀ i, x.testBit i = true → i < p := fun i hi => (hw i hi).2.choose
  have hu : ∀ i, i ∈ unpack p x ↔ x.testBit i = true := by
    intro i
    simp only [unpack,Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right, fun hi => ⟨hp i hi,hi⟩⟩
  obtain ⟨hm,hb⟩ := (bans_iff s.win s.ov hp).mp hb
  have hc' : ∀ i j, Joined (Ranks.known s.win) s.ov i j →
      x.testBit i = true → x.testBit j = true := by
    intro i j he
    apply hc
    intro g hg hi
    obtain ⟨u,_,rfl⟩ := mem_groups.mp hg
    obtain ⟨hi,hg⟩ := (test_bits _).mp hi
    exact (test_bits _).mpr ⟨(joined_lt he).mp hi,by rwa [← (labels_iff _ _).mpr he]⟩
  refine ⟨.inr ⟨rfl,?_,fun i hi => (hw i ((hu i).mp hi)).2⟩,?_⟩
  · refine ⟨fun {i} hi => Finset.mem_range.mpr (hw i ((hu i).mp hi)).1,?_,?_,?_,?_⟩
    · intro i j he
      rw [hu,hu]
      exact ⟨hc' i j he,hc' j i (.symm _ _ he)⟩
    · intro i hi hj
      have e := (hu (i+1)).mp hj
      have he := hp _ e
      apply hb i 1 (by omega) (by omega)
      intro t ht
      obtain rfl : t = 0 := by omega
      exact .inr ⟨(hu _).mp hi,e⟩
    · simpa only [hu] using hm
    · simpa only [hu] using hb
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff,test_pack,hu]
    exact ⟨And.right,fun hi => ⟨hp i hi,hi⟩⟩

theorem old_eq (win : Fin p → ℕ) (r : ℕ) :
    old win r = pack p (positionsOf win r) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff,test_pack]
  by_cases hi : i < p <;> simp [old,test_bits,code,positionsOf,hi]

theorem allowed_inside {s : State p} {a : Action} (h : Allowed s a) : a.2 ⊆ Finset.range p := by
  rcases h with ⟨_,e⟩ | ⟨_,_,hw⟩
  · rw [e]; exact Finset.filter_subset _ _
  · exact fun i hi => Finset.mem_range.mpr (hw i hi).choose

theorem enumerate_complete {s : State p} {a : Action} (h : Allowed s a) :
    (a.1,pack p a.2) ∈ enumerate s.n s.win s.ov := by
  simp only [enumerate, List.mem_cons, List.mem_map,old_eq]
  rcases h with ⟨h|h,e⟩ | ⟨h,e,hw⟩
  · left; rw [e,h]
  · right; left; rw [e,h]
  · exact .inr (.inr ⟨_,fresh_of_allowed (s:=s) e hw,by rw [h]⟩)

theorem enumerate_sound {s : State p} {b : ℕ × ℕ} (h : b ∈ enumerate s.n s.win s.ov) :
    Allowed s (b.1,unpack p b.2) ∧ pack p (unpack p b.2) = b.2 := by
  simp only [enumerate,List.mem_cons,List.mem_map,old_eq] at h
  rcases h with rfl|rfl|⟨x,hx,rfl⟩
  · dsimp
    unfold positionsOf; rw [unpack_pack (Finset.filter_subset _ _)]
    exact ⟨.inl ⟨.inl rfl,rfl⟩,rfl⟩
  · dsimp
    unfold positionsOf; rw [unpack_pack (Finset.filter_subset _ _)]
    exact ⟨.inl ⟨.inr rfl,rfl⟩,rfl⟩
  · exact allowed_of_fresh (s:=s) hx

theorem enumerate_iff {s : State p} {a : Action} :
    a ∈ (enumerate s.n s.win s.ov).map (fun b => (b.1,unpack p b.2)) ↔ Allowed s a := by
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact (enumerate_sound (s:=s) hb).1
  · intro h
    exact List.mem_map.mpr ⟨_,enumerate_complete h,by simp [unpack_pack (allowed_inside h)]⟩

theorem pack_disjoint {m n : Finset ℕ} (hm : m ⊆ Finset.range p) (hn : n ⊆ Finset.range p) :
    pack p m &&& pack p n = 0 ↔ Disjoint m n := by
  rw [Finset.disjoint_left]
  constructor
  · intro h i hi hj
    have e := congrArg (fun z : ℕ => z.testBit i) h
    simp [Nat.testBit_and, (test_unpack hm).mpr hi, (test_unpack hn).mpr hj] at e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff,Nat.testBit_and,Bool.and_eq_true,test_unpack hm,test_unpack hn]
    simp; exact @h i

theorem pair_iff {s : State p} {a b : Action} :
    Pair s a b ↔
      a.2 ⊆ Finset.range p ∧ b.2 ⊆ Finset.range p ∧
      (a.1,pack p a.2) ∈ enumerate s.n s.win s.ov ∧
      (b.1,pack p b.2) ∈ enumerate s.n s.win s.ov ∧
      pack p a.2 &&& pack p b.2 = 0 := by
  constructor
  · rintro ⟨ha,hb,h⟩
    exact ⟨allowed_inside ha,allowed_inside hb,enumerate_complete ha,enumerate_complete hb,
      (pack_disjoint (allowed_inside ha) (allowed_inside hb)).mpr h⟩
  · rintro ⟨ha,hb,ea,eb,h⟩
    exact ⟨by simpa only [unpack_pack ha] using (enumerate_sound (s:=s) ea).1,
      by simpa only [unpack_pack hb] using (enumerate_sound (s:=s) eb).1,
      (pack_disjoint ha hb).mp h⟩

end SquareFreeLists.MaskExec

namespace SquareFreeLists.Graph
open Finset SquareFreeLists.Pure Ranks
open scoped Classical

variable {p : ℕ} {α : Type} {w : List α} {x : α}

structure Closed (set : State p → Prop) : Prop where
  seed : ∀ {α : Type} (z : List α) (a : α), Good z → z.toFinset.card = 3 →
    3 ≤ z.length → z.length < p → a ∉ z → set (read p (z ++ [a]))
  next : ∀ s, set s → ∀ a, Allowed s a → Mask.Accepted s.ov a.2 →
    depth (go s a) < p → set (go s a)

theorem not_pure (hp : 5 ≤ p) (hg : Good w) (hf : FreshEdge (w ++ [x])) :
    ¬IsPure p (w ++ [x]) := by
  rintro (h|h)
  · have hs := snoc_suffix (ternarySuffix_spec w).suffix x
    exact nonfresh_iff.mpr ((card_le_card (subset_finset hs.subset)).trans h) hf
  have := (fresh_shape hg hf).size
  omega

theorem step_closed {set : State p → Prop} (cl : Closed set) (hp : 5 ≤ p)
    (hg : Good w) (hw : ¬IsPure p w → set (read p w)) (ht : passes p (w ++ [x]))
    (hm : ¬IsPure p (w ++ [x])) : set (read p (w ++ [x])) := by
  by_cases hc : IsPure p w
  · have hf : FreshEdge (w ++ [x]) := by
      by_contra hn
      exact hm (hc.snoc (nonfresh_iff.mp hn))
    obtain ⟨g,c,l,u,e⟩ := seed_shape hc hp hg hf
    rw [seed_read hc hg hf]
    exact cl.seed _ _ g c l u e
  cases w using List.reverseRecOn with
  | nil => exact (hc (Or.inl (by simp))).elim
  | append_singleton u z =>
    have hn : x ≠ z := by
      rintro rfl
      have ht' := ht.1 u [x] rfl (by simp)
      rw [List.length_singleton] at ht'
      omega
    have hs := (accepted hp hc hg x).mp ht
    have hd : depth (read p (u ++ [z] ++ [x])) < p := by
      rw [depth_read]
      have h : ¬ p ≤ (ternarySuffix (u ++ [z] ++ [x])).length := fun h => hm (Or.inr h)
      omega
    rw [← go_read p hg] at hd ⊢
    exact cl.next _ (hw hc) _ (allowed p hg hn) hs hd

theorem good_passes (p : ℕ) (hg : Good w) : passes p w := by
  refine ⟨?_,?_⟩
  · intro P X he hn
    exact (hg P X [] hn (by simpa using he)).elim
  · obtain ⟨l,h⟩ := (ternarySuffix_spec w).suffix
    exact Good.right (h.symm ▸ hg : Good (l ++ ternarySuffix w))

theorem coverage {set : State p → Prop} (cl : Closed set) (hp : 5 ≤ p)
    (hg : Good w) (hm : ¬IsPure p w) : set (read p w) := by
  induction w using List.reverseRecOn with
  | nil => exact (hm (Or.inl (by simp))).elim
  | append_singleton w x ih =>
    exact step_closed cl hp hg.left (ih hg.left) (good_passes _ hg) hm

theorem passing_coverage {set : State p → Prop} (cl : Closed set) (hp : 5 ≤ p)
    (hg : Good w) (ht : passes p (w ++ [x])) (hm : ¬IsPure p (w ++ [x])) :
    set (read p (w ++ [x])) :=
  step_closed cl hp hg (coverage cl hp hg) ht hm

end SquareFreeLists.Graph


namespace SquareFreeLists.Packed

variable {ι : Type}

/-- The outgoing list counts parallel edges with their full multiplicity. -/
def powers (succ : ι → List ι) (src : ι → ℕ) : ℕ → ι → ℕ
  | 0 => src
  | k+1 => fun i => ((succ i).map (powers succ src k)).sum

/-- The low place contains the coefficient of degree zero. -/
def pack (B : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, c => c 0 + B * pack B n (fun t => c (t+1))

def digit (B t x : ℕ) : ℕ := x / B^t % B

def readSlot (w t x : ℕ) : ℕ :=
  (x >>> (w * t)) &&& ((1 <<< w) - 1)

theorem readSlot_eq (w t x : ℕ) :
    readSlot w t x = digit (2^w) t x := by
  simp only [readSlot, digit, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.pow_mul]

theorem readLane (w width k a x : ℕ) :
    readSlot w a (readSlot (w * width) k x) =
      digit (2^w) a (digit ((2^w)^width) k x) := by
  rw [readSlot_eq, readSlot_eq, Nat.pow_mul]

variable {B n m : ℕ}

theorem pack_zero (B n : ℕ) : pack B n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pack, ih]

theorem pack_constTerm (B n a : ℕ) :
    pack B (n+1) (fun t => if t = 0 then a else 0) = a := by
  simp [pack, pack_zero]

theorem pack_add (B n : ℕ) (c d : ℕ → ℕ) :
    pack B n (fun t => c t + d t) = pack B n c + pack B n d := by
  induction n generalizing c d with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [ih (fun t => c (t+1)) (fun t => d (t+1)), Nat.mul_add]
    omega

theorem pack_sum (B n : ℕ) (l : List ι) (a : ℕ → ι → ℕ) :
    pack B n (fun t => (l.map (a t)).sum) =
      (l.map (fun i => pack B n (fun t => a t i))).sum := by
  induction l with
  | nil => simp [pack_zero]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [pack_add B n (fun t => a t i) (fun t => (l.map (a t)).sum), ih]

theorem pack_lt {c : ℕ → ℕ} (hc : ∀ t < n, c t < B) :
    pack B n c < B^n := by
  induction n generalizing c with
  | zero => simp [pack]
  | succ n ih =>
    have ht := ih (c := fun t => c (t+1)) (fun t h => hc _ (by omega))
    have hu := Nat.mul_le_mul_left B ht
    rw [Nat.mul_succ, ← pow_succ'] at hu
    rw [pack]
    have h0 := hc 0 (by omega)
    omega

theorem digit_pack {c : ℕ → ℕ} (hc : ∀ t < n, c t < B)
    {k : ℕ} (hk : k < n) : digit B k (pack B n c) = c k := by
  induction k generalizing n c with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit, pow_zero, Nat.div_one, pack, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (hc _ hk)
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h0 := hc 0 (by omega)
      have hb : 0 < B := by omega
      rw [digit, pow_succ', ← Nat.div_div_eq_div_mul, pack, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt h0, Nat.zero_add]
      exact ih (c := fun t => c (t+1)) (fun t h => hc _ (by omega)) (by omega)

theorem pack_prefix (B : ℕ) (c : ℕ → ℕ) (h : m ≤ n) :
    pack B n c ≡ pack B m c [MOD B^m] := by
  induction m generalizing n c with
  | zero => rw [pow_zero]; exact Nat.modEq_one
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [pack, pow_succ']
      exact ((ih (c := fun t => c (t+1)) (n := n) (by omega)).mul_left' B).add_left _

theorem sum_congr {x y : ι → ℕ} (h : ∀ i, x i ≡ y i [MOD m]) (l : List ι) :
    (l.map x).sum ≡ (l.map y).sum [MOD m] := by
  induction l with
  | nil => exact Nat.ModEq.refl _
  | cons i r ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i).add ih

/-- A source may inject a new coefficient at every degree. This also covers
the positive-part accumulator in the signed error estimate. -/
def trajectory (succ : ι → List ι) (inj : ℕ → ι → ℕ) : ℕ → ι → ℕ
  | 0 => inj 0
  | k+1 => fun i => inj (k+1) i + ((succ i).map (trajectory succ inj k)).sum

variable (succ : ι → List ι) (inj : ℕ → ι → ℕ)

theorem trajectory_row (B d : ℕ) (i : ι) :
    pack B (d+1) (fun t => trajectory succ inj t i) =
      pack B (d+1) (fun t => inj t i) +
        B * ((succ i).map (fun j => pack B d (fun t => trajectory succ inj t j))).sum := by
  simp only [pack]
  change inj 0 i + B * pack B d
    (fun t => inj (t+1) i + ((succ i).map (trajectory succ inj t)).sum) = _
  rw [pack_add B d (fun t => inj (t+1) i)
    (fun t => ((succ i).map (trajectory succ inj t)).sum),
    pack_sum B d (succ i) (trajectory succ inj), Nat.mul_add, Nat.add_assoc]

/-- A row equation for each vertex determines every stored degree. The
dependency graph may have cycles, as each graph step raises the degree. -/
theorem trajectory_mod (x : ι → ℕ)
    (rows : ∀ i, x i =
      (pack B n (fun k => inj k i) + B * ((succ i).map x).sum) % B^n)
    (h : m ≤ n) (i : ι) :
    x i ≡ pack B m (fun t => trajectory succ inj t i) [MOD B^m] := by
  induction m generalizing i with
  | zero => rw [pow_zero]; exact Nat.modEq_one
  | succ m ih =>
    have hrow : x i ≡ pack B n (fun k => inj k i) + B * ((succ i).map x).sum
        [MOD B^n] := by
      rw [rows i]
      exact Nat.mod_mod _ _
    apply (hrow.of_dvd (pow_dvd_pow B h)).trans
    rw [trajectory_row]
    apply (pack_prefix B (fun k => inj k i) h).add
    rw [pow_succ']
    exact (sum_congr (fun j => ih (by omega) j) (succ i)).mul_left' B

theorem trajectory_eq (x : ι → ℕ) (hb : 0 < B)
    (rows : ∀ i, x i =
      (pack B n (fun k => inj k i) + B * ((succ i).map x).sum) % B^n)
    (i : ι) (small : ∀ t < n, trajectory succ inj t i < B) :
    x i = pack B n (fun t => trajectory succ inj t i) := by
  apply (trajectory_mod succ inj x rows le_rfl i).eq_of_lt_of_lt _ (pack_lt small)
  rw [rows i]
  exact Nat.mod_lt _ (Nat.pow_pos hb)

theorem trajectory_digit (x : ι → ℕ) (hb : 0 < B)
    (rows : ∀ i, x i =
      (pack B n (fun k => inj k i) + B * ((succ i).map x).sum) % B^n)
    (i : ι) (small : ∀ t < n, trajectory succ inj t i < B)
    {k : ℕ} (hk : k < n) :
    digit B k (x i) = trajectory succ inj k i := by
  rw [trajectory_eq succ inj x hb rows i small]
  exact digit_pack small hk

/-- Independent sources may be interleaved at each degree. -/
theorem lanes (B width : ℕ) (data : ℕ → ℕ → ι → ℕ) (k : ℕ) (i : ι) :
    trajectory succ (fun t j => pack B width (fun a => data a t j)) k i =
      pack B width (fun a => trajectory succ (data a) k i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [trajectory]
    change _ = pack B width (fun a =>
      data a (k+1) i + ((succ i).map (trajectory succ (data a) k)).sum)
    rw [pack_add B width (fun a => data a (k+1) i)
          (fun a => ((succ i).map (trajectory succ (data a) k)).sum),
        pack_sum B width (succ i) (fun a => trajectory succ (data a) k)]
    have he := funext ih
    exact congrArg (fun r : ι → ℕ => pack B width (fun a => data a (k+1) i) +
      ((succ i).map r).sum) he

theorem lanes_digit (width : ℕ) (data : ℕ → ℕ → ι → ℕ) (x : ι → ℕ) (hb : 0 < B)
    (rows : ∀ i, x i =
      (pack (B^width) n (fun t => pack B width (fun a => data a t i)) +
        B^width * ((succ i).map x).sum) % (B^width)^n)
    (i : ι) (small : ∀ t < n, ∀ a < width, trajectory succ (data a) t i < B)
    {k a : ℕ} (hk : k < n) (ha : a < width) :
    digit B a (digit (B^width) k (x i)) = trajectory succ (data a) k i := by
  have hs : ∀ t < n, trajectory succ (fun u j => pack B width
      (fun c => data c u j)) t i < B^width := by
    intro t ht
    rw [lanes]
    exact pack_lt (small t ht)
  rw [trajectory_digit succ _ x (Nat.pow_pos hb) rows i hs hk, lanes]
  exact digit_pack (small k hk) ha

def initial (src : ι → ℕ) (k : ℕ) (i : ι) : ℕ :=
  if k = 0 then src i else 0

theorem initial_eq (src : ι → ℕ) (k : ℕ) (i : ι) :
    trajectory succ (initial src) k i = powers succ src k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [trajectory, initial, Nat.succ_ne_zero, if_false, Nat.zero_add,
      powers, funext ih]

theorem powers_digit (width : ℕ) (src : ℕ → ι → ℕ) (x : ι → ℕ) (hb : 0 < B)
    (rows : ∀ i, x i =
      (pack B width (fun a => src a i) + B^width * ((succ i).map x).sum) % (B^width)^n)
    (i : ι) (small : ∀ t < n, ∀ a < width, powers succ (src a) t i < B)
    {k a : ℕ} (hk : k < n) (ha : a < width) :
    digit B a (digit (B^width) k (x i)) = powers succ (src a) k i := by
  have he (j : ι) : pack (B^width) n
      (fun t => pack B width (fun p => initial (src p) t j)) =
      pack B width (fun p => src p j) := by
    cases n with
    | zero => omega
    | succ n =>
      rw [pack]
      have hz (t : ℕ) : pack B width (fun p => initial (src p) (t+1) j) = 0 := by
        simp [initial, pack_zero]
      simp only [hz, pack_zero, Nat.mul_zero, Nat.add_zero]
      rfl
  rw [← initial_eq]
  apply lanes_digit succ width (fun p => initial (src p)) x hb _ i _ hk ha
  · intro j
    rw [he j]
    exact rows j
  · intro t ht p hp
    rw [initial_eq]
    exact small t ht p hp

/-- Executable shift and mask for one packed row. -/
def bitRow (w width n seed : ℕ) (children : List ℕ) : ℕ :=
  (seed + (children.sum <<< (w * width))) &&& ((1 <<< (w * width * n)) - 1)

theorem bitRow_eq (w width n seed : ℕ) (children : List ℕ) :
    bitRow w width n seed children =
      (seed + (2^w)^width * children.sum) % ((2^w)^width)^n := by
  simp only [bitRow, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
    ← Nat.pow_mul]
  rw [Nat.mul_comm children.sum]

/-- If the tag lies beyond the stored columns, the row has no source. -/
def source (tag : ι → ℕ) (a : ℕ) (i : ι) : ℕ := if a = tag i then 1 else 0

def seed (w width tag : ℕ) : ℕ := if tag < width then 1 <<< (w * tag) else 0

theorem pack_single (B width c : ℕ) :
    pack B width (fun a => if a = c then 1 else 0) =
      if c < width then B^c else 0 := by
  induction width generalizing c with
  | zero => simp [pack]
  | succ width ih =>
    cases c with
    | zero => simp [pack, pack_zero]
    | succ c =>
      simp only [pack, Nat.zero_ne_add_one, if_false, Nat.zero_add, Nat.succ.injEq,
        Nat.succ_lt_succ_iff, ih, pow_succ']
      split <;> simp

theorem pack_source (w width : ℕ) (tag : ι → ℕ) (i : ι) :
    pack (2^w) width (fun a => source tag a i) = seed w width (tag i) := by
  simp only [seed, source, pack_single, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]

theorem sum_bound {x y : ι → ℕ} {r s : ℕ} (h : ∀ i, r * x i ≤ s * y i)
    (l : List ι) : r * (l.map x).sum ≤ s * (l.map y).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h i) ih

/-- A single integer weight per vertex certifies all degrees up to T. -/
theorem powers_bound (src f : ι → ℕ) (h₀ : ∀ i, src i ≤ f i)
    (hf : ∀ i, 3 * ((succ i).map f).sum ≤ 4 * f i)
    {t T : ℕ} (ht : t ≤ T) (i : ι) : 3^T * powers succ src t i ≤ 4^T * f i := by
  induction t generalizing T i with
  | zero => exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (h₀ i)
  | succ t ih =>
    cases T with
    | zero => omega
    | succ T =>
      have hs := sum_bound (fun j => ih (T := T) (by omega) j) (succ i)
      rw [powers, pow_succ', pow_succ', Nat.mul_assoc, Nat.mul_assoc]
      apply (Nat.mul_le_mul_left 3 hs).trans
      rw [Nat.mul_left_comm 3, Nat.mul_left_comm 4]
      exact Nat.mul_le_mul_left _ (hf i)

theorem powers_small (src f : ι → ℕ) (h₀ : ∀ i, src i ≤ f i)
    (hf : ∀ i, 3 * ((succ i).map f).sum ≤ 4 * f i)
    {t T : ℕ} (ht : t ≤ T) (i : ι) (budget : 4^T * f i < 3^T * B) :
    powers succ src t i < B := by
  by_contra h
  have hi := Nat.mul_le_mul_left (3^T) (Nat.le_of_not_lt h)
  exact Nat.not_lt_of_ge (hi.trans (powers_bound succ src f h₀ hf ht i)) budget

theorem q18_budget : 4^113 * 255 < 3^113 * 2^56 := by decide

/-- A single zero check compares all supplied rows with recomputed values. -/
def mismatch (value supplied : ι → ℕ) (cut : List ι) (z : ℕ := 0) : ℕ :=
  cut.foldl (fun y i => y ||| (supplied i ^^^ value i)) z

theorem mismatch_zero (value supplied : ι → ℕ) (cut : List ι) (z : ℕ)
    (h : mismatch value supplied cut z = 0) :
    z = 0 ∧ ∀ i ∈ cut, supplied i = value i := by
  induction cut generalizing z with
  | nil => exact ⟨h, by simp⟩
  | cons i l ih =>
    obtain ⟨hy, hl⟩ := ih (z ||| (supplied i ^^^ value i)) h
    obtain ⟨ha, hb⟩ := Nat.or_eq_zero_iff.mp hy
    refine ⟨ha, fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact xor_eq_zero_iff.mp hb
    · exact hl j hj

variable [DecidableEq ι]

def splice (value supplied : ι → ℕ) (cut : List ι) (i : ι) : ℕ :=
  if i ∈ cut then supplied i else value i

theorem splice_eq (value supplied : ι → ℕ) (cut : List ι)
    (h : mismatch value supplied cut = 0) : splice value supplied cut = value := by
  funext i
  unfold splice
  split
  · exact (mismatch_zero value supplied cut 0 h).2 i ‹_›
  · rfl

/-- After substituting the supplied cut rows the other dependencies can be
evaluated in any topological order. Soundness needs only the resulting
equations and a single check on the supplied rows. -/
theorem checked_power (w width T : ℕ) (tag value supplied : ι → ℕ) (cut : List ι)
    (rows : ∀ i, value i = bitRow w width (T+1) (seed w width (tag i))
      ((succ i).map (splice value supplied cut)))
    (check : mismatch value supplied cut = 0)
    (f : ι → ℕ) (fpos : ∀ i, 1 ≤ f i)
    (hf : ∀ i, 3 * ((succ i).map f).sum ≤ 4 * f i)
    (i : ι) (budget : 4^T * f i < 3^T * 2^w)
    {k a : ℕ} (hk : k ≤ T) (ha : a < width) :
    digit (2^w) a (digit ((2^w)^width) k (value i)) = powers succ (source tag a) k i := by
  rw [splice_eq value supplied cut check] at rows
  apply powers_digit succ width (source tag) value (Nat.pow_pos (by decide)) _ i _
    (Nat.lt_succ_of_le hk) ha
  · intro j
    rw [rows j, bitRow_eq, pack_source]
  · intro t ht b _
    apply powers_small succ (source tag b) f _ hf (Nat.le_of_lt_succ ht) i budget
    intro j
    unfold source
    split
    · exact fpos j
    · exact Nat.zero_le _

end SquareFreeLists.Packed

namespace SquareFreeLists.Q18
open SquareFreeLists.Packed

variable {α : Type}

def tableNode (k : ℕ) (left right : ℕ → α) (i : ℕ) : α :=
  if i < k then left i else right i

def tabulate {n : ℕ} [NeZero n] (f : Fin n → α) : List α :=
  (List.range' 0 n).map (fun i => f (Fin.ofNat n i))

theorem tabulate_injective {n : ℕ} [NeZero n] {f g : Fin n → α}
    (h : tabulate f = tabulate g) : f = g := by
  funext i
  have hi : i.val ∈ List.range' 0 n := List.mem_range'.mpr ⟨i.val, i.isLt, by simp⟩
  have he := List.map_inj_left.mp h i.val hi
  have hx : Fin.ofNat n i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact (congrArg f hx.symm).trans (he.trans (congrArg g hx))

def validity {ι : Type} (succ : ι → List ι) (f : ι → ℕ) (i : ι) : Bool :=
  decide (1 ≤ f i) && decide (3 * ((succ i).map f).sum ≤ 4 * f i)

theorem validity_sound {ι : Type} {succ : ι → List ι} {f : ι → ℕ}
    (h : validity succ f = (fun _ => true)) (i : ι) :
    1 ≤ f i ∧ 3 * ((succ i).map f).sum ≤ 4 * f i := by
  have he := congrFun h i
  simpa [validity] using he

end SquareFreeLists.Q18

namespace SquareFreeLists.GraphExec
open Graph Packed

/-- The first 26 bits hold the rank window, the next 52 the overlaps.
Both use the newest position first. Length occupies the high bits. -/
def decode (b : ℕ) : State 13 :=
  ⟨b / 4^13 / 16^13, fun i => readSlot 2 i.val (b % 4^13),
    fun i => readSlot 4 i.val (b / 4^13 % 16^13)⟩

def extend (f : Fin 13 → ℕ) (i : ℕ) := if h : i < 13 then f ⟨i,h⟩ else 0

def encode (s : State 13) :=
  pack 4 13 (extend s.win) + 4^13 * (pack 16 13 (extend s.ov) + 16^13 * s.n)

def Fits (s : State 13) := (∀ i, s.win i < 4) ∧ (∀ i, s.ov i < 16)

theorem fits_decode (b : ℕ) : Fits (decode b) := by
  constructor <;> intro i <;> simp only [decode,readSlot_eq,digit] <;> exact Nat.mod_lt _ (by decide)

theorem decode_encode {s : State 13} (h : Fits s) : decode (encode s) = s := by
  have hw : ∀ i < 13, extend s.win i < 4 := fun i hi => by
    simpa [extend,hi] using h.1 ⟨i,hi⟩
  have ho : ∀ i < 13, extend s.ov i < 16 := fun i hi => by
    simpa [extend,hi] using h.2 ⟨i,hi⟩
  simp only [decode,encode,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _
    (show 0 < 4^13 by decide),Nat.add_mul_div_left _ _ (show 0 < 16^13 by decide),
    Nat.div_eq_of_lt (pack_lt hw), Nat.div_eq_of_lt (pack_lt ho),Nat.zero_add,
    Nat.mod_eq_of_lt (pack_lt hw),Nat.mod_eq_of_lt (pack_lt ho)]
  congr
  · funext i
    rw [readSlot_eq,show 2^2 = (4 : ℕ) by rfl,digit_pack hw i.isLt]; simp [extend]
  · funext i
    rw [readSlot_eq,show 2^4 = (16 : ℕ) by rfl,digit_pack ho i.isLt]; simp [extend]

theorem recover {B : ℕ} (hb : 0 < B) (n x : ℕ) (hx : x < B^n)
    (f : ℕ → ℕ) (hf : ∀ i < n, f i = digit B i x) : pack B n f = x := by
  induction n generalizing f x with
  | zero =>
    rw [pow_zero] at hx
    simp [pack,show x = 0 by omega]
  | succ n ih =>
    have ht : x / B < B^n := (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [←pow_succ])
    have e := ih (x/B) ht (fun t => f (t+1)) (by
      intro i hi
      rw [hf (i+1) (by omega),digit,digit,pow_succ',Nat.div_div_eq_div_mul])
    rw [pack,e,hf 0 (by omega),digit,pow_zero,Nat.div_one,Nat.mod_add_div]

theorem encode_decode (b : ℕ) : encode (decode b) = b := by
  have hw : pack 4 13 (extend (decode b).win) = b % 4^13 :=
    recover (by decide) _ _ (Nat.mod_lt _ (by decide)) _ (by
      intro i hi; simp only [extend,dif_pos hi,decode,readSlot_eq]; rfl)
  have ho : pack 16 13 (extend (decode b).ov) = b / 4^13 % 16^13 :=
    recover (by decide) _ _ (Nat.mod_lt _ (by decide)) _ (by
      intro i hi; simp only [extend,dif_pos hi,decode,readSlot_eq]; rfl)
  rw [encode,hw,ho]
  simp only [decode,Nat.mod_add_div]

/-- Scan low rank digits until the first outsider. -/
def scan : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, w => if w % 4 < 3 then scan k (w / 4) + 1 else 0

theorem scan_le (k w : ℕ) : scan k w ≤ k := by
  induction k generalizing w with
  | zero => simp [scan]
  | succ k ih => rw [scan]; split <;> have := ih (w/4) <;> omega

theorem lt_scan (i k w : ℕ) :
    i < scan k w ↔ i < k ∧ ∀ j ≤ i, digit 4 j w < 3 := by
  induction k generalizing i w with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan]
    have he : digit 4 0 w = w % 4 := by simp [digit]
    split
    next h =>
      cases i with
      | zero => simp [he,h]
      | succ i =>
        rw [Nat.succ_lt_succ_iff,ih,Nat.succ_lt_succ_iff]
        have e : ∀ j, digit 4 (j+1) w = digit 4 j (w / 4) := by
          intro j; rw [digit,digit,pow_succ',Nat.div_div_eq_div_mul]
        exact and_congr_right fun _ => ⟨fun a j hj => by
          cases j with
          | zero => rwa [he]
          | succ j => exact (e j).symm ▸ a j (by omega),
          fun a j hj => by rw [← e]; exact a _ (by omega)⟩
    next h =>
      exact iff_of_false (by omega) (fun g => h (he ▸ g.2 0 (by omega)))

def depthCode (b : ℕ) := scan 13 (b % 4^13)

theorem depth_eq (b : ℕ) : depth (decode b) = depthCode b := by
  unfold depth depthCode
  rw [← Finset.card_range (scan 13 (b % 4^13))]
  congr 1
  ext i
  rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,lt_scan]
  simp only [decode,readSlot_eq]
  exact and_congr_right fun hi => ⟨fun h j hj => h ⟨j,by omega⟩ hj,
    fun h j hj => h j.val hj⟩

theorem digit_and (x y w i : ℕ) :
    digit (2^w) i (x &&& y) = digit (2^w) i x &&& digit (2^w) i y := by
  simp only [← readSlot_eq,readSlot]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and,Nat.testBit_shiftRight]
  cases (x.testBit (w*i+j)) <;> cases (y.testBit (w*i+j)) <;> simp

/-- One whole digit of ones for each selected position. -/
def spread (B : ℕ) (u : ℕ → Bool) := pack B 13 (fun i => if u i then B-1 else 0)

theorem masked (w : ℕ) (u : ℕ → Bool) {f : ℕ → ℕ} (hf : ∀ i < 13, f i < 2^w) :
    pack (2^w) 13 f &&& spread (2^w) u =
      pack (2^w) 13 (fun i => if u i then f i else 0) := by
  have hh : 0 < (2:ℕ)^w := Nat.pow_pos (by decide)
  symm
  refine recover hh _ _ (lt_of_le_of_lt Nat.and_le_left (pack_lt hf)) _ ?_
  intro i hi
  rw [digit_and,digit_pack hf hi,spread,digit_pack (fun j _ => by split <;> omega) hi]
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (hf i hi)]
  · simp

def windowBase (s : State 13) (r : ℕ) := pack 4 13 (extend (Ranks.advance s.win r ∅))
def overlapBase (s : State 13) := pack 16 13 (fun i => (extend s.ov i + 1) % 16)

def clearWindow (m : ℕ) := spread 4 fun i => !(m.testBit (i-1))
def keepOverlap (m : ℕ) := spread 16 m.testBit

def permit (s : State 13) := MaskExec.bits 13 (fun i => decide (extend s.ov i < i))
def accept (s : State 13) (m : ℕ) := MaskExec.sub m (permit s)

/-- Each row has only three possible pre-shifted windows and one incremented
overlap vector. Apply the actual occurrence mask with two bitwise operations. -/
def step (s : State 13) (r m : ℕ) :=
  (windowBase s r &&& clearWindow m) +
    4^13 * ((overlapBase s &&& keepOverlap m) + 16^13 * min 13 (s.n+1))

def action (a : Action) := (a.1,MaskExec.pack 13 a.2)

theorem accept_iff {s : State 13} {a : Action} (ha : Allowed s a) :
    accept s (action a).2 = true ↔ Mask.Accepted s.ov a.2 := by
  simp only [accept,action,MaskExec.sub_iff,MaskExec.test_unpack (MaskExec.allowed_inside ha),
    permit,MaskExec.test_bits,decide_eq_true_eq,Mask.Accepted,Mask.update]
  constructor
  · intro h i
    split
    next hi =>
      have e := (h i hi).2
      simpa [extend] using e
    · omega
  · intro h i hi
    have he := Finset.mem_range.mp (MaskExec.allowed_inside ha hi)
    exact ⟨he,by simpa [extend,he,hi] using h ⟨i,he⟩⟩

theorem rank_bound {s : State 13} {a : Action} (ha : Allowed s a) : a.1 ≤ 3 := by
  rcases ha with ⟨h,_⟩|⟨h,_⟩ <;> omega

theorem advance_bound {s : State 13} {r : ℕ} (hs : Fits s) (hr : r ≤ 3)
    (m : Finset ℕ) (i : Fin 13) : Ranks.advance s.win r m i < 4 := by
  simp only [Ranks.advance,Ranks.move]
  split
  · decide
  next h =>
    have := hs.1 ⟨i.val-1,by omega⟩
    split_ifs <;> omega

theorem go_fits {s : State 13} {a : Action} (hs : Fits s) (ha : Allowed s a)
    (hc : Mask.Accepted s.ov a.2) : Fits (go s a) := by
  refine ⟨advance_bound hs (rank_bound ha) _,fun i => ?_⟩
  change Mask.update s.ov a.2 i < 16
  have := hc i
  omega

theorem step_eq {s : State 13} {a : Action} (hs : Fits s) (ha : Allowed s a)
    (hc : Mask.Accepted s.ov a.2) :
    step s a.1 (action a).2 = encode (go s a) := by
  have hw : ∀ i < 13, extend (Ranks.advance s.win a.1 ∅) i < 2^2 := fun i hi => by
    simpa [extend,hi] using advance_bound hs (rank_bound ha) ∅ ⟨i,hi⟩
  have ho : ∀ i < 13, (extend s.ov i + 1) % 16 < 2^4 :=
    fun _ _ => Nat.mod_lt _ (by decide)
  have hp := MaskExec.allowed_inside ha
  have w : windowBase s a.1 &&& clearWindow (action a).2 =
      pack 4 13 (extend (go s a).win) := by
    refine (masked 2 _ hw).trans ?_
    apply congrArg (pack 4 13)
    funext i
    by_cases hi : i < 13
    · by_cases hm : i-1 ∈ a.2
      · have e := (MaskExec.test_unpack hp).mpr hm
        simp [action,extend,hi,go,Ranks.advance,Ranks.move,hm,e]
      · have e := mt (MaskExec.test_unpack hp).mp hm
        simp [action,extend,hi,go,Ranks.advance,Ranks.move,hm,e]
    · simp [extend,hi]
  have o : overlapBase s &&& keepOverlap (action a).2 =
      pack 16 13 (extend (go s a).ov) := by
    refine (masked 4 _ ho).trans ?_
    apply congrArg (pack 16 13)
    funext i
    by_cases hi : i < 13
    · simp only [action,MaskExec.test_unpack hp,extend,dif_pos hi,go,Mask.update]
      split
      next hm =>
        apply Nat.mod_eq_of_lt
        have he := (go_fits hs ha hc).2 ⟨i,hi⟩
        simpa [go,Mask.update,hm] using he
      · rfl
    · simp [action,MaskExec.test_pack,extend,hi]
  rw [step,w,o]
  rfl

theorem decode_step {s : State 13} {a : Action} (hs : Fits s) (ha : Allowed s a)
    (hc : Mask.Accepted s.ov a.2) : decode (step s a.1 (action a).2) = go s a := by
  rw [step_eq hs ha hc,decode_encode (go_fits hs ha hc)]

/-- Candidate targets use the local zero-based ordinal in the unfiltered
action list, including rejected and pure actions. Lookup may use any directory.
Its result is checked against the stored index on every row. -/
structure Table where
  count : ℕ
  state : ℕ → ℕ
  target : ℕ → ℕ → ℕ
  lookup : ℕ → ℕ

namespace Table

def atRow (T : Table) (i : ℕ) := decode (T.state i)

def contains (T : Table) (s : State 13) := ∃ i < T.count, T.atRow i = s

def gid (T : Table) [NeZero T.count] (s : State 13) : Fin T.count :=
  Fin.ofNat _ (T.lookup (encode s))

def actions (T : Table) (i : ℕ) :=
  let s := T.atRow i
  MaskExec.enumerate s.n s.win s.ov

def edge (T : Table) (i k : ℕ) (a : ℕ × ℕ) :=
  let s := T.atRow i
  if accept s a.2 then
    let b := step s a.1 a.2
    if depthCode b < 13 then
      let j := T.target i k
      decide (j < T.count) && (T.state j == b)
    else true
  else true

def row (T : Table) (i : ℕ) :=
  (T.lookup (T.state i) == i) &&
    (T.actions i).zipIdx.all (fun e => T.edge i e.2 e.1)

def Verified (T : Table) := ∀ i < T.count, T.row i = true

def chunk (T : Table) (start len : ℕ) := (List.range' start len).all T.row

variable {T : Table} {i k : ℕ} {a : Action}

theorem chunk_iff {start len : ℕ} :
    T.chunk start len = true ↔ ∀ i, start ≤ i → i < start+len → T.row i = true := by
  rw [chunk,List.all_eq_true]
  constructor
  · intro h i hi hu
    exact h i (List.mem_range'.mpr ⟨i-start, by omega, by simp; omega⟩)
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hi
    simp only [one_mul]
    exact h _ (by omega) (by omega)

theorem split_chunk {start m n : ℕ} (a : T.chunk start m = true)
    (b : T.chunk (start+m) n = true) : T.chunk start (m+n) = true := by
  rw [chunk_iff] at *
  intro i hi hu
  by_cases h : i < start+m
  · exact a i hi h
  · exact b i (by omega) (by omega)

theorem verified_of_chunk (h : T.chunk 0 T.count = true) : T.Verified :=
  fun i hi => chunk_iff.mp h i (Nat.zero_le _) (by omega)

theorem gid_atRow [NeZero T.count] (h : T.Verified) (hi : i < T.count) :
    T.gid (T.atRow i) = ⟨i,hi⟩ := by
  have hr := h i hi
  simp only [row,Bool.and_eq_true,beq_iff_eq] at hr
  have e := hr.1
  apply Fin.ext
  rw [gid,atRow,encode_decode,e]
  exact Nat.mod_eq_of_lt hi

theorem atRow_gid [NeZero T.count] (h : T.Verified) {s : State 13} (hs : T.contains s) :
    T.atRow (T.gid s).val = s := by
  obtain ⟨i,hi,rfl⟩ := hs
  rw [gid_atRow h hi]

theorem action_index (ha : Allowed (T.atRow i) a) :
    ∃ k : ℕ, (T.actions i)[k]? = some (action a) :=
  List.mem_iff_getElem?.mp (MaskExec.enumerate_complete ha)

theorem target_eq (h : T.Verified) (hi : i < T.count)
    (ha : Allowed (T.atRow i) a) (hk : (T.actions i)[k]? = some (action a))
    (hc : Mask.Accepted (T.atRow i).ov a.2) (hd : depth (go (T.atRow i) a) < 13) :
    T.target i k < T.count ∧ T.atRow (T.target i k) = go (T.atRow i) a := by
  have hr := h i hi
  simp only [row,Bool.and_eq_true] at hr
  have he : T.edge i k (action a) = true :=
    List.all_eq_true.mp hr.2 (action a,k) (List.mem_zipIdx_iff_getElem?.mpr hk)
  have hs : Fits (T.atRow i) := fits_decode _
  have hg := decode_step hs ha hc
  rw [← hg,depth_eq] at hd
  simp only [edge,if_pos ((accept_iff ha).mpr hc),show (action a).1 = a.1 by rfl,
    if_pos hd,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at he
  exact ⟨he.1, (congrArg decode he.2).trans hg⟩

theorem target_gid [NeZero T.count] (h : T.Verified) (hi : i < T.count)
    (ha : Allowed (T.atRow i) a) (hk : (T.actions i)[k]? = some (action a))
    (hc : Mask.Accepted (T.atRow i).ov a.2) (hd : depth (go (T.atRow i) a) < 13) :
    (T.gid (go (T.atRow i) a)).val = T.target i k := by
  obtain ⟨hj,hg⟩ := target_eq h hi ha hk hc hd
  rw [← hg,gid_atRow h hj]

open scoped Classical

theorem closed (h : T.Verified)
    (seed : ∀ {α : Type} (z : List α) (a : α), Good z → z.toFinset.card = 3 →
      3 ≤ z.length → z.length < 13 → a ∉ z → T.contains (read 13 (z ++ [a]))) :
    Closed T.contains := by
  refine ⟨seed,?_⟩
  rintro _ ⟨i,hi,rfl⟩ a ha hc hd
  obtain ⟨k,hk⟩ := action_index ha
  exact ⟨_,target_eq h hi ha hk hc hd⟩

end Table
end SquareFreeLists.GraphExec

namespace SquareFreeLists.Graph
open Finset SquareFreeLists.Pure Ranks Certificate Scaling
open scoped Classical

variable {α ι : Type} {w : List α} {x : α} (D : Data α ι)

structure Tariff where
  d : PriceCode.Table
  r : PriceCode.Table

variable (F : Tariff)

structure Priced : Prop where
  cut : 16 ≤ D.scales.cut
  d : ∀ s hs, PriceCode.Covers s D.beta (D.prices s hs).d F.d
  r : ∀ s hs, PriceCode.Covers s D.beta (D.prices s hs).R F.r

def rate (j : ℕ) : ℕ :=
  if j = 4 ∨ j = 5 then 0 else if j = 6 then 70000 else if j = 9 then 64000 else 75000

theorem rate_eq (j : ℕ) : rate13 j = (rate j : ℝ) / 1000000 := by
  unfold rate13 rate
  split_ifs <;> norm_num

def initial (s : State 13) (k : ℕ) : ℕ :=
  if 14 ≤ k then PriceCode.tag F.d F.r s.n s.win else 0

def renewal (k : ℕ) (enabled : Prop) [Decidable enabled] : ℕ :=
  if enabled then rate k else 0

def units (W k : ℕ) : ℕ := roundFee k W 1000000

noncomputable def seedCharge (s : State 13) (k W : ℕ) : ℕ :=
  units W (initial F s k + renewal k (s.n = 13 ∧ 3 ≤ k))

noncomputable def actionCharge (s : State 13) (a : Action) (k W : ℕ) : ℕ :=
  if a.1 = 3 then
    units W (initial F (go s a) k) + units W (renewal k (s.n = 13 ∧ 16 ≤ k + depth s))
  else 0

theorem rate_min {c : ℕ} (hc : 16 ≤ c) (j : ℕ) : rate (min j c) = rate j := by
  unfold rate
  split_ifs <;> omega

theorem first_le (h : Priced D F) (hg : Good w) (x : α) (j : ℕ) :
    first D (w ++ [x]) j ≤
      (initial F (read 13 (w ++ [x])) (min j D.scales.cut) : ℝ) / 1000000 * D.scales.W j := by
  have hc := h.cut
  have hw := D.scales.hW j
  unfold first
  split
  · rename_i ht
    obtain ⟨hf,hj,hs⟩ := ht
    rw [initial, if_pos (by omega : 14 ≤ min j D.scales.cut)]
    refine max_le ?_ (by positivity)
    rw [mul_comm (D.scales.W j)]
    exact mul_le_mul_of_nonneg_right
      (PriceCode.value_le_tag _ (h.d _ hs) (h.r _ hs) rfl hs hf (by simpa)) hw.le
  · positivity

theorem echo_le {c : ℕ} (hc : 16 ≤ c) (j : ℕ) (v : List α)
    (enabled : Prop) [Decidable enabled]
    (trigger : 13 < v.dropLast.length → 3 ≤ j →
      16 ≤ j + (ternarySuffix v.dropLast).length → enabled) :
    echoBudget (v.length+j) 13 D.scales.W rate13 v ≤
      (renewal (min j c) enabled : ℝ) / 1000000 * D.scales.W j := by
  have := D.scales.hW j
  rw [echoBudget,Nat.add_sub_cancel_left]
  split
  · rename_i h
    rw [renewal, if_pos (trigger h.2.1 h.2.2.1 h.2.2.2),rate_min hc,rate_eq]
  · positivity

theorem min_weight (s : Scales) (j : ℕ) :
    weightUnits s (min j s.cut) = weightUnits s j := by
  by_cases h : j < s.cut
  · rw [min_eq_left h.le]
  rw [min_eq_right (not_lt.mp h),weightUnits,weightUnits,if_neg (lt_irrefl _),if_neg h]

theorem seed_le (h : Priced D F) (hg : Good w) (x : α) (j : ℕ) :
    bill D (w ++ [x]) j ≤
      (seedCharge F (read 13 (w ++ [x])) (min j D.scales.cut)
        (weightUnits D.scales (min j D.scales.cut)) : ℝ) * unit D.scales j := by
  have hc := h.cut
  unfold bill seedCharge units
  rw [min_weight]
  have ht := echo_le D hc j (w ++ [x])
    ((read 13 (w ++ [x])).n = 13 ∧ 3 ≤ min j D.scales.cut) (by
      simp only [read,List.dropLast_concat,List.length_append,List.length_singleton]
      omega)
  apply (add_le_add (first_le D F h hg x j) ht).trans
  rw [← add_mul]
  exact fees_joint D.scales j _ _ (by decide : 0 < 1000000) le_rfl le_rfl

theorem action_le (h : Priced D F) (hu : ¬IsPure 13 w) (hg : Good w) (x : α) (j : ℕ) :
    bill D (w ++ [x]) j ≤
      (actionCharge F (read 13 w) (seen 13 w x) (min j D.scales.cut)
        (weightUnits D.scales (min j D.scales.cut)) : ℝ) * unit D.scales j := by
  unfold actionCharge
  by_cases hf : FreshEdge (w ++ [x])
  · have hc := h.cut
    rw [if_pos ((fresh hu x).mp hf),go_read _ hg,min_weight]
    have ht := echo_le D hc j (w ++ [x])
      ((read 13 w).n = 13 ∧ 16 ≤ min j D.scales.cut + depth (read 13 w)) (by
        have hl : ¬13 ≤ (ternarySuffix w).length := fun h => hu (Or.inr h)
        rw [depth_read,List.dropLast_concat]
        simp only [read]
        omega)
    unfold bill
    apply (add_le_add (first_le D F h hg x j) ht).trans
    rw [← add_mul]
    exact fees_separate D.scales j _ _ (by decide : 0 < 1000000) le_rfl le_rfl
  rw [if_neg (mt (fresh hu x).mpr hf),free D hf,Nat.cast_zero,zero_mul]

end SquareFreeLists.Graph


namespace SquareFreeLists.Canonical
open Reversal LongError Finset
variable {ι : Type} {b n : ℕ} {s t : List Letter} {x y : Letter}

/-- Graphs use lists, so three equal edges at the empty word count three times. -/
noncomputable def transfer (succ : ι → List ι) : Module.End ℝ (ι → ℝ) where
  toFun f i := ((succ i).map f).sum
  map_add' f g := by
    funext i
    change ((succ i).map (f+g)).sum = ((succ i).map f).sum + ((succ i).map g).sum
    induction succ i with
    | nil => simp
    | cons x l ih => simp only [List.map_cons,List.sum_cons,Pi.add_apply,ih]; ring
  map_smul' c f := by
    funext i
    change ((succ i).map (c • f)).sum = c * ((succ i).map f).sum
    induction succ i with
    | nil => simp
    | cons x l ih => simp only [List.map_cons,List.sum_cons,Pi.smul_apply,smul_eq_mul,ih,mul_add]

theorem transfer_apply (succ : ι → List ι) (f : ι → ℝ) (i : ι) :
    transfer succ f i = ((succ i).map f).sum := rfl

theorem transfer_mono (succ : ι → List ι) : Monotone (transfer succ) := by
  intro f g h i
  rw [transfer_apply,transfer_apply]
  induction succ i with
  | nil => exact le_rfl
  | cons x l ih => exact add_le_add (h x) ih

/-- Cast any exact natural recurrence, including one produced by packing. -/
theorem transfer_cast (succ : ι → List ι) (src : ι → ℕ) (r : ℕ → ι → ℕ)
    (h0 : r 0 = src) (hs : ∀ n i, r (n+1) i = ((succ i).map (r n)).sum)
    (k : ℕ) (i : ι) : (transfer succ ^ k) (fun j => (src j : ℝ)) i = (r k i : ℝ) := by
  induction k generalizing i with
  | zero => rw [h0,pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,transfer_apply,hs]
    induction succ i with
    | nil => simp
    | cons x l ht => simp only [List.map_cons,List.sum_cons,ih,ht,Nat.cast_add]

/-- If the first two distinct digits are x,y, send them to 0,1 and the
remaining digit to 2. The default y=x is harmless on a constant word. -/
def digit (x y z : Letter) : Letter :=
  if z = x then 0 else if z = y then 1 else 2

def second (x : Letter) : List Letter → Letter
  | [] => x
  | z :: v => if z = x then second x v else z

def canon : List Letter → List Letter
  | [] => []
  | x :: v => (x :: v).map (digit x (second x v))

theorem second_eq (h : second x s = x) : ∀ z ∈ s, z = x := by
  induction s with
  | nil => simp
  | cons z v ih =>
    by_cases hz : z = x
    · subst z
      simp [second] at h
      simpa using ih h
    simp [second,hz] at h

theorem second_map (π : Relabel) (x : Letter) (v : List Letter) :
    second (π x) (v.map π) = π (second x v) := by
  induction v with
  | nil => rfl
  | cons z v ih => simp [second,ih,apply_ite π]

theorem canon_map (π : Relabel) (v : List Letter) : canon (v.map π) = canon v := by
  cases v with
  | nil => rfl
  | cons x v =>
    simp only [List.map_cons,canon,second_map,List.map_map,List.cons.injEq]
    constructor
    · simp [digit]
    apply List.map_inj_left.mpr
    intro z _
    simp [digit]

theorem canon_perm (v : List Letter) : ∃ π : Relabel, canon v = v.map π := by
  cases v with
  | nil => exact ⟨Equiv.refl _,rfl⟩
  | cons x v =>
    by_cases hy : second x v = x
    · refine ⟨Equiv.swap x 0,List.map_inj_left.mpr ?_⟩
      intro z hz
      have h : z = x := (List.mem_cons.mp hz).elim id (second_eq hy z)
      simp [h,digit]
    have hinj : ∀ a c : Letter, c ≠ a → ∀ z z' : Letter,
        digit a c z = digit a c z' → z = z' := by decide
    exact ⟨Equiv.ofBijective (digit x (second x v))
      (Finite.injective_iff_bijective.mp (fun z z' => hinj x _ hy z z')),rfl⟩

theorem canon_eq : canon s = canon t ↔ ∃ π : Relabel, s.map π = t := by
  constructor
  · intro h
    obtain ⟨π,hπ⟩ := canon_perm s
    obtain ⟨τ,hτ⟩ := canon_perm t
    refine ⟨π.trans τ.symm,?_⟩
    rw [hπ,hτ] at h
    simpa [List.map_map,Function.comp_def] using congrArg (List.map τ.symm) h
  rintro ⟨π,rfl⟩
  exact (canon_map π _).symm

theorem length_canon (v : List Letter) : (canon v).length = v.length := by
  obtain ⟨π,hπ⟩ := canon_perm v
  rw [hπ,List.length_map]

theorem second_append (h : second x s ≠ x) (t : List Letter) :
    second x (s ++ t) = second x s := by
  induction s with
  | nil => exact (h rfl).elim
  | cons z v ih =>
    by_cases hz : z = x
    · simpa [second,hz] using ih (by simpa [second,hz] using h)
    simp [second,hz]

theorem canon_take (k : ℕ) (v : List Letter) : canon (v.take k) = (canon v).take k := by
  match k,v with
  | 0,_ => simp [canon]
  | _+1,[] => simp [canon]
  | n+1,x :: v =>
    rw [List.take_succ_cons,canon,canon,← List.map_take,List.take_succ_cons]
    apply List.map_inj_left.mpr
    intro z hz
    by_cases h : second x (v.take n) = x
    · have he : z = x := (List.mem_cons.mp hz).elim id (second_eq h z)
      simp [he,digit]
    have eq := second_append h (v.drop n)
    rw [List.take_append_drop] at eq
    rw [eq]

theorem orbit_iff : OrbitPrefix s t ↔ canon s = (canon t).take s.length := by
  rw [← canon_take,canon_eq]
  unfold OrbitPrefix
  simp only [List.prefix_iff_eq_take,List.length_map]

/-- A concrete, decidable state representation. The first list is newest
first, the second holds the b matches for offsets 1 through b. -/
abbrev Code := List Letter × List ℕ

def project {b : ℕ} (q : State Letter b) : Code := (canon q.1,List.ofFn q.2)

def marks (z : Letter) : List Letter → List ℕ → List ℕ
  | _, [] => []
  | [], _ :: r => 0 :: marks z [] r
  | x :: v, h :: r => (if x = z then h+1 else 0) :: marks z v r

def safeFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | i, h :: r => decide (h ≤ i) && safeFrom (i+1) r

def next (c : Code) (z : Letter) : Code :=
  (canon ((z :: c.1).take c.2.length),marks z c.1 c.2)

def edge (c : Code) (z : Letter) : Option Code :=
  let t := next c z
  if safeFrom 0 t.2 then some t else none

def children (c : Code) : List Code := [0,1,2].filterMap (edge c)

def empty (b : ℕ) : Code := ([],List.replicate b 0)

def tag (s : List Letter) (c : Code) : ℕ :=
  if canon s = c.1.take s.length then 1 else 0

theorem marks_ofFn (z : Letter) (v : List Letter) (r : Fin b → ℕ) :
    marks z v (List.ofFn r) = List.ofFn (fun i => if v[i.val]? = some z then r i + 1 else 0) := by
  induction b generalizing v with
  | zero => simp [marks]
  | succ b ih =>
    rw [List.ofFn_succ,List.ofFn_succ (f := fun i : Fin (b+1) =>
      if v[i.val]? = some z then r i + 1 else 0)]
    cases v with
    | nil => simp [marks,ih]
    | cons x v => simp [marks,ih]

theorem safe_ofFn (j : ℕ) (r : Fin b → ℕ) :
    safeFrom j (List.ofFn r) = true ↔ ∀ i, r i ≤ j + i.val := by
  induction b generalizing j with
  | zero => simp [safeFrom]
  | succ b ih =>
    rw [List.ofFn_succ,safeFrom,Bool.and_eq_true,decide_eq_true_eq,ih,Fin.forall_fin_succ]
    simp [Nat.add_comm,Nat.add_left_comm]

theorem safe_iff (q : State Letter b) : safeFrom 0 (project q).2 = true ↔ Safe q := by
  rw [project,safe_ofFn]
  simp [Safe]

theorem next_eq (q : State Letter b) {π : Relabel} (hπ : canon q.1 = q.1.map π)
    (z : Letter) : next (project q) (π z) = project (advance q z) := by
  simp only [next,project,hπ,List.length_ofFn,advance,marks_ofFn]
  congr 1
  · rw [← List.map_cons,← List.map_take,canon_map]
  apply congrArg List.ofFn
  funext i
  rw [List.getElem?_map]
  cases q.1[i.val]? <;> simp

open scoped Classical

theorem edge_eq (q : State Letter b) {π : Relabel} (hπ : canon q.1 = q.1.map π)
    (z : Letter) : edge (project q) (π z) =
      if Safe (advance q z) then some (project (advance q z)) else none := by
  unfold edge
  dsimp only
  rw [next_eq q hπ]
  simp only [safe_iff]

theorem project_empty (b : ℕ) : project (memory b ([] : List Letter)) = empty b := by
  have hz (i : ℕ) : overlap ([] : List Letter) i = 0 := by
    by_contra! h
    obtain ⟨p,a,v,he,hv,ha⟩ := match_pos (Nat.pos_of_ne_zero h)
    simp at he
    simp [he,ha] at h
  simp [project,memory,hz,empty,canon,List.ofFn_const]

theorem project_tag (s : List Letter) (q : Node Letter b) :
    (tag s (project q.val) : ℝ) = indicator s q := by
  simp only [tag,project,indicator,orbit_iff]
  split <;> rename_i h <;> simp [h]

private theorem sum_three (g : Letter → ℝ) :
    ∑ z, g z = g 0 + (g 1 + g 2) := by
  have he : (univ : Finset Letter) = {0,1,2} := by decide
  rw [he,sum_insert (by decide),sum_insert (by decide),sum_singleton]

def eval (f : Code → ℝ) : Option Code → ℝ
  | some t => f t
  | none => 0

private theorem sum_children (c : Code) (f : Code → ℝ) :
    transfer children f c = ∑ z : Letter, eval f (edge c z) := by
  have h (l : List Letter) : ((l.filterMap (edge c)).map f).sum =
      (l.map (fun z => eval f (edge c z))).sum := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      cases he : edge c z <;> simp [he,eval,ih]
  rw [transfer_apply,children,h,sum_three]
  simp

/-- Canonicalization commutes with a whole transfer step. The permutation
in the proof depends on the current state, and reindexes the three choices. -/
theorem intertwine (f : Code → ℝ) :
    transition Letter b (fun q => f (project q.val)) =
      fun q => transfer children f (project q.val) := by
  funext q
  obtain ⟨π,hπ⟩ := canon_perm q.val.1
  change (∑ z : Letter, if Safe (advance q.val z) then
    f (project (nodeOf (advance q.val z)).val) else 0) = transfer children f (project q.val)
  rw [sum_children,← Equiv.sum_comp π (fun z => eval f (edge (project q.val) z))]
  apply Finset.sum_congr rfl
  intro z _
  rw [edge_eq q.val hπ]
  by_cases h : Safe (advance q.val z)
  · have hreach := Reachable.step z q.property h
    simp [h,nodeOf,hreach,eval]
  simp [h,eval]

theorem powers (f : Code → ℝ) (n : ℕ) :
    (transition Letter b ^ n) (fun q => f (project q.val)) =
      fun q => (transfer children ^ n) f (project q.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ' (transfer children),Module.End.mul_apply,ih,intertwine]
    rfl

/-- A closure certificate. Descriptions need not be injective, and extra
unreachable vertices are allowed. Only the start and local edges are checked. -/
structure Closed (b : ℕ) (desc : ι → Code) (succ : ι → List ι) (root : ι) : Prop where
  start : desc root = empty b
  edges : ∀ i, (succ i).map desc = children (desc i)

variable {desc : ι → Code} {succ : ι → List ι} {root : ι}

theorem Closed.covers (h : Closed b desc succ root) (q : Node Letter b) :
    ∃ i, desc i = project q.val := by
  obtain ⟨q,hq⟩ := q
  change ∃ i, desc i = project q
  induction hq with
  | start => exact ⟨root,h.start.trans (project_empty b).symm⟩
  | @step v z _ hz ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨π,hπ⟩ := canon_perm v.1
    have hm : project (advance v z) ∈ (succ i).map desc := by
      rw [h.edges,hi,children,List.mem_filterMap]
      have all : ∀ a : Letter, a ∈ ([0,1,2] : List Letter) := by decide
      exact ⟨π z,all _,by rw [edge_eq v hπ,if_pos hz]⟩
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hm
    exact ⟨j,hj⟩

theorem Closed.pullback (h : Closed b desc succ root) (f : Code → ℝ) :
    transfer succ (fun i => f (desc i)) = fun i => transfer children f (desc i) := by
  funext i
  rw [transfer_apply,transfer_apply,← h.edges,List.map_map]
  rfl

theorem Closed.powers (h : Closed b desc succ root) (f : Code → ℝ) (n : ℕ) :
    (transfer succ ^ n) (fun i => f (desc i)) = fun i => (transfer children ^ n) f (desc i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ' (transfer children),Module.End.mul_apply,ih,h.pullback]
    rfl

/-- Every table power at a represented node is exactly a concrete power. -/
theorem Closed.aligned (h : Closed b desc succ root) {i : ι} {q : Node Letter b}
    (hi : desc i = project q.val) (f : Code → ℝ) (n : ℕ) :
    (transfer succ ^ n) (fun j => f (desc j)) i =
      (transition Letter b ^ n) (fun r => f (project r.val)) q := by
  rw [h.powers,Canonical.powers]
  exact congrArg ((transfer children ^ n) f) hi

theorem Closed.indicator_power (h : Closed b desc succ root) {i : ι} {q : Node Letter b}
    (hi : desc i = project q.val) (s : List Letter) (n : ℕ) :
    (transfer succ ^ n) (fun j => (tag s (desc j) : ℝ)) i =
      (transition Letter b ^ n) (indicator s) q := by
  have he := h.aligned hi (fun c => (tag s c : ℝ)) n
  simpa only [project_tag] using he

theorem Closed.root_eq (h : Closed b desc succ root) :
    desc root = project (state b ([] : List Letter)).val := by
  have hg : Good ([] : List Letter) := by intro r x t hx he; simp [hx] at he
  rw [state_good hg,project_empty,h.start]

/-- For example, before the first possible long rejection, the indicator
column at the distinguished start counts genuine square-free continuations. -/
theorem Closed.short (h : Closed b desc succ root) (hs : Two s)
    (hl : s.length ≤ b) (hn : n + s.length ≤ 2*b+1) :
    6 * F s n = (transfer succ ^ (n+s.length)) (fun j => (tag s (desc j) : ℝ)) root := by
  rw [h.indicator_power h.root_eq]
  exact short_count hs hl hn

/-- The two columns are the same function of the canonical code. This
relation can be composed through the entire signed certificate, including
coordinatewise truncation, even with a non-injective description table. -/
def Lift (desc : ι → Code) (x : ι → ℝ) (y : Node Letter b → ℝ) : Prop :=
  ∃ f : Code → ℝ, x = (fun i => f (desc i)) ∧ y = (fun q => f (project q.val))

variable {X X' : ι → ℝ} {Y Y' : Node Letter b → ℝ}

theorem Lift.eq (h : Lift desc X Y) {i : ι} {q : Node Letter b}
    (hi : desc i = project q.val) : X i = Y q := by
  obtain ⟨f,rfl,rfl⟩ := h
  exact congrArg f hi

theorem Lift.le (h : Lift desc X Y) (h' : Lift desc X' Y') (hc : Closed b desc succ root)
    (hle : X ≤ X') : Y ≤ Y' := by
  intro q
  obtain ⟨i,hi⟩ := hc.covers q
  rw [← h.eq hi,← h'.eq hi]
  exact hle _

theorem Lift.at_zero (h : Lift desc X Y) (hc : Closed b desc succ root) :
    row (state b) 0 Y = X root := by
  rw [Reversal.at_zero]
  exact (h.eq hc.root_eq).symm

theorem Lift.one : Lift desc (fun _ => 1) (fun _ : Node Letter b => 1) :=
  ⟨fun _ => 1,rfl,rfl⟩

theorem Lift.indicator (s : List Letter) :
    Lift desc (fun i => (tag s (desc i) : ℝ)) (Reversal.indicator s : Node Letter b → ℝ) :=
  ⟨fun c => (tag s c : ℝ),rfl,funext (fun q => (project_tag s q).symm)⟩

theorem Lift.smul (h : Lift desc X Y) (c : ℝ) : Lift desc (c • X) (c • Y) := by
  obtain ⟨f,rfl,rfl⟩ := h
  exact ⟨c • f,rfl,rfl⟩

theorem Lift.sub (h : Lift desc X Y) (h' : Lift desc X' Y') :
    Lift desc (X-X') (Y-Y') := by
  obtain ⟨f,rfl,rfl⟩ := h
  obtain ⟨g,rfl,rfl⟩ := h'
  exact ⟨f-g,rfl,rfl⟩

theorem Lift.neg (h : Lift desc X Y) : Lift desc (-X) (-Y) := by
  obtain ⟨f,rfl,rfl⟩ := h
  exact ⟨-f,rfl,rfl⟩

theorem Lift.plus (h : Lift desc X Y) : Lift desc (ternaryPlus X) (ternaryPlus Y) := by
  obtain ⟨f,rfl,rfl⟩ := h
  exact ⟨ternaryPlus f,rfl,rfl⟩

theorem Lift.power (h : Lift desc X Y) (hc : Closed b desc succ root) (k : ℕ) :
    Lift desc ((transfer succ ^ k) X) ((transition Letter b ^ k) Y) := by
  obtain ⟨f,rfl,rfl⟩ := h
  exact ⟨(transfer children ^ k) f,hc.powers f k,powers f k⟩

theorem Lift.add (h : Lift desc X Y) (h' : Lift desc X' Y') :
    Lift desc (X+X') (Y+Y') := by
  obtain ⟨f,rfl,rfl⟩ := h
  obtain ⟨g,rfl,rfl⟩ := h'
  exact ⟨f+g,rfl,rfl⟩

theorem Lift.zero : Lift desc 0 (0 : Node Letter b → ℝ) := ⟨0,rfl,rfl⟩

theorem Lift.accum {x : ℕ → ι → ℝ} {y : ℕ → Node Letter b → ℝ}
    (h : ∀ k, Lift desc (x k) (y k)) (hc : Closed b desc succ root) (p t : ℕ) :
    Lift desc (ternaryAccum (transfer succ) x p t)
      (ternaryAccum (transition Letter b) y p t) := by
  unfold ternaryAccum
  induction p with
  | zero => rw [sum_range_zero,sum_range_zero]; exact Lift.zero
  | succ p ih =>
    rw [sum_range_succ,sum_range_succ]
    apply ih.add
    split
    · exact (h p).plus.power hc (t-p)
    exact Lift.zero

theorem Lift.gap (hf : Lift desc X Y) (hI : Lift desc X' Y')
    (hc : Closed b desc succ root) (d : ℝ) (l k : ℕ) :
    Lift desc (ternaryGap (transfer succ) X X' d l k)
      (ternaryGap (transition Letter b) Y Y' d l k) := by
  unfold ternaryGap
  apply ((hI.power hc k).smul d).sub
  split
  · exact hf.power hc _
  exact Lift.zero

/-- Evaluation on the unrestricted graph paths. The finite comparisons below
only consult the time-zero row, where it agrees with the true word count. -/
noncomputable def freeRow (succ : ι → List ι) (root : ι) (n : ℕ) :
    (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (transfer succ ^ n) f root
  map_add' f g := by rw [map_add]; rfl
  map_smul' c f := by rw [map_smul]; rfl

variable {x : ℕ → ι → ℝ} {y : ℕ → Node Letter b → ℝ}
  {l K M T q : ℕ} {C d L H P N : ℝ}

theorem Lift.mainBound (hf : Lift desc X Y) (hg : ∀ k, Lift desc (x k) (y k))
    (hc : Closed b desc succ root)
    (h : TernaryMainBound (transfer succ) (freeRow succ root) X x l K M C) :
    TernaryMainBound (transition Letter b) (row (state b)) Y y l K M C := by
  refine ⟨h.nonneg,(hg _).le ((hf.power hc _).smul _) hc h.full,?_⟩
  intro j hj hm
  rw [(hg _).at_zero hc,(hf.power hc _).at_zero hc]
  exact h.early j hj hm

/-- q is the tail cutoff, which may exceed the automaton period b. -/
theorem Lift.errorBound (hf : Lift desc X Y) (hg : ∀ k, Lift desc (x k) (y k))
    (hc : Closed b desc succ root)
    (h : TernaryErrorBound (transfer succ) (freeRow succ root) X x q l M T P) :
    TernaryErrorBound (transition Letter b) (row (state b)) Y y q l M T P := by
  refine ⟨h.nonneg,(Lift.accum hg hc _ _).le ((hf.power hc _).smul _) hc h.full,?_⟩
  intro t ht ht'
  rw [(Lift.accum hg hc _ _).at_zero hc,(hf.power hc _).at_zero hc]
  exact h.early t ht ht'

/-- Transport all finite pointwise and empty-coordinate tests, including
both signed accumulated errors, to the original concrete automaton. -/
theorem Lift.certificate (hf : Lift desc X Y) (hI : Lift desc X' Y')
    (hc : Closed b desc succ root)
    (h : TernaryCertificate (transfer succ) (freeRow succ root) X X' q l K M T d L H P N) :
    TernaryCertificate (transition Letter b) (row (state b)) Y Y' q l K M T d L H P N := by
  have hg := hf.gap hI hc d l
  have hneg : ∀ k, Lift desc ((-ternaryGap (transfer succ) X X' d l) k)
      ((-ternaryGap (transition Letter b) Y Y' d l) k) := fun k => (hg k).neg
  exact ⟨hf.mainBound hneg hc h.lower,hf.mainBound hg hc h.upper,
    hf.errorBound hg hc h.positive,hf.errorBound hneg hc h.negative⟩

end SquareFreeLists.Canonical


namespace SquareFreeLists.Circular
open LongError Reversal Canonical Finset
open scoped Classical
variable {α : Type} {w x y : List α} {b n q r : ℕ}

/-- No shorter square can end at the first rejected position: the same
match would have ended one copy earlier in the valid prefix. -/
theorem minimal (hg : Good w.dropLast) (hq : Ends w q) (hr : Ends w r) (hpos : 0 < r) :
    q ≤ r := by
  obtain ⟨y,x,rfl,rfl⟩ := hq
  by_contra! h
  have hs := (match_eq hg h).mp (full_match.mpr hr)
  exact (not_lt_of_ge h.le) (good_pass (before hg (List.ne_nil_of_length_pos (by omega)))
    x.length r (full_match.mp hs) hpos)

theorem unique (hg : Good w.dropLast) (hq : Ends w q) (hr : Ends w r)
    (hq0 : 0 < q) (hr0 : 0 < r) : q = r :=
  le_antisymm (minimal hg hq hr hr0) (minimal hg hr hq hq0)

/-- The full observed state of a rejection depends only on the last copy. -/
theorem terminal_memory (hg : Good (y ++ x ++ x).dropLast) (hb : b < x.length) :
    memory b (y ++ x ++ x) = memory b x := by
  rw [memory_eq hg hb]
  apply Prod.ext
  · simp only [memory, List.reverse_append]
    rw [List.take_append_of_le_length (by simpa using hb.le)]
  · funext i
    change overlap _ _ = overlap _ _
    unfold overlap
    congr 1
    ext h
    simp only [mem_filter]
    refine and_congr_right fun _ => ⟨fun hm => ?_, match_of_tail y⟩
    exact match_in_tail hm (match_short hg (by have := i.isLt; omega) hm).le

/-- Circular roots, retaining all orientations for now. -/
noncomputable def circles (q : ℕ) : Finset (List Letter) :=
  (layer Letter q).filter (fun x => Good (x ++ x).dropLast)

noncomputable def roots (q : ℕ) : Finset (List Letter) :=
  (circles q).filter (fun x => canon x = x)

def seed (x : List Letter) : List Letter := (x ++ x).dropLast.reverse

theorem mem_circles {x : List Letter} :
    x ∈ circles q ↔ (x.length = q ∧ Good x) ∧ Good (x ++ x).dropLast := by
  simp only [circles, mem_filter, mem_layer]

theorem reverse_iff (u : List α) : Good u.reverse ↔ Good u :=
  ⟨fun h => by simpa using good_reverse h, good_reverse⟩

theorem parent_iff {x y : List Letter} (hx : x ≠ []) :
    Good (y ++ x ++ x).dropLast ↔ Good (seed x ++ y.reverse) := by
  rw [List.append_assoc, List.dropLast_append_of_ne_nil (by simp [hx] : x ++ x ≠ []),
    ← reverse_iff (y ++ (x ++ x).dropLast), List.reverse_append]
  rfl

theorem root_of_error {x y : List Letter} (hg : Good (y ++ x ++ x).dropLast)
    (hx : x ≠ []) : x ∈ circles x.length := by
  have g := (parent_iff hx).mp hg
  have h : Good (x ++ x).dropLast := by
    apply (reverse_iff _).mp
    intro p u t hu he
    exact g p u (t ++ y.reverse) hu (by unfold seed; rw [he]; simp [List.append_assoc])
  exact mem_circles.mpr ⟨⟨rfl,before h hx⟩,h⟩

/-- Rejections of length n in the b-period automaton. -/
noncomputable def errors (b n : ℕ) :=
  (stepped Letter b (n-1)).filter (fun w => ¬Good w)

private theorem mem_errors {w : List Letter} (hn : 0 < n) :
    w ∈ errors b n ↔ (w.length = n ∧ Good w.dropLast ∧ Pass b w) ∧ ¬Good w := by
  simp only [errors, mem_filter, mem_stepped, Nat.sub_add_cancel hn]

/-- Split the loss by its unique period. -/
theorem split_error (b : ℕ) (hn : 0 < n) (g : List Letter → ℝ) :
    ∑ w ∈ errors b n, g w =
      ∑ q ∈ Ioc b (n/2), ∑ w ∈ errors b n with Ends w q, g w := by
  simp only [sum_filter]
  rw [sum_comm (s := Ioc b (n/2))]
  apply sum_congr rfl
  intro w hw
  obtain ⟨⟨hl,hg,hp⟩,hbad⟩ := (mem_errors hn).mp hw
  obtain ⟨q,hq,he⟩ := witness hg hbad hp
  rw [hl] at hq
  rw [sum_eq_single_of_mem q hq, if_pos he]
  intro r hr hne
  refine if_neg (fun hr' => hne (unique hg hr' he ?_ ?_))
  · exact Nat.zero_lt_of_lt (mem_Ioc.mp hr).1
  · exact Nat.zero_lt_of_lt (mem_Ioc.mp hq).1

/-- At a fixed period, reversal turns the arbitrary legal left context into
a square-free extension of the reversed parent of the doubled root. -/
theorem period (hq : q ∈ Ioc b (n/2)) (f : Code → ℝ) :
    (∑ w ∈ errors b n with Ends w q, f (project (state b w).val)) =
      ∑ x ∈ circles q, F (seed x) (n-2*q) * f (project (memory b x)) := by
  obtain ⟨hb,hl⟩ := mem_Ioc.mp hq
  have hn : 0 < n := by omega
  let C (x : List Letter) := continuations (seed x) (n-2*q)
  have he (x : List Letter) : F (seed x) (n-2*q) * f (project (memory b x)) =
      ∑ _ ∈ C x, f (project (memory b x)) := by simp [C,F]
  simp_rw [he]
  rw [sum_sigma']
  symm
  apply sum_bij (fun z _ => z.2.reverse ++ z.1 ++ z.1)
  · rintro ⟨x,t⟩ ht
    obtain ⟨hm,ht⟩ := mem_sigma.mp ht
    obtain ⟨⟨hx,_⟩,_⟩ := mem_circles.mp hm
    obtain ⟨htl,hg⟩ := mem_continuations.mp ht
    change x.length = q at hx
    change t.length = n - 2*q at htl
    have hne : x ≠ [] := List.ne_nil_of_length_pos (by omega)
    have he : Ends (t.reverse ++ x ++ x) q := ⟨t.reverse,x,rfl,hx⟩
    have hpar : Good (t.reverse ++ x ++ x).dropLast :=
      (parent_iff hne).mpr (by simpa using hg)
    refine mem_filter.mpr ⟨(mem_errors hn).mpr ⟨⟨?_,hpar,?_⟩,?_⟩,he⟩
    · change (t.reverse ++ x ++ x).length = n
      simp only [List.length_append,List.length_reverse]; omega
    · intro r hr hr0
      exact hb.trans_le (minimal hpar he hr hr0)
    · exact fun h => h t.reverse x [] hne (by simp)
  · rintro ⟨x,t⟩ ht ⟨y,u⟩ hu h
    have hx := (mem_circles.mp (mem_sigma.mp ht).1).1.1
    have hy := (mem_circles.mp (mem_sigma.mp hu).1).1.1
    change t.reverse ++ x ++ x = u.reverse ++ y ++ y at h
    have ex := List.append_inj_right' h (hx.trans hy.symm)
    subst y
    have et := List.reverse_inj.mp (List.append_cancel_right (List.append_cancel_right h))
    subst u
    rfl
  · intro w hw
    obtain ⟨hm,y,x,rfl,hx⟩ := mem_filter.mp hw
    obtain ⟨⟨hlen,hg,_⟩,_⟩ := (mem_errors hn).mp hm
    have hne : x ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine ⟨⟨x,y.reverse⟩,mem_sigma.mpr ⟨?_,mem_continuations.mpr ⟨?_,(parent_iff hne).mp hg⟩⟩,?_⟩
    · exact hx ▸ root_of_error hg hne
    · simp only [List.length_append] at hlen
      rw [List.length_reverse]
      omega
    · simp
  · rintro ⟨x,t⟩ ht
    obtain ⟨hm,ht⟩ := mem_sigma.mp ht
    have hx := (mem_circles.mp hm).1.1
    have hg := (mem_continuations.mp ht).2
    change x.length = q at hx
    have hne : x ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hpar : Good (t.reverse ++ x ++ x).dropLast :=
      (parent_iff hne).mpr (by simpa using hg)
    change f (project (memory b x)) = f (project (state b (t.reverse ++ x ++ x)).val)
    have hm' := terminal_memory hpar (show b < x.length by omega)
    unfold state
    rw [hm']
    exact congrArg (fun s => f (project s)) (state_good (mem_circles.mp hm).1.2 b).symm

private theorem match_map {w : List Letter} (π : Relabel) (hm : ShiftMatch w q r) :
    ShiftMatch (w.map π) q r := by
  obtain ⟨p,a,v,rfl,rfl,rfl⟩ := hm
  exact ⟨p.map π,a.map π,v.map π,by simp,by simp,by simp⟩

theorem project_map (π : Relabel) (x : List Letter) (b : ℕ) :
    project (memory b (x.map π)) = project (memory b x) := by
  apply Prod.ext
  · change canon ((x.map π).reverse.take b) = canon (x.reverse.take b)
    rw [← List.map_reverse, ← List.map_take, canon_map]
  · apply congrArg List.ofFn
    funext i
    change overlap _ _ = overlap _ _
    unfold overlap
    congr 1
    ext h
    simp only [mem_filter]
    refine and_congr_right fun _ => ⟨fun hm => ?_, match_map π⟩
    simpa [List.map_map,Function.comp_def] using match_map π.symm hm

theorem seed_map (π : Relabel) (x : List Letter) :
    seed (x.map π) = (seed x).map π := by
  simp [seed,List.map_reverse]

theorem circles_map {x : List Letter} (π : Relabel) (h : x ∈ circles q) :
    x.map π ∈ circles q := by
  obtain ⟨⟨hx,hg⟩,hc⟩ := mem_circles.mp h
  refine mem_circles.mpr ⟨⟨by simpa,good_map π hg⟩,?_⟩
  apply (reverse_iff _).mp
  change Good (seed (x.map π))
  rw [seed_map]
  exact good_map π (good_reverse hc)

/-- Every canonical circular word has exactly six oriented representatives,
since its first two letters are distinct. -/
theorem orientations (hq : 2 ≤ q) (g : List Letter → ℝ)
    (hinv : ∀ (π : Relabel) x, g (x.map π) = g x) :
    (∑ x ∈ circles q, g x) = ∑ x ∈ roots q, 6 * g x := by
  have hc : (univ : Finset Relabel).card = 6 := by
    rw [card_univ,Fintype.card_perm]
    norm_num [Letter,Nat.factorial]
  have he (x : List Letter) : 6 * g x = ∑ _π : Relabel, g x := by simp [hc]
  simp_rw [he]
  rw [← sum_product']
  symm
  apply sum_bij (fun z _ => z.1.map z.2)
  · intro z hz
    exact circles_map _ (mem_filter.mp (mem_product.mp hz).1).1
  · rintro ⟨x,π⟩ hx ⟨y,τ⟩ hy he
    obtain ⟨hm,hx⟩ := mem_filter.mp (mem_product.mp hx).1
    have hy := (mem_filter.mp (mem_product.mp hy).1).2
    change x.map π = y.map τ at he
    have hxy : x = y := hx.symm.trans ((canon_map π x).symm.trans
      ((congrArg canon he).trans ((canon_map τ y).trans hy)))
    subst y
    have h := (mem_circles.mp hm).1
    have hp := perm_unique (two_of_good h.2 (hq.trans h.1.ge)) he
    subst τ
    rfl
  · intro x hx
    obtain ⟨π,hπ⟩ := canon_perm x
    refine ⟨(canon x, π.symm),mem_product.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,mem_univ _⟩,?_⟩
    · rw [hπ]
      exact circles_map _ hx
    · exact (congrArg canon hπ).trans (canon_map π x)
    · change (canon x).map π.symm = x
      rw [hπ]
      simp [List.map_map,Function.comp_def]
  · exact fun z _ => (hinv z.2 z.1).symm

/-- Exact first-rejection row for any positive overlap cutoff and any column
on the canonical state space. -/
theorem error (hb : 0 < b) (hn : 0 < n) (f : Code → ℝ) :
    ternaryError (transition Letter b) (row (state b)) n (fun u => f (project u.val)) =
      ∑ q ∈ Ioc b (n/2), ∑ x ∈ roots q,
        6 * F (seed x) (n-2*q) * f (project (memory b x)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [(transition_represents Letter b).loss]
  apply (split_error b hn (fun w => f (project (state b w).val))).trans
  apply sum_congr rfl
  intro q hq
  rw [period hq]
  have hq' := (mem_Ioc.mp hq).1
  rw [orientations (by omega : 2 ≤ q)]
  · simp only [mul_assoc]
  · intro π x
    rw [seed_map, F_relabel, project_map]

/-- The remaining color of two distinct letters. -/
def third (a z : Letter) : Letter :=
  if a ≠ 0 ∧ z ≠ 0 then 0 else if a ≠ 1 ∧ z ≠ 1 then 1 else 2

private theorem third_spec : ∀ a z u : Letter,
    a ≠ z → u ≠ third a z → u = a ∨ u = z := by decide

def forced (x : List Letter) : Letter := third (x.headD 0) (x.getLastD 0)

private theorem seed_split (a z : Letter) (r : List Letter) :
    seed (a :: r ++ [z]) = (r.reverse ++ [a]) ++ [z] ++ (r.reverse ++ [a]) := by
  unfold seed
  rw [← List.append_assoc,List.dropLast_concat]
  simp [List.append_assoc]

/-- A nonempty preceding context starts, in reverse order, with the third
color. The first color repeats the last letter of the seed. The last color
completes the original square in a shifted position. -/
theorem forced_step {x : List Letter} (hx : x ∈ circles q) (hq : 2 ≤ q) (k : ℕ) :
    F (seed x) (k+1) = F (seed x ++ [forced x]) k := by
  obtain ⟨⟨hl,_⟩,hg⟩ := mem_circles.mp hx
  cases x with
  | nil => simp at hl; omega
  | cons a t =>
    cases t using List.reverseRecOn with
    | nil => simp at hl; omega
    | append_singleton r z =>
      have he : a :: (r ++ [z]) = a :: r ++ [z] := rfl
      rw [he] at hg ⊢
      have hne : a ≠ z := by
        rintro rfl
        rw [← List.append_assoc,List.dropLast_concat] at hg
        exact hg (a :: r) [a] r (by simp) (by simp [List.append_assoc])
      have hf : forced (a :: r ++ [z]) = third a z := by
        simp [forced, List.getLastD]
      rw [F_step]
      apply sum_eq_single_of_mem _ (mem_univ _)
      intro u _ hu
      rw [hf] at hu
      apply F_bad
      rw [seed_split]
      intro h
      rcases third_spec a z u hne hu with rfl | rfl
      · exact h ((r.reverse ++ [u]) ++ [z] ++ r.reverse) [u] [] (by simp)
          (by simp [List.append_assoc])
      · exact h [] (r.reverse ++ [a] ++ [u]) [] (by simp)
          (by simp [List.append_assoc])

/-- Compare the two most recent blocks of length q, newest letter first. -/
def repeats (w : List Letter) (q : ℕ) : Bool :=
  w.reverse.take q == (w.reverse.drop q).take q

theorem repeats_iff {w : List Letter} (hle : 2*q ≤ w.length) :
    repeats w q = true ↔ Ends w q := by
  rw [repeats, beq_iff_eq]
  constructor
  · intro he
    let x := w.reverse.take q
    let t := (w.reverse.drop q).drop q
    have e : x ++ (x ++ t) = w.reverse := by
      have hd : x ++ t = w.reverse.drop q := by
        unfold x t
        rw [he,List.take_append_drop]
      rw [hd]
      exact List.take_append_drop q _
    refine ⟨t.reverse,x.reverse,?_,?_⟩
    · simpa using congrArg List.reverse e.symm
    · simp [x]; omega
  · rintro ⟨y,x,rfl,rfl⟩
    rw [List.reverse_append,List.reverse_append]
    have hl := List.length_reverse (as := x)
    rw [List.take_append_of_le_length hl.ge, List.drop_append_of_le_length hl.ge]
    rw [← hl,List.drop_length,List.nil_append,List.take_append_of_le_length le_rfl]

/-- Test only newly completed squares; the parent is already known valid. -/
def clear (w : List Letter) : Bool :=
  (List.range (w.length/2)).all fun j => !(repeats w (j+1))

theorem clear_iff {w : List Letter} (hg : Good w.dropLast) :
    clear w = true ↔ Good w := by
  rw [clear,List.all_eq_true]
  constructor
  · intro hc
    by_contra hb
    obtain ⟨q,hq,he⟩ := witness hg hb (show Pass 0 w from fun _ _ h => h)
    obtain ⟨hq,hbnd⟩ := mem_Ioc.mp hq
    have h := hc (q-1) (List.mem_range.mpr (by omega))
    have hr := (repeats_iff (w := w) (q := q) (by omega)).mpr he
    simp [Nat.sub_add_cancel hq, hr] at h
  · intro h j hj
    have hl := List.mem_range.mp hj
    by_cases ht : repeats w (j+1) = true
    · exact False.elim (Nat.lt_irrefl _ (good_pass h (j+1) (j+1)
        ((repeats_iff (by omega)).mp ht) (Nat.succ_pos _)))
    simp [ht]

theorem clear_snoc {s : List Letter} (hs : Good s) (a : Letter) :
    clear (s ++ [a]) = true ↔ Good (s ++ [a]) :=
  clear_iff (by simpa)

/-- Test an extension incrementally, stopping at its first invalid prefix. -/
def extend (s : List Letter) : List Letter → Bool
  | [] => true
  | a :: t => clear (s ++ [a]) && extend (s ++ [a]) t

theorem extend_iff {s : List Letter} (hs : Good s) (t : List Letter) :
    extend s t = true ↔ Good (s ++ t) := by
  induction t generalizing s with
  | nil => simpa [extend]
  | cons a t ih =>
    rw [extend,Bool.and_eq_true,clear_snoc hs]
    constructor
    · rintro ⟨hg,he⟩
      simpa using (ih hg).mp he
    · intro h
      have h' : Good ((s ++ [a]) ++ t) := by simpa
      have hg : Good (s ++ [a]) := by
        intro p x y hx he
        exact h' p x (y ++ t) hx (by rw [he,List.append_assoc (p ++ x ++ x)])
      exact ⟨hg,(ih hg).mpr h'⟩

/-- The canonical predicate can be checked at every step because it is
preserved by taking prefixes. No factorial-size relabeling search is used. -/
def shapes : ℕ → Finset (List Letter)
  | 0 => {[]}
  | k+1 =>
    (shapes k).biUnion fun s =>
      ((univ : Finset Letter).image fun a => s ++ [a]).filter
        fun t => canon t = t ∧ clear t = true

theorem mem_shapes {x : List Letter} :
    x ∈ shapes q ↔ x.length = q ∧ Good x ∧ canon x = x := by
  induction q generalizing x with
  | zero =>
    simp only [shapes,mem_singleton,List.length_eq_zero_iff]
    exact ⟨by rintro rfl; exact ⟨rfl,fun p x y hx he => by simp [hx] at he,rfl⟩,
      And.left⟩
  | succ q ih =>
    rw [shapes,mem_biUnion]
    constructor
    · rintro ⟨s,hs,ht⟩
      obtain ⟨hmem,hcan,hclr⟩ := mem_filter.mp ht
      obtain ⟨a,_,rfl⟩ := mem_image.mp hmem
      obtain ⟨hl,hg,_⟩ := ih.mp hs
      exact ⟨by simp [hl],(clear_snoc hg a).mp hclr,hcan⟩
    · rintro ⟨hl,hg,hcan⟩
      cases x using List.reverseRecOn with
      | nil => simp at hl
      | append_singleton s a =>
        have hg' := good_prev hg
        have hc := canon_take s.length (s ++ [a])
        rw [hcan,List.take_append_of_le_length le_rfl,List.take_length] at hc
        exact ⟨s,ih.mpr ⟨by simpa using hl,hg',hc⟩,mem_filter.mpr
          ⟨mem_image.mpr ⟨a,mem_univ _,rfl⟩,hcan,(clear_snoc hg' a).mpr hg⟩⟩

def enumerate (q : ℕ) : Finset (List Letter) :=
  (shapes q).filter fun x => extend x x.dropLast = true

theorem enumerate_eq (hq : 0 < q) : enumerate q = roots q := by
  ext x
  simp only [enumerate,roots,mem_filter,mem_shapes,mem_circles]
  by_cases hl : x.length = q
  · have hx := List.ne_nil_of_length_pos (show 0 < x.length by omega)
    rw [List.dropLast_append_of_ne_nil hx]
    by_cases hg : Good x
    · simp [extend_iff hg, hl, hg, and_comm]
    · simp [hg]
  · simp [hl]

/-- Exact finite extension count for a known valid history. -/
def countFrom (s : List Letter) : ℕ → ℕ
  | 0 => 1
  | k+1 => ∑ a : Letter, if clear (s ++ [a]) then countFrom (s ++ [a]) k else 0

theorem countFrom_eq {s : List Letter} (hs : Good s) (k : ℕ) :
    (countFrom s k : ℝ) = F s k := by
  induction k generalizing s with
  | zero => simp [countFrom,F_zero hs]
  | succ k ih =>
    rw [countFrom, Nat.cast_sum, F_step]
    refine sum_congr rfl fun a _ => ?_
    split
    · rename_i hc
      exact ih ((clear_snoc hs a).mp hc)
    · rename_i hc
      rw [F_bad (mt (clear_snoc hs a).mpr hc), Nat.cast_zero]

/-- The only possible first step in the reverse tree is tested before the DFS. -/
def mass (x : List Letter) : ℕ → ℕ
  | 0 => 1
  | k+1 => if clear (seed x ++ [forced x]) then countFrom (seed x ++ [forced x]) k else 0

theorem mass_eq {x : List Letter} (hx : x ∈ circles q) (hq : 2 ≤ q) (k : ℕ) :
    (mass x k : ℝ) = F (seed x) k := by
  have hs : Good (seed x) := good_reverse (mem_circles.mp hx).2
  cases k with
  | zero => simp [mass,F_zero hs]
  | succ k =>
    rw [mass,forced_step hx hq]
    split
    · rename_i hc
      exact countFrom_eq ((clear_snoc hs _).mp hc) _
    · rename_i hc
      rw [F_bad (mt (clear_snoc hs _).mpr hc), Nat.cast_zero]

/-- Entrywise error evaluation with executable canonical root enumeration
and natural extension counts. The state supplied to the column is the one
after a single copy of the root. -/
theorem error_finite (hb : 0 < b) (hn : 0 < n) (f : Code → ℝ) :
    ternaryError (transition Letter b) (row (state b)) n (fun u => f (project u.val)) =
      ∑ q ∈ Ioc b (n/2), ∑ x ∈ enumerate q,
        6 * (mass x (n-2*q) : ℝ) * f (project (memory b x)) := by
  rw [error hb hn]
  refine sum_congr rfl fun q hq => ?_
  have hh := (mem_Ioc.mp hq).1
  rw [enumerate_eq (by omega : 0 < q)]
  refine sum_congr rfl fun x hx => ?_
  rw [mass_eq (q := q) (mem_filter.mp hx).1 (by omega)]

/-- This concrete copy of the transition uses the decidable letter equality,
so that root codes may be computed without constructing proof-carrying nodes. -/
def run (b : ℕ) (x : List Letter) : State Letter b :=
  x.foldl (fun s a => ((a :: s.1).take b,
    fun i : Fin b => if s.1[i.val]? = some a then s.2 i + 1 else 0))
    ([],fun _ => 0)

theorem run_eq {x : List Letter} (hg : Good x) (b : ℕ) : run b x = memory b x := by
  induction x using List.reverseRecOn with
  | nil =>
    have hz (i : ℕ) : overlap ([] : List Letter) i = 0 := by
      by_contra! h
      obtain ⟨p,a,v,he,hv,ha⟩ := match_pos (Nat.pos_of_ne_zero h)
      simp at he
      simp [he,ha] at h
    simp [run,memory,hz]
  | append_singleton x z ih =>
    have hx := good_prev hg
    rw [memory_snoc (good_pass hx b),← ih hx]
    unfold run advance
    rw [List.foldl_append]
    apply Prod.ext
    · rfl
    · funext i
      simp only [List.foldl_cons,List.foldl_nil]
      split <;> simp_all

variable {ι : Type} {desc : ι → Code} {succ : ι → List ι} {root : ι}

def loss (loc : Code → ι) (b n : ℕ) (col : ι → ℕ) : ℕ :=
  ∑ q ∈ Ioc b (n/2), ∑ x ∈ enumerate q,
    6 * mass x (n-2*q) * col (loc (project (run b x)))

/-- A lookup only needs to be correct on reachable states. -/
def Locates (b : ℕ) (desc : ι → Code) (loc : Code → ι) : Prop :=
  ∀ u : Node Letter b, desc (loc (project u.val)) = project u.val

theorem loss_eq {loc : Code → ι} (hl : Locates b desc loc)
    (hb : 0 < b) (hn : 0 < n) {col : ι → ℕ} {f : Node Letter b → ℝ}
    (hy : Lift desc (fun i => (col i : ℝ)) f) :
    ternaryError (transition Letter b) (row (state b)) n f = (loss loc b n col : ℝ) := by
  obtain ⟨g,he,rfl⟩ := hy
  rw [error_finite hb hn, loss, Nat.cast_sum]
  apply sum_congr rfl
  intro q hq
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro x hx
  have hh := (mem_Ioc.mp hq).1
  rw [enumerate_eq (by omega : 0 < q)] at hx
  have hg := (mem_circles.mp (mem_filter.mp hx).1).1.2
  have heq := hl (state b x)
  rw [state_good hg] at heq
  rw [Nat.cast_mul,Nat.cast_mul,run_eq hg,congrFun he,heq]
  norm_num

/-- Exact finite transfer with first rejections subtracted. A single checked
successor recurrence suffices, even when several error terms are nonzero. -/
theorem exact_row {loc : Code → ι} (h : Closed b desc succ root) (hl : Locates b desc loc)
    (hb : 0 < b) (n : ℕ) (r : ℕ → ι → ℕ) (f : Node Letter b → ℝ)
    (h0 : Lift desc (fun i => (r 0 i : ℝ)) f)
    (hs : ∀ k i, r (k+1) i = ((succ i).map (r k)).sum) :
    row (state b) n f = (r n root : ℝ) -
      (∑ j ∈ range n, loss loc b (n-j) (r j) : ℕ) := by
  have lift (j : ℕ) : Lift desc (fun i => (r j i : ℝ)) ((transition Letter b ^ j) f) := by
    have hh := h0.power h j
    have eq : (transfer succ ^ j) (fun i => (r 0 i : ℝ)) = fun i => (r j i : ℝ) :=
      funext (transfer_cast succ (r 0) r rfl hs j)
    rwa [eq] at hh
  rw [ternary_unroll _ _ _ n n le_rfl,Nat.sub_self,(lift n).at_zero h,Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  exact loss_eq hl hb (Nat.sub_pos_of_lt (mem_range.mp hj)) (lift j)

/-- For a history with two distinct symbols, the exact table identity
includes the factor six from the orbit of the reversed history. -/
theorem exact_count {loc : Code → ι} (h : Closed b desc succ root) (hl : Locates b desc loc)
    (hb : 0 < b) {s : List Letter} (ht : Two s) (hlen : s.length ≤ b) (k : ℕ)
    (r : ℕ → ι → ℕ) (h0 : r 0 = fun i => tag s (desc i))
    (hs : ∀ j i, r (j+1) i = ((succ i).map (r j)).sum) :
    6 * F s k = (r (k+s.length) root : ℝ) -
      (∑ j ∈ range (k+s.length), loss loc b (k+s.length-j) (r j) : ℕ) := by
  rw [reversal ht hlen]
  exact exact_row h hl hb _ r _ (by rw [h0]; exact Lift.indicator s) hs

/-- No first rejection occurs through length 2b+1, even on a signed column.
At b=18 this covers all short histories with total length through 37. -/
theorem loss_free (hn : 0 < n) (hsmall : n ≤ 2*b+1) (f : Node Letter b → ℝ) :
    ternaryError (transition Letter b) (row (state b)) n f = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [(transition_represents Letter b).loss]
  apply (split_error b hn (fun w => f (state b w))).trans
  rw [Ioc_eq_empty_of_le (by omega),sum_empty]

/-- The scalar powers on a checked graph represent the constant terminal column. -/
theorem all_paths (h : Closed b desc succ root) (k : ℕ) :
    Lift desc (fun i => (Packed.powers succ (fun _ => 1) k i : ℝ))
      ((transition Letter b ^ k) (fun _ => 1)) := by
  have he := funext (transfer_cast succ (fun _ => 1) (Packed.powers succ (fun _ => 1))
    rfl (fun _ _ => rfl) k)
  simp only [Nat.cast_one] at he
  rw [← he]
  exact Lift.one.power h k

/-- Initial weighted genuine rows need no circular subtraction. -/
theorem initial_weight (h : Closed b desc succ root) (k : ℕ) (hsmall : n ≤ 2*b+1) :
    row (state b) n ((transition Letter b ^ k) (fun _ => 1)) =
      (Packed.powers succ (fun _ => 1) (n+k) root : ℝ) := by
  rw [ternary_unroll _ _ _ n n le_rfl, Nat.sub_self]
  have hzero : ∑ j ∈ range n, ternaryError (transition Letter b) (row (state b)) (n-j)
      ((transition Letter b ^ j) ((transition Letter b ^ k) (fun _ => 1))) = 0 := by
    refine sum_eq_zero fun j hj => loss_free (Nat.sub_pos_of_lt (mem_range.mp hj)) (by omega) _
  rw [hzero, sub_zero]
  have he := (all_paths h (n+k)).at_zero h
  rw [pow_add,Module.End.mul_apply] at he
  exact he

end SquareFreeLists.Circular


namespace SquareFreeLists.Transport
open Canonical Reversal SquareFreeLists.Pure Finset
open scoped Classical
variable {α ι : Type} {s u : List α} {v : List Letter} {j : ℕ}

/-- Forward canonical labels. The default outside the ternary domain is
never used when evaluating a reference count. -/
noncomputable def key (s : List α) : List Letter :=
  if h : s.toFinset.card ≤ 3 then canon (s.map (exists_label h).choose) else []

theorem key_eq {e : α → Letter} (he : Label s e) : key s = canon (s.map e) := by
  rw [key,dif_pos he.small]
  obtain ⟨π,hπ⟩ := (exists_label he.small).choose_spec.perm he
  apply canon_eq.mpr
  exact ⟨π,by rw [List.map_map]; exact List.map_inj_left.mpr hπ⟩

theorem key_label (hs : s.toFinset.card ≤ 3) : ∃ e, Label s e ∧ key s = s.map e := by
  obtain ⟨d,hd⟩ := exists_label hs
  obtain ⟨π,hπ⟩ := canon_perm (s.map d)
  refine ⟨π ∘ d,?_,?_⟩
  · exact fun x hx y hy he => hd x hx y hy (π.injective he)
  rw [key_eq hd,hπ,List.map_map]

theorem key_length (hs : s.toFinset.card ≤ 3) : (key s).length = s.length := by
  obtain ⟨e,_,he⟩ := key_label hs
  rw [he,List.length_map]

theorem key_good (hs : s.toFinset.card ≤ 3) (hg : Good s) : Good (key s) := by
  obtain ⟨e,he,h⟩ := key_label hs
  rw [h]
  exact he.good hg

theorem key_fixed (hs : s.toFinset.card ≤ 3) : canon (key s) = key s := by
  obtain ⟨e,he,h⟩ := key_label hs
  exact (congrArg canon h).trans (key_eq he).symm

theorem value_eq_key (hs : s.toFinset.card ≤ 3) (j : ℕ) : value s j = F (key s) j := by
  obtain ⟨e,he,h⟩ := key_label hs
  rw [h,value_eq hs he]

theorem key_old (hs : s.toFinset.card ≤ 3) {z : α} (hz : z ∈ s) :
    ∃ a : Letter, a ∈ key s ∧ key (s ++ [z]) = key s ++ [a] ∧
      (s ++ [z]).toFinset.card ≤ 3 := by
  obtain ⟨e,he,h⟩ := key_label hs
  have he' : Label (s ++ [z]) e := he.restrict (by
    intro y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact hy
    simpa [List.mem_singleton.mp hy] using hz)
  obtain ⟨π,hπ⟩ := canon_perm ((s ++ [z]).map e)
  have ht := canon_take s.length ((s ++ [z]).map e)
  rw [hπ,List.map_map,List.map_append,List.map_append,
    List.take_append_of_le_length (by simp),List.take_append_of_le_length (by simp),
    show (s.map e).take s.length = s.map e from List.take_of_length_le (by simp),
    show (s.map (π ∘ e)).take s.length = s.map (π ∘ e) from List.take_of_length_le (by simp),
    ← key_eq he,h] at ht
  have hz' : π (e z) = e z := (List.map_inj_left.mp ht z hz).symm
  refine ⟨e z,by rw [h]; exact List.mem_map_of_mem hz,?_,he'.small⟩
  rw [key_eq he',hπ,h,List.map_map,List.map_append,← ht]
  simp [hz']

def Valid (v : List Letter) : Prop :=
  Good v ∧ canon v = v ∧ 3 ≤ v.length ∧ v.length ≤ 13

theorem valid_key (hs : s.toFinset.card ≤ 3) (hg : Good s)
    (h3 : 3 ≤ s.length) (hp : s.length ≤ 13) : Valid (key s) :=
  ⟨key_good hs hg,key_fixed hs,by rw [key_length hs]; exact h3,
    by rw [key_length hs]; exact hp⟩

/-- Exact short counts, followed by integer lower and upper numerators in
units of 1/K. A rejected history may use zeros throughout. -/
structure Book where
  count : List Letter → ℕ → ℕ
  lo : List Letter → ℕ
  hi : List Letter → ℕ

variable {σ : Scaling.Scales} {B : Book}

structure Sound (σ : Scaling.Scales) (B : Book) : Prop where
  exact : ∀ v, Valid v → ∀ j, j < σ.cut → F v j = B.count v j
  band : ∀ v, Valid v → ∀ j, σ.cut ≤ j →
    (B.lo v : ℝ) / σ.K * σ.W j ≤ F v j ∧ F v j ≤ (B.hi v : ℝ) / σ.K * σ.W j

def upper (σ : Scaling.Scales) (B : Book) (v : List Letter) (j : ℕ) : ℕ :=
  if j < σ.cut then B.count v j * σ.L j else B.hi v

def lower (σ : Scaling.Scales) (B : Book) (v : List Letter) (j : ℕ) : ℕ :=
  if j < σ.cut then B.count v j * σ.L j else B.lo v

theorem Sound.bracket (h : Sound σ B) (hv : Valid v) (j : ℕ) :
    (lower σ B v j : ℝ) * Scaling.unit σ j ≤ F v j ∧
      F v j ≤ (upper σ B v j : ℝ) * Scaling.unit σ j := by
  by_cases hj : j < σ.cut
  · have hp := (Nat.cast_pos.mpr (σ.hL j hj) : (0:ℝ) < σ.L j)
    rw [lower,upper,if_pos hj,if_pos hj,Scaling.unit,if_pos hj,h.exact v hv j hj,
      Nat.cast_mul,mul_assoc,mul_one_div_cancel hp.ne',mul_one]
    exact ⟨le_rfl,le_rfl⟩
  rw [lower,upper,if_neg hj,if_neg hj,Scaling.unit,if_neg hj]
  simpa only [div_mul_eq_mul_div,mul_div_assoc] using h.band v hv j (le_of_not_gt hj)

theorem Sound.initial (h : Sound σ B)
    (early : ∀ j < σ.cut, F ([0,1,0] : List Letter) j ≤ F ([0,1,2] : List Letter) j)
    (sep : B.hi [0,1,0] ≤ B.lo [0,1,2])
    (j : ℕ) : F ([0,1,0] : List Letter) j ≤ F ([0,1,2] : List Letter) j := by
  by_cases hj : j < σ.cut
  · exact early j hj
  have hg0 : Good ([0,1,0] : List Letter) := by
    have h := Circular.extend_iff (s := []) (by intro p x t hx he; simp [hx] at he) [0,1,0]
    exact h.mp (by decide)
  have hg2 : Good ([0,1,2] : List Letter) := by
    have h := Circular.extend_iff (s := []) (by intro p x t hx he; simp [hx] at he) [0,1,2]
    exact h.mp (by decide)
  have hu := (h.bracket (v := [0,1,0]) ⟨hg0,rfl,by decide,by decide⟩ j).2
  have hd := (h.bracket (v := [0,1,2]) ⟨hg2,rfl,by decide,by decide⟩ j).1
  rw [upper,if_neg hj] at hu
  rw [lower,if_neg hj] at hd
  exact hu.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sep)
    (Scaling.unit_pos σ j).le).trans hd)

/-- The unrounded reference envelope used by the cap and the ordinary prices. -/
noncomputable def envelope (σ : Scaling.Scales) (B : Book) (v : List Letter) : ℝ :=
  max ((B.hi v : ℝ) / σ.K)
    ((range σ.cut).sup' ⟨0,mem_range.mpr σ.hcut⟩ (fun j => (B.count v j : ℝ) / σ.W j))

theorem envelope_nonneg (σ : Scaling.Scales) (B : Book) (v : List Letter) :
    0 ≤ envelope σ B v := le_max_of_le_left (by positivity)

theorem Sound.envelope_bound (h : Sound σ B) (hv : Valid v) (j : ℕ) :
    (upper σ B v j : ℝ) * Scaling.unit σ j ≤ envelope σ B v * σ.W j := by
  by_cases hj : j < σ.cut
  · have he : upper σ B v j = lower σ B v j := by simp [upper,lower,hj]
    rw [he]
    refine le_trans (h.bracket hv j).1 ?_
    rw [h.exact v hv j hj]
    exact (div_le_iff₀ (σ.hW j)).mp (le_max_of_le_right
      (le_sup' (fun k => (B.count v k : ℝ) / σ.W k) (mem_range.mpr hj)))
  rw [upper,if_neg hj,Scaling.unit,if_neg hj,← mul_div_assoc,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (σ.hW j).le

/-- Fill the otherwise unused length-zero, one and two cap entries by
three steps of the exact branching rule. This requires no numerical rows. -/
noncomputable def extendCap (σ : Scaling.Scales) (B : Book) (v : List Letter) : ℕ → ℝ
  | 0 => envelope σ B (canon v)
  | n+1 => max (1 / σ.W 0) (∑ a : Letter, extendCap σ B (v ++ [a]) n)

theorem extendCap_nonneg (σ : Scaling.Scales) (B : Book) (v : List Letter) (n : ℕ) :
    0 ≤ extendCap σ B v n := by
  cases n with
  | zero => exact envelope_nonneg _ _ _
  | succ n => exact le_max_of_le_left (div_nonneg zero_le_one (σ.hW _).le)

theorem Sound.extend_bound (h : Sound σ B) (hw : Monotone σ.W)
    (v : List Letter) (n : ℕ) (hv : v.length+n = 3) (j : ℕ) :
    F v j ≤ extendCap σ B v n * σ.W j := by
  induction n generalizing v j with
  | zero =>
    by_cases hg : Good v
    · obtain ⟨π,hπ⟩ := canon_perm v
      have hv' : Valid (canon v) := by
        refine ⟨by rw [hπ]; exact good_map π hg,?_,?_,?_⟩
        · exact (congrArg canon hπ).trans (canon_map π _)
        · rw [length_canon]; omega
        rw [length_canon]; omega
      rw [← F_relabel π v,← hπ]
      exact (h.bracket hv' j).2.trans (h.envelope_bound hv' j)
    rw [F_bad hg]
    exact mul_nonneg (extendCap_nonneg _ _ _ _) (σ.hW _).le
  | succ n ih =>
    rw [extendCap]
    cases j with
    | zero =>
      by_cases hg : Good v
      · rw [F_zero hg]
        exact (div_le_iff₀ (σ.hW _)).mp (le_max_left _ _)
      rw [F_bad hg]
      exact mul_nonneg (extendCap_nonneg σ B v (n+1)) (σ.hW _).le
    | succ j =>
      rw [F_step]
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (σ.hW _).le)
      rw [sum_mul]
      apply sum_le_sum
      intro a _
      exact (ih (v ++ [a]) (by simp; omega) j).trans
        (mul_le_mul_of_nonneg_left (hw (Nat.le_succ _)) (extendCap_nonneg _ _ _ _))

def trim (s : List α) := s.drop (s.length-13)

noncomputable def cap (σ : Scaling.Scales) (B : Book) (s : List α) : ℝ :=
  if 3 ≤ s.length then envelope σ B (key (trim s)) else extendCap σ B [] 3

theorem cap_nonneg (σ : Scaling.Scales) (B : Book) (s : List α) : 0 ≤ cap σ B s := by
  unfold cap
  split
  · exact envelope_nonneg _ _ _
  exact extendCap_nonneg _ _ _ _

theorem Sound.cap (h : Sound σ B) (hw : Monotone σ.W) (hs : s.toFinset.card ≤ 3)
    (hg : Good s) (j : ℕ) : value s j ≤ Transport.cap σ B s * σ.W j := by
  rw [Transport.cap]
  split
  · rename_i h3
    have ht : trim s <:+ s := List.drop_suffix _ _
    have hc : (trim s).toFinset.card ≤ 3 := by
      apply le_trans _ hs
      exact card_le_card fun _ hz => List.mem_toFinset.mpr (ht.subset (List.mem_toFinset.mp hz))
    have hg' : Good (trim s) := by obtain ⟨r,hr⟩ := ht; rw [← hr] at hg; exact hg.right
    have hv := valid_key hc hg' (by rw [trim,List.length_drop]; omega)
      (by rw [trim,List.length_drop]; omega)
    apply (value_suffix_le ht j).trans
    rw [value_eq_key hc]
    exact (h.bracket hv j).2.trans (h.envelope_bound hv j)
  rw [value_eq_key hs]
  exact (F_suffix_le ⟨key s,by simp⟩ j).trans (h.extend_bound hw [] 3 rfl j)

/-- An illegal old move contributes zero even if a compact lookup table
has arbitrary entries on non-square-free keys. -/
def oldUpper (σ : Scaling.Scales) (B : Book) (v : List Letter) (j : ℕ) : ℕ :=
  if Circular.extend [] v then upper σ B v j else 0

theorem Sound.old_move (h : Sound σ B) (hs : s.toFinset.card ≤ 3)
    (h3 : 3 ≤ s.length) (hl : s.length < 13) {z : α} (hz : z ∈ s) (j : ℕ) :
    ∃ a : Letter, a ∈ key s ∧ value (s ++ [z]) j ≤
      (oldUpper σ B (key s ++ [a]) j : ℝ) * Scaling.unit σ j := by
  obtain ⟨a,ha,he,hc⟩ := key_old hs hz
  refine ⟨a,ha,?_⟩
  rw [← he]
  by_cases hg : Good (s ++ [z])
  · have hlaw : Circular.extend [] (key (s ++ [z])) = true :=
      (Circular.extend_iff (s := []) (by intro p x t hx eq; simp [hx] at eq) _).mpr
        (key_good hc hg)
    rw [value_eq_key hc,oldUpper,if_pos hlaw]
    exact (h.bracket (valid_key hc hg (by simp; omega) (by simp; omega)) j).2
  rw [value_bad hg]
  exact mul_nonneg (Nat.cast_nonneg _) (Scaling.unit_pos _ _).le

def seedNumerator (σ : Scaling.Scales) (B : Book) (v : List Letter) (j : ℕ) : ℕ :=
  univ.sup (fun a : Letter => oldUpper σ B (v ++ [a]) (min j σ.cut))

theorem upper_min (σ : Scaling.Scales) (B : Book) (v : List Letter) (j : ℕ) :
    upper σ B v (min j σ.cut) = upper σ B v j := by
  by_cases hj : j < σ.cut
  · rw [min_eq_left hj.le]
  rw [min_eq_right (le_of_not_gt hj)]
  simp [upper,hj]

theorem Sound.seed (h : Sound σ B) (hp : IsPure 13 u) (hu : Good u) {a z : α}
    (hf : FreshEdge (u ++ [a])) (hz : z ∈ ternarySuffix u) (j : ℕ) :
    value (retained 13 u ++ [z]) j ≤
      (seedNumerator σ B (key (retained 13 u)) j : ℝ) * Scaling.unit σ j := by
  obtain ⟨_,hc,h3,h13,_⟩ := seed_shape hp (by decide) hu hf
  have hmem : z ∈ retained 13 u := List.mem_toFinset.mp (by
    rw [hp.retained_palette (by decide) hu]; exact List.mem_toFinset.mpr hz)
  obtain ⟨c,_,ht⟩ := h.old_move hc.le h3 h13 hmem j
  apply ht.trans
  apply mul_le_mul_of_nonneg_right _ (Scaling.unit_pos _ _).le
  apply Nat.cast_le.mpr
  have he : oldUpper σ B (key (retained 13 u) ++ [c]) (min j σ.cut) =
      oldUpper σ B (key (retained 13 u) ++ [c]) j := by simp only [oldUpper,upper_min]
  rw [← he]
  exact le_sup (f := fun a : Letter => oldUpper σ B (key (retained 13 u) ++ [a])
    (min j σ.cut)) (mem_univ c)

theorem Sound.child (h : Sound σ B) (hs : s.toFinset.card ≤ 3) (hg : Good s)
    (hl : s.length = 13) (j : ℕ) :
    (lower σ B (key s) j : ℝ) * Scaling.unit σ j ≤ value s j := by
  rw [value_eq_key hs]
  exact (h.bracket (valid_key hs hg (by omega) hl.le) j).1

private theorem small_map {β : Type} (f : α → β) (hs : s.toFinset.card ≤ 3) :
    (s.map f).toFinset.card ≤ 3 := by
  have he : (s.map f).toFinset = s.toFinset.image f := by
    ext
    simp
  rw [he]
  exact card_image_le.trans hs

theorem key_map {β : Type} {f : α → β} (hs : s.toFinset.card ≤ 3)
    (hf : Set.InjOn f (s.toFinset : Set α)) : key (s.map f) = key s := by
  obtain ⟨d,hd⟩ := exists_label (small_map f hs)
  have h' : Label s (d ∘ f) := by
    intro x hx y hy eq
    exact hf (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
      (hd (f x) (List.mem_map_of_mem hx) (f y) (List.mem_map_of_mem hy) eq)
  rw [key_eq hd,List.map_map,key_eq h']

theorem value_map {β : Type} {f : α → β} (hs : s.toFinset.card ≤ 3)
    (hf : Set.InjOn f (s.toFinset : Set α)) (j : ℕ) : value (s.map f) j = value s j := by
  rw [value_eq_key (small_map f hs),key_map hs hf,value_eq_key hs]

theorem cap_map {β : Type} {f : α → β} (σ : Scaling.Scales) (B : Book)
    (hs : s.toFinset.card ≤ 3) (hf : Set.InjOn f (s.toFinset : Set α)) :
    cap σ B (s.map f) = cap σ B s := by
  have hsub : (trim s).toFinset ⊆ s.toFinset := fun _ hz =>
    List.mem_toFinset.mpr ((List.drop_suffix _ s).subset (List.mem_toFinset.mp hz))
  have eq : trim (s.map f) = (trim s).map f := by
    rw [trim,trim,List.length_map,List.map_drop]
  rw [cap,cap,List.length_map,eq,key_map ((card_le_card hsub).trans hs) (hf.mono hsub)]

open Certificate
variable {D : Data α ι}

theorem scale_mono (D : Data α ι) : Monotone D.scales.W :=
  monotone_nat_of_le_succ fun j =>
    (le_mul_of_one_le_left (D.scales.hW j).le D.beta_gt.le).trans (D.growth j)

theorem mixed_valid {w : List α} (hm : ¬ IsPure 13 w) (hg : Good (ternarySuffix w)) :
    Valid (key (ternarySuffix w)) := by
  have hl : 3 < w.toFinset.card := lt_of_not_ge fun h => hm (Or.inl h)
  have hw := hl.trans_le (List.toFinset_card_le _)
  have ht := (ternarySuffix_spec w).longest (w.drop (w.length-3)) (List.drop_suffix _ _)
    ((List.toFinset_card_le _).trans (by rw [List.length_drop]; omega))
  have hn : (ternarySuffix w).length < 13 := lt_of_not_ge fun h => hm (Or.inr h)
  rw [List.length_drop] at ht
  exact valid_key (ternarySuffix_spec w).small hg (by omega) hn.le

/-- The actual seed check. The credit and price can be rounded separately.
One maximum over three canonical digits suffices for every offered list. -/
def Seeds [DecidableEq ι] (D : Data α ι) (B : Book) : Prop :=
  ∀ u : List α, IsPure 13 u → Good u → ∀ a, FreshEdge (u ++ [a]) → ∀ j,
    ∃ v fee : ℕ, (v : ℝ) * Scaling.unit D.scales j ≤ H D (u ++ [a]) j ∧
      bill D (u ++ [a]) j ≤ (fee : ℝ) * Scaling.unit D.scales j ∧
      seedNumerator D.scales B (key (retained 13 u)) j ≤ v - fee

def MixedCaps (D : Data α ι) (B : Book) : Prop :=
  ∀ v : List α, ¬IsPure 13 v → Good (ternarySuffix v) →
    ∀ j, 0 < j → j ≤ D.scales.cut →
      D.table.cap j (D.state v) ≤ upper D.scales B (key (ternarySuffix v)) j

variable [DecidableEq ι]

theorem Sound.mixed_upper (h : Sound D.scales B) (hc : MixedCaps D B)
    (hv : Scaling.Verified D.scales D.table) (hm : ¬IsPure 13 u)
    (hg : Good (ternarySuffix u)) (j : ℕ) :
    H D u j ≤ (upper D.scales B (key (ternarySuffix u)) j : ℝ) * Scaling.unit D.scales j := by
  rw [H,if_neg hm]
  cases j with
  | zero =>
    rw [Scaling.potential_zero _ _ hv]
    have he := mixed_valid hm hg
    exact (F_zero he.1).symm.le.trans (h.bracket he 0).2
  | succ j =>
    apply mul_le_mul_of_nonneg_right _ (Scaling.unit_pos _ _).le
    apply Nat.cast_le.mpr
    apply (Scaling.entry_cap _ _ hv _ _).trans
    rw [← upper_min D.scales B (key (ternarySuffix u)) (j+1)]
    exact hc u hm hg _ (lt_min (Nat.succ_pos _) D.scales.hcut) (min_le_right _ _)

/-- Supply the reference checks of the top-level certificate. The short
cap of a pure child is an equality, the long cap uses its last 13 letters,
and an omitted old child needs only the maximum integer seed credit. -/
theorem Sound.checks (h : Sound D.scales B) (hcut : 13 ≤ D.scales.cut)
    (early : ∀ j < D.scales.cut, F ([0,1,0] : List Letter) j ≤ F ([0,1,2] : List Letter) j)
    (sep : B.hi [0,1,0] ≤ B.lo [0,1,2])
    (hv : Scaling.Verified D.scales D.table) (hc : MixedCaps D B)
    (hM : ∀ s : List α, s.toFinset.card ≤ 3 → Good s → Transport.cap D.scales B s ≤ D.M s)
    (seed : Seeds D B)
    (mixed : ∀ u : List α, ¬IsPure 13 u → Good u → ∀ j, Nonempty (Row D u j)) :
    Checks D := by
  refine ⟨hv,h.initial early sep,?_,mixed,?_,?_⟩
  · intro u hp hu a hf z hz j
    obtain ⟨v,f,child,bill,test⟩ := seed u hp hu a hf j
    exact (h.seed hp hu hf hz j).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr test)
        (Scaling.unit_pos _ _).le).trans (Scaling.action_cost _ _ child bill))
  · intro u _ a hpass j
    let w := u ++ [a]
    have hg : Good (ternarySuffix w) := hpass.2
    have hs := (ternarySuffix_spec w).small
    apply le_trans _ (mul_le_mul_of_nonneg_right (hM _ hs hg) (D.scales.hW j).le)
    by_cases hp : IsPure 13 w
    · rw [H,if_pos hp]
      exact h.cap (scale_mono D) hs hg j
    have hk := mixed_valid hp hg
    have h3 : 3 ≤ (ternarySuffix w).length := by
      rw [← key_length hs]
      exact hk.2.2.1
    have h13 : (ternarySuffix w).length ≤ 13 := by
      rw [← key_length hs]
      exact hk.2.2.2
    have eq : trim (ternarySuffix w) = ternarySuffix w := by
      rw [trim,Nat.sub_eq_zero_of_le h13,List.drop_zero]
    rw [Transport.cap,if_pos h3,eq]
    exact (h.mixed_upper hc hv hp hg j).trans (h.envelope_bound hk j)
  intro u _ a hpass j hj
  by_cases hp : IsPure 13 (u ++ [a])
  · rw [H,if_pos hp]
  apply (h.mixed_upper hc hv hp hpass.2 j).trans
  have hk := mixed_valid hp hpass.2
  rw [exactValue,value_eq_key (ternarySuffix_spec _).small]
  have eq : upper D.scales B (key (ternarySuffix (u ++ [a]))) j =
      lower D.scales B (key (ternarySuffix (u ++ [a]))) j := by
    simp [upper,lower,hj.trans_le hcut]
  rw [eq]
  exact (h.bracket hk j).1

end SquareFreeLists.Transport

namespace SquareFreeLists.Graph
open Finset SquareFreeLists.Pure Ranks Reversal
open scoped Classical
variable {α : Type} {s w : List α} {x : α} {e : α → Letter}

def digit (k : ℕ) : Letter := if h : k < 3 then ⟨k,h⟩ else 0

def symbols (s : State 13) (n : ℕ) : List Letter :=
  (List.range n).map fun j => if h : j < 13 then digit (s.win ⟨j,h⟩) else 0

noncomputable def rowKey (s : State 13) : List Letter :=
  Canonical.canon (symbols s (depth s)).reverse

theorem rank_label (he : Label s e) (hx : x ∈ s) :
    rank (s.map e) (e x) = rank s x := by
  rw [rank,rank,if_pos (List.mem_map_of_mem hx),if_pos hx]
  obtain ⟨l,t,rfl,h⟩ := lastSplit hx
  have hsub : t ⊆ l ++ [x] ++ t := List.subset_append_right _ _
  have nt : e x ∉ t.map e := by
    intro hn
    obtain ⟨y,hy,hyx⟩ := List.mem_map.mp hn
    have := he y (hsub hy) x hx hyx
    exact h (this ▸ hy)
  rw [List.map_append,List.map_append,List.map_singleton,newer_of_split _ h,newer_of_split _ nt]
  rw [show (fun a b : Letter => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq Letter) from Subsingleton.elim _ _]
  rw [show (t.map e).toFinset = t.toFinset.image e from by ext; simp,
    card_image_of_injOn (he.restrict hsub).injOn]

theorem rank_window (he : Label s e) :
    window 13 (s.map e) = window 13 s := by
  funext i
  simp only [window,Ranks.code,← List.map_reverse,List.getElem?_map]
  cases ht : s.reverse[i.val]? with
  | none => rfl
  | some z =>
    have hz := List.mem_reverse.mp (List.mem_of_getElem? ht)
    exact rank_label he hz

theorem rowKey_read (hl : (ternarySuffix w).length ≤ 13) :
    rowKey (read 13 w) = Transport.key (ternarySuffix w) := by
  let e := fun x => digit (rank w x)
  have he : Label (ternarySuffix w) e := by
    intro x hx y hy hxy
    have ha := rank_lt_iff.mpr hx
    have hb := rank_lt_iff.mpr hy
    simp only [e,digit,dif_pos ha,dif_pos hb,Fin.mk.injEq] at hxy
    exact rank_inj ha hxy
  rw [Transport.key_eq he,rowKey,depth_read,min_eq_right hl]
  have eq : symbols (read 13 w) (ternarySuffix w).length = (ternarySuffix w).reverse.map e := by
    apply List.ext_getElem
    · simp [symbols]
    intro i hi hi'
    have hi₀ : i < (ternarySuffix w).reverse.length := by simpa using hi'
    have hl₀ : i < 13 := by simp at hi₀; omega
    obtain ⟨l,h⟩ := (ternarySuffix_spec w).suffix
    have ht : w.reverse[i]? = some ((ternarySuffix w).reverse[i]) := by
      rw [← congrArg List.reverse h,List.reverse_append,List.getElem?_append_left hi₀,
        List.getElem?_eq_getElem hi₀]
    simp only [symbols,List.getElem_map,List.getElem_range,dif_pos hl₀,read,window,
      code_of_get ht,e]
  rw [eq,List.map_reverse,List.reverse_reverse]

noncomputable def start (t : List Letter) : State 13 :=
  go ⟨t.length,window 13 t,fun _ => 0⟩ (3,∅)

theorem start_read (hg : Good s) (hc : s.toFinset.card = 3) (hl : s.length < 13)
    (hx : x ∉ s) : read 13 (s ++ [x]) = start (Transport.key s) := by
  have hf : FreshEdge (s ++ [x]) := fresh_iff.mpr (by rw [suffix_eq_self hc.le]; exact ⟨hc,hx⟩)
  have hr : rank s x = 3 := rank_eq_three.mpr (by rwa [suffix_eq_self hc.le])
  obtain ⟨e,he,hkey⟩ := Transport.key_label hc.le
  rw [← go_read 13 hg x,start,hkey,rank_window he,List.length_map]
  simp only [seen,hr,pure_absent (Or.inl hc.le : IsPure 13 s) hf,go,
    Mask.empty_update,read,min_eq_right hl.le]

end SquareFreeLists.Graph

namespace SquareFreeLists.Graph
open Finset SquareFreeLists.Pure Ranks Reversal Certificate Scaling Transport
open scoped Classical

/-- Index the mixed rows only. The two boundary types (a rejected move or
a return to a pure word) are evaluated without a table lookup. -/
structure Index (ι : Type) where
  has : State 13 → Prop
  id : State 13 → ι

variable {α ι : Type} [DecidableEq ι] {w : List α} {x : α}
variable (G : Index ι) (B : Book) (F : Tariff) (σ : Scales) (T : Tables ι)

noncomputable def child (s : State 13) (k : ℕ) (v : ι → ℕ) : ℕ :=
  if depth s = 13 then lower σ B (rowKey s) k else v (G.id s)

noncomputable def reward (s : State 13) (a : Action) (k : ℕ) (v : ι → ℕ) : ℕ :=
  if Mask.Accepted s.ov a.2 then
    child G B σ (go s a) k v - actionCharge F s a k (weightUnits σ k)
  else 0

/-- A finite certificate. Each test is at a horizon between zero and cut,
or uses only a canonical history of length between three and thirteen. -/
structure Numeric : Prop where
  verified : Verified σ T
  closed : Closed G.has
  early : ∀ j < σ.cut, Reversal.F ([0,1,0] : List Letter) j ≤ Reversal.F ([0,1,2] : List Letter) j
  gap : B.hi [0,1,0] ≤ B.lo [0,1,2]
  seeds : ∀ t, Valid t → t.length < 13 → t.toFinset.card = 3 →
    ∀ k ≤ σ.cut, seedNumerator σ B t k ≤ entry σ T k (G.id (start t)) -
      seedCharge F (start t) k (weightUnits σ k)
  ceiling : ∀ s, G.has s → ∀ k ≤ σ.cut, entry σ T k (G.id s) ≤ upper σ B (rowKey s) k
  pairs : ∀ s, G.has s → ∀ k ≤ σ.cut, ∀ a b, Pair s a b →
    T.best k (entry σ T k) (G.id s) ≤
      reward G B F σ s a k (entry σ T k) + reward G B F σ s b k (entry σ T k)

theorem lower_min (t : List Letter) (j : ℕ) :
    lower σ B t (min j σ.cut) = lower σ B t j := by
  by_cases hj : j < σ.cut
  · rw [min_eq_left hj.le]
  rw [min_eq_right (le_of_not_gt hj)]
  simp [lower,hj]

theorem entry_min (j : ℕ) : entry σ T (min j σ.cut) = entry σ T j := by
  by_cases hj : j < σ.cut
  · rw [min_eq_left hj.le]
  rw [min_eq_right (le_of_not_gt hj)]
  simp [entry,hj]

variable (D : Data α ι)

structure Match : Prop where
  sound : Sound D.scales B
  numeric : Numeric G B F D.scales D.table
  priced : Priced D F
  ids : ∀ u, D.state u = G.id (read 13 u)
  caps : ∀ s, D.M s = Transport.cap D.scales B s

theorem Match.child_le (h : Match G B F D) (hu : ¬IsPure 13 w) (hg : Good w)
    (ht : passes 13 (w ++ [x])) (j : ℕ) :
    (child G B D.scales (read 13 (w ++ [x])) (min j D.scales.cut)
      (entry D.scales D.table j) : ℝ) * unit D.scales j ≤ H D (w ++ [x]) j := by
  rw [child,H,h.ids]
  by_cases hp : IsPure 13 (w ++ [x])
  · have hd := (child_pure hu x).mp hp
    have hl := child_width (by decide) hu hg x
    rw [if_pos hd,if_pos hp,rowKey_read hl,lower_min]
    rw [depth_read,min_eq_left_iff] at hd
    exact h.sound.child (ternarySuffix_spec _).small ht.2 (le_antisymm hl hd) j
  rw [if_neg (mt (child_pure hu x).mpr hp),if_neg hp]
  exact le_rfl

theorem Match.rewards (h : Match G B F D) (hu : ¬IsPure 13 w) (hg : Good w)
    (ht : passes 13 (w ++ [x])) (j : ℕ) :
    (reward G B F D.scales (read 13 w) (seen 13 w x) (min j D.scales.cut)
      (entry D.scales D.table j) : ℝ) * unit D.scales j ≤
        max (H D (w ++ [x]) j - bill D (w ++ [x]) j) 0 := by
  rw [reward, if_pos ((accepted (by decide) hu hg x).mp ht)]
  apply action_cost D.scales
  · rw [go_read _ hg]
    exact Match.child_le G B F D h hu hg ht j
  · exact action_le D F h.priced hu hg x j

theorem Match.row (h : Match G B F D) (hu : ¬IsPure 13 w) (hg : Good w) (j : ℕ) :
    Nonempty (Row D w j) := by
  have hc := coverage h.numeric.closed (by decide) hg hu
  cases w using List.reverseRecOn with
  | nil => exact (hu (Or.inl (by simp))).elim
  | append_singleton w z =>
    let s := read 13 (w ++ [z])
    let k := min j D.scales.cut
    refine ⟨⟨z,Action,seen 13 (w ++ [z]),Pair s,
      fun a => reward G B F D.scales s a k (entry D.scales D.table j),?_,?_,?_,?_⟩⟩
    · intro x hx y hy hne
      exact ⟨allowed _ hg hx,allowed _ hg hy,Mask.positions_disjoint hne⟩
    · intro a b hab
      have e := h.numeric.pairs _ hc k (min_le_right ..) a b hab
      unfold k at e
      rw [entry_min] at e
      rw [h.ids]
      exact e
    · intro a _ ha
      exact Match.rewards G B F D h hu hg ha j
    · intro a _ ha
      exact if_neg (mt (accepted (by decide) hu hg a).mpr ha)

theorem Match.seed_bound (h : Match G B F D) (hp : IsPure 13 w) (hg : Good w)
    (hf : FreshEdge (w ++ [x])) {z : α} (hz : z ∈ ternarySuffix w) (j : ℕ) :
    value (retained 13 w ++ [z]) j ≤ max (H D (w ++ [x]) j - bill D (w ++ [x]) j) 0 := by
  have hc := h.sound.seed hp hg hf hz j
  obtain ⟨hs,he,h3,h13,ha⟩ := seed_shape hp (by decide) hg hf
  have hv := valid_key he.le hs h3 h13.le
  have hk : (Transport.key (retained 13 w)).toFinset.card = 3 := by
    obtain ⟨e,hl,heq⟩ := key_label he.le
    rw [heq]
    rw [show ((retained 13 w).map e).toFinset = (retained 13 w).toFinset.image e
      from by ext; simp, card_image_of_injOn hl.injOn,he]
  have hn := h.numeric.seeds _ hv (by rw [key_length he.le]; exact h13) hk
    (min j D.scales.cut) (min_le_right ..)
  rw [entry_min,seedNumerator,min_assoc,min_self] at hn
  have hr : read 13 (w ++ [x]) = start (Transport.key (retained 13 w)) :=
    (seed_read hp hg hf).trans (start_read hs he h13 ha)
  rw [← hr] at hn
  refine hc.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
    (unit_pos D.scales j).le).trans (action_cost _ _ ?_ (seed_le D F h.priced hg x j)))
  rw [H,if_neg (not_pure (by decide) hg hf),h.ids]
  exact le_rfl


theorem Match.mixed_upper (h : Match G B F D) (hg : Good w) (ht : passes 13 (w ++ [x]))
    (hu : ¬IsPure 13 (w ++ [x])) (j : ℕ) :
    H D (w ++ [x]) j ≤
      (upper D.scales B (Transport.key (ternarySuffix (w ++ [x]))) j : ℝ) * unit D.scales j := by
  have hl : (ternarySuffix (w ++ [x])).length < 13 :=
    lt_of_not_ge (fun h => hu (Or.inr h))
  have hi := passing_coverage h.numeric.closed (by decide) hg ht hu
  have he := h.numeric.ceiling _ hi (min j D.scales.cut) (min_le_right ..)
  rw [rowKey_read hl.le,upper_min,entry_min] at he
  rw [H, if_neg hu,h.ids]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (unit_pos _ _).le

theorem valid_mixed (hu : ¬IsPure 13 w) (hg : Good (ternarySuffix w)) :
    3 ≤ (ternarySuffix w).length ∧ (ternarySuffix w).length < 13 ∧
    Valid (Transport.key (ternarySuffix w)) := by
  have hl : (ternarySuffix w).length < 13 := lt_of_not_ge (fun h => hu (Or.inr h))
  have hd := (palette hu).ge.trans (List.toFinset_card_le _)
  exact ⟨hd,hl,valid_key (ternarySuffix_spec _).small hg hd hl.le⟩

omit [DecidableEq ι] in
theorem monotone_weight : Monotone D.scales.W := by
  refine monotone_nat_of_le_succ ?_
  intro k
  exact (le_mul_of_one_le_left (D.scales.hW k).le D.beta_gt.le).trans (D.growth _)

theorem Match.checks (h : Match G B F D) : Checks D := by
  refine ⟨h.numeric.verified,h.sound.initial h.numeric.early h.numeric.gap,?_,?_,?_,?_⟩
  · intro u hp hg a hf z hz j
    exact Match.seed_bound G B F D h hp hg hf hz j
  · intro u hu hg j
    exact Match.row G B F D h hu hg j
  · intro u hg a ht j
    rw [h.caps]
    by_cases hp : IsPure 13 (u ++ [a])
    · rw [H, if_pos hp]
      exact h.sound.cap (monotone_weight D) (ternarySuffix_spec _).small ht.2 j
    obtain ⟨h3,hl,hv⟩ := valid_mixed hp ht.2
    apply (Match.mixed_upper G B F D h hg ht hp j).trans
    rw [Transport.cap,if_pos h3,trim,Nat.sub_eq_zero_of_le hl.le,List.drop_zero]
    exact h.sound.envelope_bound hv j
  · intro u hg a ht j hj
    by_cases hp : IsPure 13 (u ++ [a])
    · rw [H, if_pos hp]
    have hcut : j < D.scales.cut := hj.trans_le ((by decide : 13 ≤ 16).trans h.priced.cut)
    have hv := (valid_mixed hp ht.2).2.2
    apply (Match.mixed_upper G B F D h hg ht hp j).trans
    rw [exactValue,value_eq_key (ternarySuffix_spec _).small,upper,if_pos hcut,
      short_exact _ hcut,h.sound.exact _ hv _ hcut]

end SquareFreeLists.Graph

namespace SquareFreeLists.PriceSupport
open Finset Ranks PriceCode
open scoped Classical

variable {α : Type} {s : List α}

/-- Data needed to bound the trie sum, separating the short part from its tail. -/
structure Cost (β : ℝ) (M : List α → ℕ → ℝ) (s : List α) (H : ℕ)
    (U : ℕ → Finset (List ℕ)) (basic : ℕ → ℕ → List ℕ → ℕ → ℕ)
    (mass : List ℕ → ℝ) where
  amount : ℕ → List α × ℕ → ℝ
  cover : ∀ a y h k, share β (M (s ++ y) k) (rate13 (k+a+y.length)) 13 s.length a y.length h ≤
    amount a (y,h)
  nonneg : ∀ a k, 0 ≤ amount a k
  support : ∀ a y h, s.length ≤ a → y ⊆ s → Good (s ++ y) → 13 < a + y.length + h →
    0 < amount a (y,h) → (s ++ y).map (label s) ∈ U s.length
  small : ∀ a y h, s.length ≤ a → y ⊆ s → Good (s ++ y) → 13 < a + y.length + h →
    1 ≤ h → h ≤ H+1 → amount a (y,h) ≤ β⁻¹ ^ a *
      ((basic s.length (min 13 a) ((s ++ y).map (label s)) h : ℝ) / 10^12)
  large : ∀ a y h, s.length ≤ a → y ⊆ s → Good (s ++ y) → 13 < a + y.length + h →
    H+1 < h → amount a (y,h) ≤ β⁻¹ ^ a *
      (mass ((s ++ y).map (label s)) * β⁻¹^(2*y.length+h))

private theorem rank_lt {x : α} (hs : ResetShape s) (hx : x ∈ s) : rank s x < 3 := by
  apply rank_lt_iff.mpr
  rwa [Pure.suffix_eq_self hs.card.le]

theorem label_lt {x : α} (hs : ResetShape s) (hx : x ∈ s) : label s x < 3 := by
  have := rank_lt hs hx
  unfold label symbol
  split_ifs <;> omega

theorem label_inj {x y : α} (hs : ResetShape s) (hx : x ∈ s) (hy : y ∈ s)
    (h : label s x = label s y) : x = y := by
  have hr := rank_lt hs hx
  have := rank_lt hs hy
  apply rank_inj hr
  unfold label symbol at h
  split_ifs at h <;> omega

noncomputable def decodeLabel (hs : ResetShape s) (n : ℕ) : α :=
  if h : ∃ x ∈ s, label s x = n then h.choose
  else s.getLast (by have := hs.size; rintro rfl; simp at this)

theorem back {y : List α} (hs : ResetShape s) (hy : y ⊆ s) :
    (y.map (label s)).map (decodeLabel hs) = y := by
  rw [List.map_map]
  have h : y.map (decodeLabel hs ∘ label s) = y.map id := by
    apply List.map_inj_left.mpr
    intro x hx
    have hn : ∃ z ∈ s, label s z = label s x := ⟨x,hy hx,rfl⟩
    simp only [Function.comp_apply, decodeLabel, dif_pos hn, id_eq]
    exact label_inj hs hn.choose_spec.1 (hy hx) hn.choose_spec.2
  simpa using h

theorem good_map {y : List α} (hs : ResetShape s) (hy : y ⊆ s) (hg : Good y) :
    Good (y.map (label s)) := by
  intro a b c hb he
  apply hg (a.map (decodeLabel hs)) (b.map (decodeLabel hs)) (c.map (decodeLabel hs)) (by simpa)
  rw [← back hs hy, he]
  simp

theorem map_inj {x y : List α} (hs : ResetShape s) (hx : x ⊆ s) (hy : y ⊆ s)
    (h : x.map (label s) = y.map (label s)) : x = y := by
  exact (back hs hx).symm.trans ((congrArg (List.map (decodeLabel hs)) h).trans (back hs hy))

end SquareFreeLists.PriceSupport

namespace SquareFreeLists.PriceSupport
open Finset PriceCode Transport
open scoped Classical

variable {α : Type} {s y : List α} {β : ℝ} {σ : Scaling.Scales} {B : Book}
  {H : ℕ} {U : ℕ → Finset (List ℕ)} {basic : ℕ → ℕ → List ℕ → ℕ → ℕ}
  {mass : List ℕ → ℝ}

def start (c : ℕ) : List ℕ := if c = 3 then [0,1,2] else [0,1,0,2]

structure History (c : ℕ) (u : List ℕ) : Prop where
  shape : c = 3 ∨ c = 4
  initial : start c <+: u
  digits : ∀ x ∈ u, x < 3
  good : Good u

noncomputable def credit (β rate : ℝ) (n h : ℕ) :=
  rate * β ^ max (14-h) n * (1 - (β ^ max 2 h)⁻¹)

def Active (β m : ℝ) (n : ℕ) : Prop :=
  n ≤ 9 ∨ 0.075 * β ^ n * (1 - (β ^ 2)⁻¹) < m

def Waived (j : ℕ) : Prop := j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 9

noncomputable def raw (σ : Scaling.Scales) (B : Book) (u : List ℕ) (k : ℕ) : ℝ :=
  (B.count (key u) k : ℝ) / σ.W k

structure Checked (β : ℝ) (σ : Scaling.Scales) (B : Book) (H : ℕ)
    (U : ℕ → Finset (List ℕ)) (basic : ℕ → ℕ → List ℕ → ℕ → ℕ)
    (mass : List ℕ → ℝ) : Prop where
  last : ∀ v, Valid v → v.length = 13 → envelope σ B v ≤ 1
  short : ∀ c u, History c u → u.length ≤ 13 → ∀ k, k < 13 → raw σ B u k ≤ mass u
  long : ∀ c u, History c u → u.length ≤ 13 →
    envelope σ B (key u) - (if u.length = c then 0.075 else 0) ≤ mass u
  nonneg : ∀ u, 0 ≤ mass u
  active : ∀ c u, History c u → u.length ≤ 13 → Active β (mass u) u.length → u ∈ U c
  ordinary : ∀ c u, History c u → u.length ≤ 13 → u ∈ U c → ∀ a h, c ≤ a → a ≤ 13 → 1 ≤ h → h ≤ H+1 →
    13 < a + (u.length-c) + h →
    (mass u - credit β 0.075 u.length h) * β⁻¹^(2*(u.length-c)+h) ≤
      (basic c a u h : ℝ) / 10^12
  exception : ∀ c u, History c u → u.length ≤ 13 → u ∈ U c → ∀ a h, c ≤ a → a ≤ 13 → 1 ≤ h → h ≤ H+1 →
    13 < a + (u.length-c) + h → ∀ j, Waived j → a + (u.length-c) ≤ j →
    (raw σ B u (j-a-(u.length-c)) - credit β (rate13 j) u.length h) *
      β⁻¹^(2*(u.length-c)+h) ≤ (basic c a u h : ℝ) / 10^12

noncomputable def net (σ : Scaling.Scales) (B : Book) (s : List α) (k : ℕ) :=
  netCap σ.W Pure.value (fun z _ => Transport.cap σ B z) s k

noncomputable def amount (β : ℝ) (σ : Scaling.Scales) (B : Book) (s : List α)
    (a : ℕ) (z : List α × ℕ) : ℝ :=
  (range 14).sup' ⟨0,by simp⟩ fun k =>
    share β (net σ B (s ++ z.1) k) (rate13 (k+a+z.1.length)) 13 s.length a z.1.length z.2

theorem amount_cover (β : ℝ) (σ : Scaling.Scales) (B : Book) (s : List α) (a : ℕ)
    (y : List α) (h k : ℕ) :
    share β (net σ B (s ++ y) k) (rate13 (k+a+y.length)) 13 s.length a y.length h ≤
      amount β σ B s a (y,h) := by
  have e : net σ B (s ++ y) k = net σ B (s ++ y) (min k 13) ∧
      rate13 (k+a+y.length) = rate13 (min k 13+a+y.length) := by
    by_cases hk : k < 13
    · simp [min_eq_left hk.le]
    rw [min_eq_right (by omega : 13 ≤ k)]
    exact ⟨by simp [net,netCap,hk], by rw [rate13_long _ (by omega),rate13_long (13+a+y.length) (by omega)]⟩
  rw [e.1,e.2]
  exact le_sup' (fun j => share β (net σ B (s ++ y) j) (rate13 (j+a+y.length))
    13 s.length a y.length h) (mem_range.mpr (show min k 13 < 14 by omega))

theorem amount_eq (β : ℝ) (σ : Scaling.Scales) (B : Book) (s : List α) (a : ℕ)
    (y : List α) (h : ℕ) : ∃ k, k ≤ 13 ∧ amount β σ B s a (y,h) =
      share β (net σ B (s ++ y) k) (rate13 (k+a+y.length)) 13 s.length a y.length h := by
  obtain ⟨k,hk,he⟩ := (range 14).exists_mem_eq_sup' ⟨0,by simp⟩ (fun j =>
    share β (net σ B (s ++ y) j) (rate13 (j+a+y.length)) 13 s.length a y.length h)
  exact ⟨k,Nat.le_of_lt_succ (mem_range.mp hk),he⟩

private theorem palette (hy : y ⊆ s) : s ++ y ⊆ s := by
  intro x hx
  exact (List.mem_append.mp hx).elim id (@hy x)

private theorem letters (hs : ResetShape s) (hy : y ⊆ s) : (s ++ y).toFinset.card ≤ 3 :=
  (card_le_card (show (s ++ y).toFinset ⊆ s.toFinset from fun _ hx =>
    List.mem_toFinset.mpr (palette hy (List.mem_toFinset.mp hx)))).trans hs.card.le

theorem history (hs : ResetShape s) (hy : y ⊆ s) (hg : Good (s ++ y)) :
    History s.length ((s ++ y).map (label s)) := by
  refine ⟨hs.size, ⟨y.map (label s), ?_⟩, ?_, good_map hs (palette hy) hg⟩
  · rw [List.map_append, label_shape hs]; rfl
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  exact label_lt hs (palette hy hz)

private theorem credit_nn (hβ : 1 < β) (j n h : ℕ) : 0 ≤ credit β (rate13 j) n h :=
  mul_nonneg (mul_nonneg (rate13_nonneg j) (pow_nonneg (by linarith) _))
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hβ.le)))

private theorem credit_min (hβ : 1 < β) (n h : ℕ) :
    0.075 * β ^ n * (1 - (β ^ 2)⁻¹) ≤ credit β 0.075 n h := by
  have hb : 0 < β := by linarith
  unfold credit
  apply mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hβ.le (le_max_right _ _))
    (by norm_num)) _ (sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hβ.le))) (by positivity)
  apply sub_le_sub_left
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hβ.le (le_max_left 2 h))

private theorem beyond (hβ : 1.3 ≤ β) {n : ℕ} (hn : 14 ≤ n) :
    1 ≤ 0.075 * β ^ n * (1 - (β ^ 2)⁻¹) := by
  have hp : 1 ≤ β := by linarith
  have hb : 0 < β := by linarith
  have hpow : (1.3:ℝ)^14 ≤ β^n :=
    (pow_le_pow_left₀ (by norm_num) hβ 14).trans (pow_le_pow_right₀ hp hn)
  have hsq : (β ^ 2)⁻¹ ≤ ((1.3:ℝ)^2)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1.3^2)
      (pow_le_pow_left₀ (by norm_num) hβ 2)
  calc
    (1:ℝ) ≤ 0.075 * 1.3 ^ 14 * (1 - (1.3 ^ 2)⁻¹) := by norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num))
      (sub_le_sub_left hsq _) (by norm_num) (by positivity)

private theorem normal {j : ℕ} (hj : ¬Waived j) : rate13 j = 0.075 := by
  unfold Waived at hj
  unfold rate13
  split_ifs <;> first | rfl | omega

private theorem term_pos {m rate : ℝ} {a c r h : ℕ} (_hβ : 1 < β)
    (hp : 0 < share β m rate 13 c a r h) : credit β rate (c+r) h < m := by
  by_contra! hle
  unfold credit at hle
  unfold share at hp
  rw [max_eq_right (sub_nonpos.mpr hle),mul_zero] at hp
  exact lt_irrefl _ hp

private theorem term_eq {m rate : ℝ} {a c r h : ℕ} (hβ : 1 < β)
    (hp : 0 < share β m rate 13 c a r h) :
    share β m rate 13 c a r h =
      β⁻¹^a * ((m - credit β rate (c+r) h) * β⁻¹^(2*r+h)) := by
  have ht := term_pos hβ hp
  change (β ^ (a+r+h+r))⁻¹ * max (m - credit β rate (c+r) h) 0 = _
  rw [max_eq_left (sub_nonneg.mpr ht.le),← inv_pow,
    show a+r+h+r = a+(2*r+h) by omega,pow_add]
  ring

private theorem key_label_map (hs : ResetShape s) (hy : y ⊆ s) :
    key ((s ++ y).map (label s)) = key (s ++ y) := by
  apply key_map (letters hs hy)
  intro x hx z hz h
  exact label_inj hs (palette hy (List.mem_toFinset.mp hx))
    (palette hy (List.mem_toFinset.mp hz)) h

private theorem net_raw (hs : ResetShape s) (hy : y ⊆ s) (hg : Good (s ++ y))
    (ht : s.length + y.length ≤ 13) (hc : 13 ≤ σ.cut) (hb : Sound σ B)
    {k : ℕ} (hk : k < 13) :
    net σ B (s ++ y) k = raw σ B ((s ++ y).map (label s)) k := by
  have hv := valid_key (letters hs hy) hg
    (by rw [List.length_append]; have := hs.size; omega) (by rwa [List.length_append])
  rw [net,netCap,if_pos hk,raw,key_label_map hs hy,value_eq_key (letters hs hy),
    hb.exact _ hv _ (hk.trans_le hc)]

private theorem net_mass (t : Checked β σ B H U basic mass)
    (hs : ResetShape s) (hy : y ⊆ s) (hg : Good (s ++ y))
    (ht : s.length + y.length ≤ 13) (hc : 13 ≤ σ.cut) (hb : Sound σ B)
    (k : ℕ) : net σ B (s ++ y) k ≤ mass ((s ++ y).map (label s)) := by
  have hg' := history hs hy hg
  have ht' : ((s ++ y).map (label s)).length ≤ 13 := by simpa
  by_cases hk : k < 13
  · rw [net_raw hs hy hg ht hc hb hk]
    exact t.short _ _ hg' ht' k hk
  have h := t.long _ _ hg' ht'
  rw [key_label_map hs hy,List.length_map] at h
  have h3 : 3 ≤ (s ++ y).length := by rw [List.length_append]; have := hs.size; omega
  have he : trim (s ++ y) = s ++ y := by
    rw [trim,List.length_append,Nat.sub_eq_zero_of_le ht,List.drop_zero]
  rw [net,netCap,if_neg hk,Transport.cap,if_pos h3,he]
  by_cases hy0 : y = []
  · subst y
    rw [List.append_nil,if_pos hs]
    simp only [List.append_nil,if_true] at h
    exact max_le h (by simpa using t.nonneg (s.map (label s)))
  have hn : (s ++ y).length ≠ s.length := by
    rw [List.length_append]; have := List.length_pos_of_ne_nil hy0; omega
  rw [if_neg hn,sub_zero] at h
  split
  · exact max_le ((sub_le_self _ (by norm_num : (0:ℝ) ≤ 0.075)).trans h)
      (t.nonneg _)
  exact h

private theorem net_last (t : Checked β σ B H U basic mass)
    (hs : ResetShape s) (hy : y ⊆ s) (hg : Good (s ++ y))
    (ht : 14 ≤ s.length + y.length) (hw : Monotone σ.W) (hb : Sound σ B)
    (k : ℕ) : net σ B (s ++ y) k ≤ 1 := by
  have h3 : 3 ≤ (s ++ y).length := by rw [List.length_append]; omega
  have hsub : trim (s ++ y) <:+ s ++ y := List.drop_suffix _ _
  have ht' : (trim (s ++ y)).length = 13 := by
    rw [trim,List.length_drop,List.length_append]; omega
  have hc : (trim (s ++ y)).toFinset.card ≤ 3 :=
    (card_le_card (show (trim (s ++ y)).toFinset ⊆ (s ++ y).toFinset from fun _ hx =>
      List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hx)))).trans (letters hs hy)
  have hg' : Good (trim (s ++ y)) := by
    obtain ⟨p,hp⟩ := hsub
    rw [← hp] at hg
    exact hg.right
  have hcap : Transport.cap σ B (s ++ y) ≤ 1 := by
    rw [Transport.cap,if_pos h3]
    exact t.last _ (valid_key hc hg' (by omega) ht'.le) ((key_length hc).trans ht')
  rw [net,netCap]
  split
  · exact ((div_le_iff₀ (σ.hW k)).mpr (hb.cap hw (letters hs hy) hg k)).trans hcap
  split
  · exact max_le ((sub_le_self _ (by norm_num : (0:ℝ) ≤ 0.075)).trans hcap) zero_le_one
  exact hcap

private theorem live (t : Checked β σ B H U basic mass)
    (hβ : 1.3 ≤ β) (hc : 13 ≤ σ.cut) (hw : Monotone σ.W) (hb : Sound σ B)
    (hs : ResetShape s) (hy : y ⊆ s) (hg : Good (s ++ y)) {a h k : ℕ} (ha : s.length ≤ a)
    (hp : 0 < share β (net σ B (s ++ y) k) (rate13 (k+a+y.length)) 13 s.length a y.length h) :
    s.length + y.length ≤ 13 ∧ (s ++ y).map (label s) ∈ U s.length := by
  have hh : 1 < β := by linarith
  by_cases hn : s.length + y.length ≤ 9
  · exact ⟨by omega, t.active _ _ (history hs hy hg) (by simp; omega) (Or.inl (by simpa))⟩
  have lt := term_pos hh hp
  rw [normal (by unfold Waived; omega)] at lt
  have lt' := (credit_min hh _ _).trans_lt lt
  have hl : s.length + y.length ≤ 13 := by
    by_contra! he
    exact (beyond hβ he).not_gt (lt'.trans_le (net_last t hs hy hg he hw hb k))
  refine ⟨hl, t.active _ _ (history hs hy hg) (by simpa) (Or.inr ?_)⟩
  rw [List.length_map,List.length_append]
  exact lt'.trans_le (net_mass t hs hy hg hl hc hb k)

noncomputable def Checked.cost (t : Checked β σ B H U basic mass)
    (hβ : 1.3 ≤ β) (hc : 13 ≤ σ.cut) (hw : Monotone σ.W) (hb : Sound σ B)
    (hs : ResetShape s) : Cost β (net σ B) s H U basic mass where
  amount := amount β σ B s
  cover := amount_cover β σ B s
  nonneg := by
    rintro a ⟨y,h⟩
    exact (share_nonneg (by linarith : 0 < β) _ _ _ _ _ _ _).trans
      (amount_cover β σ B s a y h 0)
  support := by
    intro a y h ha hy hg _ hp
    obtain ⟨k,_,he⟩ := amount_eq β σ B s a y h
    rw [he] at hp
    exact (live t hβ hc hw hb hs hy hg ha hp).2
  large := by
    intro a y h ha hy hg _ _
    have hh : 1 < β := by linarith
    have hpos : 0 < β := by linarith
    obtain ⟨k,_,he⟩ := amount_eq β σ B s a y h
    rw [he]
    by_cases hp : 0 < share β (net σ B (s ++ y) k) (rate13 (k+a+y.length)) 13 s.length a y.length h
    · obtain ⟨hl,_⟩ := live t hβ hc hw hb hs hy hg ha hp
      rw [term_eq hh hp]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((sub_le_self _ (credit_nn hh _ _ _)).trans (net_mass t hs hy hg hl hc hb k))
        (by positivity)) (by positivity)
    apply (le_of_not_gt hp).trans
    exact mul_nonneg (by positivity) (mul_nonneg (t.nonneg _) (by positivity))
  small := by
    intro a y h ha hy hg hq h1 hH
    have hh : 1 < β := by linarith
    have hpos : 0 < β := by linarith
    obtain ⟨k,_,he⟩ := amount_eq β σ B s a y h
    rw [he]
    by_cases hp : 0 < share β (net σ B (s ++ y) k) (rate13 (k+a+y.length)) 13 s.length a y.length h
    · obtain ⟨hl,hu⟩ := live t hβ hc hw hb hs hy hg ha hp
      rw [term_eq hh hp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hc' := hs.size
      have hl' : ((s ++ y).map (label s)).length = s.length + y.length := by simp
      have hq' : 13 < min 13 a + (((s ++ y).map (label s)).length - s.length) + h := by omega
      by_cases hwv : Waived (k+a+y.length)
      · have hj : k+a+y.length ≤ 9 := by unfold Waived at hwv; omega
        have hv := t.exception _ _ (history hs hy hg) (by simpa) hu (min 13 a) h (by omega) (by omega) h1 hH hq'
          _ hwv (by omega)
        rw [hl',Nat.add_sub_cancel_left,show k+a+y.length - min 13 a - y.length = k by omega] at hv
        rw [net_raw hs hy hg hl hc hb (by omega : k < 13)]
        exact hv
      have hv := t.ordinary _ _ (history hs hy hg) (by simpa) hu (min 13 a) h (by omega) (by omega) h1 hH hq'
      rw [hl',Nat.add_sub_cancel_left] at hv
      rw [normal hwv]
      exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub (net_mass t hs hy hg hl hc hb k) le_rfl)
        (by positivity)) hv
    exact (le_of_not_gt hp).trans (by positivity)

end SquareFreeLists.PriceSupport

namespace SquareFreeLists.PriceSupport

/-- Test all possible repeated blocks starting at the first letter. -/
def clear (u : List ℕ) : Bool :=
  (List.range (u.length/2)).all fun i => !(u.take (i+1) == (u.drop (i+1)).take (i+1))

def good : List ℕ → Bool
  | [] => true
  | x :: xs => clear (x :: xs) && good xs

theorem good_iff (u : List ℕ) : good u = true ↔ Good u := by
  induction u with
  | nil =>
    simp only [good,true_iff]
    intro p x y hx he
    simp [hx] at he
  | cons x xs ih =>
    rw [good,Bool.and_eq_true,ih,clear,List.all_eq_true]
    constructor
    · rintro ⟨h,g⟩ p v y hv he
      cases p with
      | cons z zs =>
        exact g zs v y hv (List.cons.inj he).2
      | nil =>
        simp only [List.nil_append,List.append_assoc] at he
        rw [he] at h
        have hpos := List.length_pos_of_ne_nil hv
        have hi := h (v.length-1) (List.mem_range.mpr (by simp; omega))
        rw [Nat.sub_add_cancel hpos,List.take_append_of_le_length le_rfl,List.take_length,
          List.drop_left,List.take_append_of_le_length le_rfl,List.take_length] at hi
        simp at hi
    · intro hg
      refine ⟨?_,Good.right (l := [x]) hg⟩
      intro i _
      rw [Bool.not_eq_true',beq_eq_false_iff_ne]
      intro e
      let w := x :: xs
      let z := w.take (i+1)
      have hl : z ≠ [] := by simp [z,w]
      apply hg [] z ((w.drop (i+1)).drop (i+1)) hl
      have eq : z ++ (w.drop (i+1)).drop (i+1) = w.drop (i+1) := by
        unfold z w
        rw [e,List.take_append_drop]
      rw [List.nil_append,List.append_assoc,eq]
      exact (List.take_append_drop _ _).symm

def grow (u : List ℕ) : ℕ → List (List ℕ)
  | 0 => if good u then [u] else []
  | n+1 => if good u then u :: (grow (u ++ [0]) n ++ grow (u ++ [1]) n ++
      grow (u ++ [2]) n) else []

theorem grow_prefix {u v : List ℕ} {n : ℕ} (hv : v ∈ grow u n) : u <+: v := by
  induction n generalizing u with
  | zero =>
    rw [grow] at hv
    split at hv
    · rw [List.mem_singleton.mp hv]
    · contradiction
  | succ n ih =>
    rw [grow] at hv
    split at hv
    · simp only [List.mem_cons,List.mem_append] at hv
      rcases hv with rfl | ((h|h)|h)
      · exact List.prefix_refl _
      all_goals exact (List.prefix_append _ _).trans (ih h)
    · contradiction

private theorem children_disjoint (u : List ℕ) (n : ℕ) {x y : ℕ} (hne : x ≠ y) :
    List.Disjoint (grow (u ++ [x]) n) (grow (u ++ [y]) n) := by
  intro v h k
  obtain ⟨p,hp⟩ := grow_prefix h
  obtain ⟨q,hq⟩ := grow_prefix k
  have he := hp.trans hq.symm
  rw [List.append_assoc,List.append_assoc,List.append_cancel_left_eq] at he
  exact hne (List.cons.inj he).1

theorem grow_nodup (u : List ℕ) (n : ℕ) : (grow u n).Nodup := by
  induction n generalizing u with
  | zero => simp only [grow]; split <;> simp
  | succ n ih =>
    rw [grow]
    split
    · have h (x : ℕ) : u ∉ grow (u ++ [x]) n := by
        intro h
        have hlen := (grow_prefix h).length_le
        simp at hlen
      simp only [List.nodup_cons,List.mem_append,h,List.nodup_append,ih]
      simp
      constructor
      · rintro v hv _ hw rfl
        exact children_disjoint u n (show 0 ≠ 1 by decide) hv hw
      · rintro v (hv|hv) _ hw rfl
        · exact children_disjoint u n (show 0 ≠ 2 by decide) hv hw
        · exact children_disjoint u n (show 1 ≠ 2 by decide) hv hw
    · simp

theorem mem_grow {v : List ℕ} (hg : Good v) (hd : ∀ x ∈ v, x < 3)
    {u : List ℕ} {n : ℕ} (hp : u <+: v) (hl : v.length ≤ u.length + n) :
    v ∈ grow u n := by
  induction n generalizing u with
  | zero =>
    rw [hp.eq_of_length_le (by omega),grow,if_pos ((good_iff _).mpr hg)]
    simp
  | succ n ih =>
    obtain ⟨w,rfl⟩ := hp
    rw [grow,if_pos ((good_iff _).mpr hg.left)]
    cases w with
    | nil => simp
    | cons x xs =>
      have h := hd x (by simp)
      have hm := ih (u := u ++ [x]) ⟨xs,by simp⟩ (by simp at hl ⊢; omega)
      have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases this with rfl|rfl|rfl <;> simp [hm]

end SquareFreeLists.PriceSupport

namespace SquareFreeLists.PriceSupport

/-- Filter by the least possible ordinary credit, retaining all waivers. -/
def activeNat (m n : ℕ) : Bool :=
  n ≤ 9 || 75000 * 26021^n * (26021^2 - 20000^2) < m * 20000^n * 26021^2

def words (mass : List ℕ → ℕ) (c : ℕ) :=
  (grow (start c) (13-c)).filter fun u => activeNat (mass u) u.length

theorem words_nodup (mass : List ℕ → ℕ) (c : ℕ) : (words mass c).Nodup :=
  (grow_nodup _ _).filter _

/-- Round upward only after discounting the net charge. -/
def charge (x y rate n r h : ℕ) : ℕ :=
  let i := max (14-h) n
  let j := max 2 h
  let l := 2*r+h
  let den := 1000 * 20000^i * 26021^j
  let num := rate * 26021^i * (26021^j - 20000^j)
  Scaling.roundFee ((x * den - num * y) * 20000^l) (10^12) (y * den * 26021^l)

def rateNat (j : ℕ) : ℕ :=
  if j = 4 ∨ j = 5 then 0 else if j = 6 then 70 else if j = 9 then 64 else 75

def basicNat (mass : List ℕ → ℕ) (count : List ℕ → ℕ → ℕ) (W : ℕ → ℕ) (d : ℕ)
    (c a : ℕ) (u : List ℕ) (h : ℕ) : ℕ :=
  let r := u.length - c
  if 13 < a + r + h then
    let special := fun j =>
      if a+r ≤ j then
        let k := j-a-r
        charge (count u k * d) (W k) (rateNat j) u.length r h
      else 0
    max (charge (mass u) 1000000 75 u.length r h)
      (max (max (special 4) (special 5)) (max (special 6) (special 9)))
  else 0

end SquareFreeLists.PriceSupport

namespace SquareFreeLists.PriceSupport
open Transport

noncomputable def beta : ℝ := 26021 / 20000

private theorem activeNat_of {m n : ℕ} (ha : Active beta ((m:ℝ)/1000000) n) :
    activeNat m n = true := by
  rw [activeNat,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  refine ha.imp id ?_
  intro h
  unfold beta at h
  rw [div_pow] at h
  have ht : (75000:ℝ) * 26021^n * (26021^2 - 20000^2) < m * 20000^n * 26021^2 := by
    field_simp at h
    linarith
  exact_mod_cast (show ((75000 * 26021^n * (26021^2 - 20000^2) : ℕ) : ℝ) <
      ((m * 20000^n * 26021^2 : ℕ) : ℝ) by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_sub (by decide : 20000^2 ≤ 26021^2)] using ht)

private theorem int_bound (x y num den l : ℕ) (hy : 0 < y) (hd : 0 < den) :
    ((x:ℝ) / y - (num:ℝ) / den) * ((20000:ℝ) / 26021)^l ≤
      (Scaling.roundFee ((x * den - num * y) * 20000^l) (10^12) (y * den * 26021^l) : ℝ) / 10^12 := by
  let z := x * den - num * y
  let fee := Scaling.roundFee (z * 20000^l) (10^12) (y * den * 26021^l)
  have hz : (x:ℝ) * den - (num:ℝ) * y ≤ (z:ℝ) := by
    rw [sub_le_iff_le_add]
    have he : x*den ≤ z + num*y := by unfold z; omega
    exact_mod_cast he
  have h : (z:ℝ) * 20000^l * 10^12 ≤ (fee:ℝ) * (y * (den:ℝ) * 26021^l) := by
    exact_mod_cast Scaling.roundFee_ge (z * 20000^l) (10^12)
      (show 0 < y * den * 26021^l by positivity)
  have h' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz
    (show 0 ≤ (20000:ℝ)^l by positivity)) (show (0:ℝ) ≤ 10^12 by positivity)).trans h
  rw [div_pow]
  change _ ≤ (fee:ℝ) / 10^12
  field_simp
  linarith only [h']

theorem charge_le (x y rate n r h : ℕ) (hy : 0 < y) :
    ((x:ℝ) / y - credit beta ((rate:ℝ) / 1000) n h) * beta⁻¹^(2*r+h) ≤
      (charge x y rate n r h : ℝ) / 10^12 := by
  let i := max (14-h) n
  let j := max 2 h
  have he : credit beta ((rate:ℝ) / 1000) n h =
      ((rate * 26021^i * (26021^j - 20000^j) : ℕ) : ℝ) /
      ((1000 * 20000^i * 26021^j : ℕ) : ℝ) := by
    have hle : (20000:ℕ)^j ≤ 26021^j := Nat.pow_le_pow_left (by decide) j
    simp only [Nat.cast_mul,Nat.cast_sub hle,Nat.cast_pow,Nat.cast_ofNat]
    change _ * ((26021:ℝ)/20000)^i * (1 - (((26021:ℝ)/20000)^j)⁻¹) = _
    rw [div_pow,div_pow,inv_div]
    field_simp
  rw [he,beta,inv_div]
  exact int_bound _ _ _ _ _ hy (by positivity)

end SquareFreeLists.PriceSupport

namespace SquareFreeLists.PriceSupport
open Transport Reversal

def natLabels (u : List ℕ) : List Letter := u.map (Fin.ofNat 3)

theorem History.key_eq {u : List ℕ} {c : ℕ} (hu : History c u) :
    key u = natLabels u := by
  have hl : Pure.Label u (Fin.ofNat 3) := by
    intro x hx y hy he
    simpa only [Fin.val_ofNat,Nat.mod_eq_of_lt (hu.digits _ hx),
      Nat.mod_eq_of_lt (hu.digits _ hy)] using congrArg Fin.val he
  rw [Transport.key_eq hl]
  obtain ⟨t,ht⟩ := hu.initial
  have ha : ∃ l, u = 0::1::l := by
    rw [← ht,start]
    split <;> simp
  obtain ⟨l,rfl⟩ := ha
  have hd : Canonical.digit 0 1 = id := by
    funext a
    fin_cases a <;> rfl
  change Canonical.canon (0 :: 1 :: natLabels l) = 0 :: 1 :: natLabels l
  rw [Canonical.canon,show Canonical.second 0 (1 :: natLabels l) = 1 by rfl,hd,List.map_id]

theorem History.back {u : List ℕ} {c : ℕ} (hu : History c u) :
    (key u).map Fin.val = u := by
  rw [hu.key_eq,natLabels,List.map_map]
  have he : u.map (Fin.val ∘ Fin.ofNat 3) = u.map id := by
    apply List.map_inj_left.mpr
    intro x hx
    exact Nat.mod_eq_of_lt (hu.digits _ hx)
  simpa using he

private theorem special_le (m : List ℕ → ℕ) (f : List ℕ → ℕ → ℕ) (w : ℕ → ℕ) (d : ℕ)
    {c a h j : ℕ} {u : List ℕ} (hq : 13 < a + (u.length-c) + h) (hj : Waived j)
    (hk : a + (u.length-c) ≤ j) :
    charge (f u (j-a-(u.length-c)) * d) (w (j-a-(u.length-c))) (rateNat j) u.length
      (u.length-c) h ≤ basicNat m f w d c a u h := by
  simp only [basicNat,if_pos hq]
  apply le_max_of_le_right
  rcases hj with rfl|rfl|rfl|rfl
  · apply le_max_of_le_left; apply le_max_of_le_left; rw [if_pos hk]
  · apply le_max_of_le_left; apply le_max_of_le_right; rw [if_pos hk]
  · apply le_max_of_le_right; apply le_max_of_le_left; rw [if_pos hk]
  · apply le_max_of_le_right; apply le_max_of_le_right; rw [if_pos hk]

theorem rateNat_eq (j : ℕ) : rate13 j = (rateNat j : ℝ) / 1000 := by
  unfold rate13 rateNat
  split_ifs <;> norm_num

end SquareFreeLists.PriceSupport

namespace SquareFreeLists.PriceSupport
open Transport PriceCode
variable {α : Type} {s : List α} {β : ℝ} {σ : Scaling.Scales} {B : Book}
  {H : ℕ} {U : ℕ → Finset (List ℕ)} {basic : ℕ → ℕ → List ℕ → ℕ → ℕ}
  {mass : List ℕ → ℝ}

theorem tail (t : Checked β σ B (H+1) U basic mass) (hβ : 1.3 ≤ β)
    (hc : 13 ≤ σ.cut) (hw : Monotone σ.W) (hb : Sound σ B) (hs : ResetShape s)
    (a : ℕ) (y : List α) (h : ℕ) (ha : s.length ≤ a) (hy : y ⊆ s)
    (hg : Good (s ++ y)) (hH : 13 ≤ H) (hh : H+2 ≤ h) :
    amount β σ B s a (y,h) ≤ β⁻¹^a *
      (((basic s.length (min 13 a) ((s ++ y).map (label s)) (H+2) : ℝ) / 10^12) *
        β⁻¹^(h-(H+2))) := by
  have hp : 0 < β := by linarith
  obtain ⟨k,_,he⟩ := amount_eq β σ B s a y h
  let m := net σ B (s ++ y) k
  let j := k+a+y.length
  have ht : credit β (rate13 j) (s.length+y.length) (H+2) ≤
      credit β (rate13 j) (s.length+y.length) h := by
    simp only [credit,show 14-h = 0 by omega,show 14-(H+2) = 0 by omega]
    refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (mul_nonneg (rate13_nonneg _) (by positivity))
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (show 1 ≤ β by linarith) (max_le_max (le_refl 2) hh))
  rw [he,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((amount_cover β σ B s a y (H+2) k).trans
      ((t.cost hβ hc hw hb hs).small a y (H+2) ha hy hg (by omega) (by omega) (by omega)))
    (by positivity))
  change (β^(a+y.length+h+y.length))⁻¹ * max (m-credit β (rate13 j) (s.length+y.length) h) 0 ≤
    (β^(a+y.length+(H+2)+y.length))⁻¹ *
      max (m-credit β (rate13 j) (s.length+y.length) (H+2)) 0 * β⁻¹^(h-(H+2))
  rw [show a+y.length+h+y.length = (a+y.length+(H+2)+y.length)+(h-(H+2)) by omega,
    ← inv_pow,← inv_pow,pow_add,mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub le_rfl ht) le_rfl) (by positivity))
    (by positivity)
end SquareFreeLists.PriceSupport

namespace SquareFreeLists.PriceSupport
open Transport Reversal

/-- Prefix table in millionths, with the long upper bounds in units of
10⁻⁸ and integer short counts. Each W numerator uses one fixed denominator. -/
structure Rows where
  mass : List ℕ → ℕ
  count : List ℕ → ℕ → ℕ
  hi : List ℕ → ℕ
  W : ℕ → ℕ
  d : ℕ

def delta (u : List ℕ) : ℕ :=
  if u = [0,1,2] ∨ u = [0,1,0,2] then 75000 else 0

def Rows.row (T : Rows) (u : List ℕ) : Bool :=
  (u.length != 13 || T.mass u ≤ 1000000) &&
  (T.hi u ≤ 100 * (T.mass u + delta u)) &&
  (List.range 22).all (fun j =>
    T.count u j * T.d * 1000000 ≤
      (T.mass u + if j < 13 then 0 else delta u) * T.W j)

def Rows.check (T : Rows) : Bool :=
  (grow [0,1] 11).all fun u => u.length < 3 || T.row u

structure Rows.Link (T : Rows) (σ : Scaling.Scales) (B : Book) : Prop where
  cut : σ.cut = 22
  grid : σ.K = 100000000
  pos : 0 < T.d
  weight : ∀ j, j < 22 → (T.W j : ℝ) = T.d * σ.W j
  count : ∀ v, Valid v → ∀ j, j < 22 → B.count v j ≤ T.count (v.map Fin.val) j
  upper : ∀ v, Valid v → B.hi v ≤ T.hi (v.map Fin.val)

theorem valid_mem {v : List Letter} (hv : Valid v) : v.map Fin.val ∈ grow [0,1] 11 := by
  have hg : Good (v.map Fin.val) := by
    intro a b c hb he
    have h := congrArg (List.map (Fin.ofNat 3)) he
    have hi : (Fin.ofNat 3 ∘ (Fin.val : Letter → ℕ)) = id := by
      funext a; fin_cases a <;> rfl
    simp only [List.map_map,hi,List.map_id,List.map_append] at h
    exact hv.1 _ _ _ (by simpa using hb) h
  refine mem_grow hg ?_ ?_ (by have := hv.2.2.2; simp; omega)
  · intro x hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact z.isLt
  · have h3 := hv.2.2.1
    match v with
    | [] | [_] => simp at h3
    | a :: b :: xs =>
      have hn : b ≠ a := by
        rintro rfl
        exact hv.1 [] [b] xs (by simp) rfl
      rw [← hv.2.1]
      simp [Canonical.canon,Canonical.second,Canonical.digit,hn]

theorem History.valid {u : List ℕ} {c : ℕ} (hu : History c u) (hl : u.length ≤ 13) :
    Valid (key u) := by
  have hlen := hu.initial.length_le
  have h3 : 3 ≤ u.length := by unfold start at hlen; split at hlen <;> simp at hlen <;> omega
  have he : Pure.Label u (Fin.ofNat 3) := by
    intro x hx y hy he
    simpa only [Fin.val_ofNat,Nat.mod_eq_of_lt (hu.digits _ hx),
      Nat.mod_eq_of_lt (hu.digits _ hy)] using congrArg Fin.val he
  exact valid_key he.small hu.good h3 hl

theorem History.delta_le {u : List ℕ} {c : ℕ} (hu : History c u) :
    delta u ≤ if u.length = c then 75000 else 0 := by
  obtain ⟨w,rfl⟩ := hu.initial
  have hc := hu.shape
  rcases hc with rfl | rfl <;> cases w <;> simp [delta,start]

end SquareFreeLists.PriceSupport

namespace SquareFreeLists.PriceSupport.Rows
open Transport Reversal Finset

variable {T : Rows} {σ : Scaling.Scales} {B : Book} {v : List Letter}

private theorem valid_row (h : T.check = true) (hv : Valid v) :
    T.row (v.map Fin.val) = true := by
  have hx := List.all_eq_true.mp h _ (valid_mem hv)
  have h3 := hv.2.2.1
  simpa [List.length_map,not_lt.mpr h3] using hx

private theorem ratio (l : T.Link σ B) (hv : Valid v) {k m : ℕ} (hk : k < 22)
    (h : T.count (v.map Fin.val) k * T.d * 1000000 ≤ m * T.W k) :
    (B.count v k : ℝ) / σ.W k ≤ (m:ℝ) / 1000000 := by
  have he : (T.count (v.map Fin.val) k : ℝ) * T.d * 1000000 ≤ (m:ℝ) * T.W k :=
    by exact_mod_cast h
  rw [l.weight _ hk] at he
  have hp : (0:ℝ) < T.d := Nat.cast_pos.mpr l.pos
  have hu := Nat.cast_le (α := ℝ) |>.mpr (l.count v hv k hk)
  rw [div_le_div_iff₀ (σ.hW k) (by norm_num)]
  apply le_trans (mul_le_mul_of_nonneg_right hu (by norm_num))
  exact le_of_mul_le_mul_left (by linarith only [he]) hp

theorem envelope_le (l : T.Link σ B) (h : T.check = true) (hv : Valid v) :
    envelope σ B v ≤ ((T.mass (v.map Fin.val) : ℝ) + delta (v.map Fin.val)) / 1000000 := by
  have hr := valid_row h hv
  simp only [row,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hr
  rw [envelope,l.grid]
  apply max_le
  · have HH : (B.hi v:ℝ) ≤ 100 * ((T.mass (v.map Fin.val):ℝ) + delta (v.map Fin.val)) := by
      exact_mod_cast (l.upper v hv).trans hr.1.2
    push_cast
    linarith only [HH]
  apply Finset.sup'_le
  intro j hj
  rw [l.cut] at hj
  have he := hr.2 j (by simpa using hj)
  have hu := ratio l hv (mem_range.mp hj) he
  push_cast at hu
  split at hu
  · simpa using (hu.trans (div_le_div_of_nonneg_right
      (add_le_add le_rfl (Nat.cast_nonneg (α := ℝ) (delta (v.map Fin.val)))) (by norm_num)))
  exact hu

theorem checked (l : T.Link σ B) (h : T.check = true) (H : ℕ) :
    Checked beta σ B H (fun c => (PriceSupport.words T.mass c).toFinset)
      (basicNat T.mass T.count T.W T.d) (fun u => (T.mass u:ℝ) / 1000000) where
  last := by
    intro v hv hl
    have hr := valid_row h hv
    simp only [row,Bool.and_eq_true] at hr
    have hm : T.mass (v.map Fin.val) ≤ 1000000 := by simpa [hl] using hr.1.1
    have hd : delta (v.map Fin.val) = 0 := by
      unfold delta
      split
      · rename_i hh
        rcases hh with he|he <;> have hh' := congrArg List.length he <;> simp [hl] at hh'
      rfl
    have he := envelope_le l h hv
    rw [hd,Nat.cast_zero,add_zero] at he
    apply he.trans
    rw [div_le_iff₀ (by norm_num),one_mul]
    exact_mod_cast hm
  short := by
    intro c u hu hl k hk
    have hv := hu.valid hl
    have hr := valid_row h hv
    simp only [row,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hr
    have he := hr.2 k (List.mem_range.mpr (by omega))
    simp only [if_pos hk,add_zero] at he
    simpa only [raw,hu.back] using ratio l hv (by omega : k < 22) he
  long := by
    intro c u hu hl
    have he := envelope_le l h (hu.valid hl)
    rw [hu.back] at he
    have hd := hu.delta_le
    split <;> rename_i hx
    · rw [if_pos hx] at hd
      have hh : (delta u:ℝ) ≤ 75000 := by exact_mod_cast hd
      linarith
    · rw [if_neg hx] at hd
      rw [Nat.eq_zero_of_le_zero hd,Nat.cast_zero,add_zero] at he
      simpa only [sub_zero]
  nonneg := by intro u; positivity
  active := by
    intro c u hu hl ha
    apply List.mem_toFinset.mpr
    have he : (start c).length = c := by rcases hu.shape with rfl|rfl <;> rfl
    exact List.mem_filter.mpr ⟨mem_grow hu.good hu.digits hu.initial (by omega),activeNat_of ha⟩
  ordinary := by
    intro c u _ _ _ a h' _ _ _ _ hq
    have he := charge_le (T.mass u) 1000000 75 u.length (u.length-c) h' (by decide)
    rw [show ((75:ℕ):ℝ) / 1000 = 0.075 by norm_num] at he
    refine he.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by norm_num))
    simp only [basicNat,if_pos hq]
    exact le_max_left _ _
  exception := by
    intro c u hu hl _ a h' _ _ _ _ hq j hj hk
    let k := j-a-(u.length-c)
    have hk' : k < 22 := by unfold k; unfold Waived at hj; omega
    have hw := l.weight k hk'
    have hd : (0:ℝ) < T.d := Nat.cast_pos.mpr l.pos
    have hw' : 0 < T.W k := Nat.cast_pos (α := ℝ) |>.mp
      (hw ▸ mul_pos hd (σ.hW k) : (0:ℝ) < T.W k)
    have hm : raw σ B u k ≤ ((T.count u k * T.d : ℕ):ℝ) / T.W k := by
      have hh := l.count _ (hu.valid hl) k hk'
      rw [hu.back] at hh
      rw [raw,Nat.cast_mul,hw,← mul_div_mul_left _ _ hd.ne']
      rw [mul_comm (T.d:ℝ)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) hd.le)
        (mul_pos hd (σ.hW k)).le
    have hb : 0 < beta := by unfold beta; norm_num
    rw [rateNat_eq]
    refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub hm le_rfl) (by positivity))
      ((charge_le _ _ _ _ _ _ hw').trans ?_)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (special_le _ _ _ _ hq hj hk)) (by norm_num)

end SquareFreeLists.PriceSupport.Rows

namespace SquareFreeLists.PriceTrie
open FirstPrice PriceCode

variable {α : Type} {s Y : List α} {H m n c i : ℕ} {D : Table}

noncomputable def lift (H : ℕ) (D : Table) (s : List α) (i : ℕ) (Y : List α) : ℝ :=
  (D s.length i ((Y.map (PriceCode.label s)).drop (Y.length-H)) : ℝ) / 10^12

def up (x y : ℕ) : ℕ := (x+y-1)/y

theorem up_bound (x y : ℕ) (hy : 0 < y) : (x : ℝ) ≤ (up x y : ℝ) * y := by
  have he := Nat.mod_add_div (x+y-1) y
  have ht := Nat.mod_lt (x+y-1) hy
  have h : x ≤ up x y * y := by
    rw [up,Nat.mul_comm]
    omega
  exact_mod_cast h

def quoted (m n : ℕ) (D : Table) : Table :=
  fun c i Y => up (D c i Y * n^i) (m^i * 10^6)

theorem covers (hm : 0 < m) (_hn : 0 < n) (hs : ResetShape s) (hH : 10 ≤ H) :
    Covers s ((m : ℝ) / n) (lift H D s) (quoted m n D) := by
  intro a ha Y _ _ hsize
  have := hs.size
  have hY : Y.length - H = 0 := by omega
  rw [lift,hY,List.drop_zero,quoted,inv_div,div_pow]
  have h := up_bound (D s.length a (Y.map (label s)) * n^a) (m^a * 10^6) (by positivity)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  field_simp
  linarith

/-- Least significant base-four digit is the next letter to test. -/
def pack : List ℕ → ℕ
  | [] => 0
  | x::xs => x + 4 * pack xs

private theorem pack_append (A B : List ℕ) :
    pack (A++B) = pack A + 4^A.length * pack B := by
  induction A with
  | nil => simp [pack]
  | cons x A ih => rw [List.cons_append,pack,ih,pack,List.length_cons,pow_succ]; ring

private theorem pack_lt {A : List ℕ} (ha : ∀ x ∈ A, x < 4) :
    pack A < 4^A.length := by
  induction A with
  | nil => simp [pack]
  | cons x A ih =>
    have hx := ha x (by simp)
    have := ih (fun y hy => ha y (by simp [hy]))
    rw [pack,List.length_cons,pow_succ]
    omega

private theorem pack_inj {A B : List ℕ}
    (ha : ∀ x ∈ A, x < 4) (hb : ∀ x ∈ B, x < 4)
    (hl : A.length = B.length) (hp : pack A = pack B) : A = B := by
  induction A generalizing B with
  | nil => simpa using hl.symm
  | cons x A ih =>
    cases B with
    | nil => simp at hl
    | cons y B =>
      rw [pack,pack] at hp
      have hx := ha x (by simp)
      have hy := hb y (by simp)
      rw [List.length_cons,List.length_cons] at hl
      exact congrArg₂ List.cons (by omega) (ih (fun z hz => ha z (by simp [hz]))
        (fun z hz => hb z (by simp [hz])) (by omega) (by omega))

def good (x : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => good x k && !(x % (4^(k+1)) == (x / 4^(k+1)) % 4^(k+1))

def clearPrefix (Y : List ℕ) (k : ℕ) := good (pack Y) k
def mx (a b : ℕ) := a + (b - a)
private theorem mx_eq (a b : ℕ) : mx a b = max a b := by unfold mx; omega

private theorem diff {Z : List ℕ} (hg : Good Z) (hz : ∀ x ∈ Z, x < 4)
    (k : ℕ) (hk : 2*k ≤ Z.length) (hp : 0 < k) :
    pack Z % 4^k ≠ pack Z / 4^k % 4^k := by
  let A := Z.take k
  let B := (Z.drop k).take k
  let C := (Z.drop k).drop k
  have e : Z = A ++ (B ++ C) := by simp [A,B,C]
  have ha : A.length = k := by rw [List.length_take]; omega
  have hb : B.length = k := by rw [List.length_take,List.length_drop]; omega
  have hA : ∀ x ∈ A, x < 4 := fun x h => hz x (e.symm ▸ List.mem_append_left _ h)
  have hB : ∀ x ∈ B, x < 4 :=
    fun x h => hz x (e.symm ▸ List.mem_append_right _ (List.mem_append_left _ h))
  have la := pack_lt hA
  have lb := pack_lt hB
  rw [ha] at la
  rw [hb] at lb
  intro he
  rw [e,pack_append,ha,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt la,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt la,zero_add,
    pack_append,hb,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lb] at he
  have eq := pack_inj hA hB (ha.trans hb.symm) he
  exact hg [] A C (by intro h; rw [h,List.length_nil] at ha; omega)
    (by rw [← eq] at e; simpa [List.append_assoc] using e)

theorem good_prefix {Z : List ℕ} (hg : Good Z) (hz : ∀ x ∈ Z, x < 4)
    (k : ℕ) (hk : 2*k ≤ Z.length) : clearPrefix Z k = true := by
  unfold clearPrefix
  induction k with
  | zero => rfl
  | succ k ih => simp [good,ih (by omega),diff hg hz _ hk (by omega)]

abbrev Roots := ℕ → ℕ → ℕ

def stop (m n : ℕ) (D : Table) (root : Roots) (c i : ℕ) (Y : List ℕ) : ℕ :=
  let k := Y.length + 1
  D c i Y + up (root c (min 13 (i+k)) * n^k) (m^k)

/-- Maximize over all legal left extensions in one backwards traversal. -/
def trie (m n : ℕ) (D : Table) (root : Roots) (c i : ℕ) : ℕ → List ℕ → ℕ
  | 0, Y => stop m n D root c i Y
  | k+1, Y =>
    let child := fun x => if clearPrefix (x::Y) ((Y.length+1)/2) then
        trie m n D root c i k (x::Y) else 0
    mx (stop m n D root c i Y) (mx (child 0) (mx (child 1) (child 2)))

def reserve (H m n : ℕ) (D : Table) (root : Roots) : Table :=
  fun c i Y => trie m n D root c i (H - Y.length) Y

/-- No node witnesses are required apart from the 21 blank prices. -/
def check (H m n : ℕ) (D : Table) (root : Roots) : Bool :=
  [3,4].all fun c => (List.range (14-c)).all fun j =>
    decide (reserve H m n D root c (c+j) [] ≤ root c (c+j))

variable {root : Roots}

theorem check_root (hc : c = 3 ∨ c = 4) (hi : c ≤ i) (hi' : i ≤ 13)
    (h : check H m n D root = true) :
    reserve H m n D root c i [] ≤ root c i := by
  have he := List.all_eq_true.mp (List.all_eq_true.mp h c (by simp; tauto)) (i-c)
    (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le hi] using he

theorem stop_le (Z : List ℕ) :
    stop m n D root c i Z ≤ reserve H m n D root c i Z := by
  unfold reserve
  cases H - Z.length
  · exact le_rfl
  · rw [trie,mx_eq]; exact le_max_left _ _

theorem prepend {Z : List ℕ} {x : ℕ} (hg : Good (x::Z)) (hx : x < 3)
    (hz : ∀ y ∈ x::Z, y < 4) (hl : Z.length < H) :
    reserve H m n D root c i (x::Z) ≤ reserve H m n D root c i Z := by
  unfold reserve
  rw [List.length_cons, show H - Z.length = H - (Z.length+1) + 1 by omega,trie]
  simp only [mx_eq]
  apply le_trans _ (le_max_right _ _)
  have he := good_prefix hg hz ((Z.length+1)/2) (by simp; omega)
  have hcases : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact le_trans (by simp [he]) (le_max_left _ _)
  · exact le_trans (by simp [he]) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (by simp [he]) (le_trans (le_max_right _ _) (le_max_right _ _))

theorem stop_real (hm : 0 < m) (hn : 0 < n) (hc : c = 3 ∨ c = 4)
    (hi : c ≤ i) (h : check H m n D root = true) (Z : List ℕ) :
    (D c i Z : ℝ) / 10^12 + ((m : ℝ) / n)⁻¹ ^ (Z.length+1) *
      ((reserve H m n D root c (min 13 (i+(Z.length+1))) [] : ℝ) / 10^12) ≤
      (reserve H m n D root c i Z : ℝ) / 10^12 := by
  let k := Z.length+1
  let j := min 13 (i+k)
  have hb : (reserve H m n D root c j [] : ℝ) ≤ (root c j : ℝ) := by
    exact_mod_cast check_root hc (show c ≤ j by unfold j; omega) (min_le_left _ _) h
  apply le_trans _ (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (stop_le Z)) (by positivity : (0:ℝ) ≤ 10^12))
  simp only [stop,Nat.cast_add,add_div,inv_div,div_pow]
  apply add_le_add le_rfl
  have hu := up_bound (root c j * n^k) (m^k) (by positivity)
  simp only [Nat.cast_mul,Nat.cast_pow] at hu
  have he := (mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ (n:ℝ)^k)).trans hu
  change (n:ℝ)^k / (m:ℝ)^k * ((reserve H m n D root c j [] : ℝ) / 10^12) ≤
    (up (root c j * n^k) (m^k) : ℝ) / 10^12
  field_simp
  linarith

theorem stable (x : α) (hl : H ≤ Y.length) :
    lift H D s i (x::Y) = lift H D s i Y := by
  simp only [lift,List.length_cons,List.map_cons,show Y.length+1-H = Y.length-H+1 by omega,
    List.drop_succ_cons]

theorem bounds (hm : n < m) (hn : 0 < n) (hs : ResetShape s) (hH : 10 ≤ H)
    (h : check H m n D root = true) :
    Bounds ((m : ℝ) / n) 13 s.length (fun Z => Good Z ∧ Z ⊆ s)
      (lift H D s) (lift H (reserve H m n D root) s) := by
  have hc := hs.size
  have hb : 1 < (m:ℝ) / n := (one_lt_div (by positivity)).mpr (by exact_mod_cast hm)
  apply boundsOfCutoff H hb (by omega) (by omega)
  · intro z Z hz
    exact ⟨Good.right (l := [z]) hz.1,(List.cons_subset.mp hz.2).2⟩
  · intro i _ _
    unfold lift
    positivity
  · intro i hi _ Z _ hl
    have he := stop_real (hn.trans hm) hn hc hi h (Z.map (label s))
    simpa only [lift,List.length_map,List.length_nil,Nat.zero_sub,
      Nat.sub_eq_zero_of_le hl,List.drop_zero,List.map_nil] using he
  · intro i _ _ z Z hz hl
    simp only [lift,List.map_cons,List.length_cons,
      Nat.sub_eq_zero_of_le (show Z.length+1 ≤ H from hl),
      Nat.sub_eq_zero_of_le hl.le,List.drop_zero]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    refine prepend (PriceSupport.good_map hs hz.2 hz.1)
      (PriceSupport.label_lt hs ((List.cons_subset.mp hz.2).1)) ?_ (by simpa)
    intro y hy
    change y ∈ (z::Z).map (label s) at hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (PriceSupport.label_lt hs (hz.2 hx)).trans (by decide)
  · intro i _ _ z Z _ hl
    exact ⟨stable z hl, stable z hl⟩


/-- Empty-node witnesses for the 28-letter Q22 calculation. -/
def roots28 : Roots
  | 3, i => [139224787512,172980063525,213823063228,270036150146,310598495902,
      348502641623,382208914602,417040402220,433098387654,514211090511,519628243569][i-3]?.getD 0
  | 4, i => [120998578604,147576287478,174782796674,197655228636,216742049604,
      223715776652,223715776652,223715776652,233047981184,233047981184][i-4]?.getD 0
  | _, _ => 0

/-- Check all offsets of both shapes at once. -/
def row (m n : ℕ) (D : Table) (root : Roots) (Z : List ℕ) : Bool :=
  [3,4].all fun c => (List.range (14-c)).all fun j =>
    decide (stop m n D root c (c+j) Z ≤ root c (c+j))

theorem row_ok (Z : List ℕ) (h : row m n D root Z = true) (c i : ℕ)
    (hc : c = 3 ∨ c = 4) (hi : c ≤ i) (hi' : i ≤ 13) :
    stop m n D root c i Z ≤ root c i := by
  have he := List.all_eq_true.mp (List.all_eq_true.mp h c (by simp; tauto)) (i-c)
    (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le hi] using he

/-- Share each legal suffix and each palette compatibility test across all 21 offsets.
Rejected children, including synthetic roots of subtrees, impose no obligation. -/
def visit (valid : List ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, Z => !clearPrefix Z (Z.length/2) || valid Z
  | k+1, Z => !clearPrefix Z (Z.length/2) ||
    (valid Z && visit valid k (0::Z) && visit valid k (1::Z) && visit valid k (2::Z))

variable {valid : List ℕ → Bool}

theorem join {k : ℕ} {Z : List ℕ}
    (hs : valid Z = true)
    (h0 : visit valid k (0::Z) = true)
    (h1 : visit valid k (1::Z) = true)
    (h2 : visit valid k (2::Z) = true) :
    visit valid (k+1) Z = true := by simp [visit,hs,h0,h1,h2]

private theorem trie_le (hok : ∀ Z, valid Z = true → stop m n D root c i Z ≤ root c i)
    {k : ℕ} {Z : List ℕ} (h : visit valid k Z = true) (hg : clearPrefix Z (Z.length/2)) :
    trie m n D root c i k Z ≤ root c i := by
  induction k generalizing Z with
  | zero => exact hok Z (by simpa [visit,hg] using h)
  | succ k ih =>
    simp only [visit,hg,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
    have child (x : ℕ) (hv : visit valid k (x::Z) = true) :
        (if clearPrefix (x::Z) ((Z.length+1)/2) then trie m n D root c i k (x::Z)
          else 0) ≤ root c i := by
      split
      · exact ih hv (by assumption)
      · exact Nat.zero_le _
    rw [trie]
    simp only [mx_eq]
    exact max_le (hok Z h.1.1.1) (max_le (child 0 h.1.1.2)
      (max_le (child 1 h.1.2) (child 2 h.2)))

theorem verify (h : visit valid H [] = true)
    (hok : ∀ Z, valid Z = true → ∀ c i, c = 3 ∨ c = 4 → c ≤ i → i ≤ 13 →
      stop m n D root c i Z ≤ root c i) : check H m n D root = true := by
  apply List.all_eq_true.mpr
  intro c hc
  apply List.all_eq_true.mpr
  intro j hj
  simp at hc hj
  apply decide_eq_true
  exact trie_le (fun Z hZ => hok Z hZ c (c+j) hc (by omega) (by omega)) h rfl

end SquareFreeLists.PriceTrie

namespace SquareFreeLists.PriceSum
open Finset FirstPrice PriceCode PriceSupport
open scoped Classical
noncomputable section
variable {α : Type} {s Y y : List α} {a h H : ℕ}

def suffixN {γ : Type} (z : List γ) (j : ℕ) := z.drop (z.length-j)

def historyKey (s Y : List α) (H : ℕ) : List ℕ :=
  (Y.map (label s)).drop (Y.length-H)

def applicable (u z : List ℕ) (h : ℕ) : Prop :=
  Good (u ++ suffixN z (h-1)) ∧ ¬(u.getLastD 0 :: suffixN z (h-1) <:+ z)

def code (s : List α) (k : List α × ℕ) := ((s ++ k.1).map (label s), k.2)

theorem cut_suffix (s Y : List α) (hH : h ≤ H+1) :
    suffixN (historyKey s Y H) (h-1) = (Y.drop (Y.length-(h-1))).map (label s) := by
  simp only [suffixN, historyKey, List.length_drop, List.length_map, List.drop_drop,
    List.map_drop]
  congr 1
  omega

theorem mapped (hs : ResetShape s) (hy : Y ⊆ s)
    (ha : Admissible s Y 13 a y h) (hH : h ≤ H+1) :
    applicable ((s ++ y).map (label s)) (historyKey s Y H) h := by
  unfold applicable
  rw [cut_suffix s Y hH]
  have hy' := List.Subset.trans (List.drop_subset (Y.length-(h-1)) Y) hy
  have hu : s ++ y ⊆ s := List.append_subset.mpr ⟨List.Subset.refl _, ha.palette⟩
  constructor
  · rw [← List.map_append]
    exact good_map hs (List.append_subset.mpr ⟨hu, hy'⟩) ha.append
  · intro hh
    have hne : s ++ y ≠ [] := by
      have hsize := hs.size
      intro he
      have := congrArg List.length he
      simp only [List.length_append,List.length_nil] at this
      omega
    have hlast : decodeLabel hs (((s ++ y).map (label s)).getLastD 0) = (s ++ y).getLast hne := by
      have hback := back hs hu
      generalize s ++ y = u at hback hne ⊢
      induction u using List.reverseRecOn with
      | nil => contradiction
      | append_singleton u b _ =>
        simp [List.map_append] at hback
        have hh (w : List ℕ) : (w ++ [label s b]).getLastD 0 = label s b := by
          cases w <;> simp [List.getLastD]
        simpa [hh] using hback.2
    have hpre := hh.trans (List.drop_suffix (Y.length-H) (Y.map (label s)))
    obtain ⟨l,hl⟩ := List.IsSuffix.map (decodeLabel hs) hpre
    rw [back hs hy, List.map_cons, back hs hy', hlast] at hl
    exact ha.mismatch l _ _ (by simpa using hl.symm)
      (List.dropLast_append_getLast hne).symm
variable {U : ℕ → Finset (List ℕ)} {basic : ℕ → ℕ → List ℕ → ℕ → ℕ}
  {mass : List ℕ → ℝ} {β : ℝ} {M : List α → ℕ → ℝ}

def eligible (s : List α) (U : ℕ → Finset (List ℕ)) (a : ℕ) (Y : List α) :
    Set (List α × ℕ) :=
  {k | Admissible s Y 13 a k.1 k.2 ∧ (code s k).1 ∈ U s.length}

theorem inj (hs : ResetShape s) :
    Set.InjOn (code s) (eligible s U a Y) := by
  rintro ⟨y,h⟩ hy ⟨z,k⟩ hz he
  simp only [code,Prod.mk.injEq,List.map_append,List.append_cancel_left_eq] at he
  exact Prod.ext (map_inj hs hy.1.palette hz.1.palette he.1) he.2

theorem finite (hs : ResetShape s) (U : ℕ → Finset (List ℕ)) (a : ℕ) (Y : List α) :
    (eligible s U a Y).Finite := by
  apply Set.Finite.of_finite_image _ (inj hs)
  refine ((U s.length ×ˢ Ioc 0 (Y.length+1)).finite_toSet).subset ?_
  rintro _ ⟨k,hk,rfl⟩
  exact mem_product.mpr ⟨hk.2, mem_Ioc.mpr hk.1.fits⟩

def keys (hs : ResetShape s) (U : ℕ → Finset (List ℕ)) (a : ℕ) (Y : List α) :=
  (finite hs U a Y).toFinset

@[simp] theorem mem_keys (hs : ResetShape s) {k : List α × ℕ} :
    k ∈ keys hs U a Y ↔ Admissible s Y 13 a k.1 k.2 ∧ (code s k).1 ∈ U s.length :=
  Set.Finite.mem_toFinset _

private theorem compare (hs : ResetShape s)
    (A : Finset (List α × ℕ)) (hA : A ⊆ keys hs U a Y) (B : Finset ℕ)
    (hB : ∀ k ∈ A, k.2 ∈ B)
    (f : List α × ℕ → ℝ) (g : List ℕ → ℕ → ℝ)
    (hn : ∀ u ∈ U s.length, ∀ j ∈ B, 0 ≤ g u j)
    (hle : ∀ k ∈ A, f k ≤ g (code s k).1 k.2) :
    ∑ k ∈ A, f k ≤ ∑ u ∈ U s.length, ∑ j ∈ B, g u j := by
  let G := fun k : List ℕ × ℕ => g k.1 k.2
  have hsub : A.image (code s) ⊆ U s.length ×ˢ B := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨((mem_keys hs).mp (hA hk)).2, hB k hk⟩
  have hi : Set.InjOn (code s) (↑A) := (inj (U := U) (a := a) (Y := Y) hs).mono
    (fun _ hk => (mem_keys hs).mp (hA hk))
  calc
    _ ≤ ∑ k ∈ A, G (code s k) := sum_le_sum hle
    _ = ∑ k ∈ A.image (code s), G k := (sum_image hi).symm
    _ ≤ ∑ k ∈ U s.length ×ˢ B, G k := sum_le_sum_of_subset_of_nonneg hsub
      (fun k hk _ => hn _ (mem_product.mp hk).1 _ (mem_product.mp hk).2)
    _ = _ := sum_product _ _ G

def subtotal (U : ℕ → Finset (List ℕ)) (basic : ℕ → ℕ → List ℕ → ℕ → ℕ)
    (c i : ℕ) (z : List ℕ) : ℕ :=
  ∑ u ∈ U c, ∑ j ∈ Ioc 0 (z.length+1), if applicable u z j then basic c i u j else 0

def remainder (β : ℝ) (H : ℕ) (U : ℕ → Finset (List ℕ)) (mass : List ℕ → ℝ)
    (c : ℕ) : ℝ :=
  ∑ u ∈ U c, mass u * β⁻¹^(2*(u.length-c)) * ((β^(H+1))⁻¹ / (β-1))

theorem short_bound (hs : ResetShape s) (C : Cost β M s H U basic mass)
    (hβ : 1 < β) (ha : s.length ≤ a) (hy : Y ⊆ s) :
    ∑ k ∈ (keys hs U a Y).filter (fun k => k.2 ≤ H+1), C.amount a k ≤
      β⁻¹^a * ((subtotal U basic s.length (min 13 a) (historyKey s Y H) : ℝ) / 10^12) := by
  let z := historyKey s Y H
  let g := fun (u : List ℕ) (j : ℕ) => β⁻¹^a *
    ((↑(if applicable u z j then basic s.length (min 13 a) u j else 0) : ℝ) / 10^12)
  have hp : 0 < β := zero_lt_one.trans hβ
  refine le_trans (compare hs _ (filter_subset _ _) (Ioc 0 (z.length+1)) ?_ (C.amount a) g ?_ ?_) ?_
  · intro k hk
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    have hfit := ((mem_keys hs).mp hk).1.fits
    simp only [mem_Ioc,z,historyKey,List.length_drop,List.length_map]
    omega
  · intro u _ j _
    dsimp [g]
    positivity
  · rintro ⟨y,j⟩ hk
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    have h := ((mem_keys hs).mp hk).1
    dsimp only [code,g]
    rw [if_pos (mapped hs hy h hk')]
    exact C.small a y j ha h.palette h.good h.period h.fits.1 hk'
  · simp only [g, z, subtotal, Nat.cast_sum, div_eq_mul_inv, sum_mul, mul_sum]
    exact le_rfl

theorem long_bound (hs : ResetShape s) (C : Cost β M s H U basic mass)
    (hβ : 1 < β) (ha : s.length ≤ a) (hm : ∀ u ∈ U s.length, 0 ≤ mass u) (Y : List α) :
    ∑ k ∈ (keys hs U a Y).filter (fun k => ¬k.2 ≤ H+1), C.amount a k ≤
      β⁻¹^a * remainder β H U mass s.length := by
  let g := fun (u : List ℕ) (j : ℕ) => β⁻¹^a *
    (mass u * β⁻¹^(2*(u.length-s.length)) * (β^j)⁻¹)
  have hp : 0 < β := zero_lt_one.trans hβ
  refine le_trans (compare hs _ (filter_subset _ _) (Ioc (H+1) (Y.length+1)) ?_
    (C.amount a) g ?_ ?_) ?_
  · intro k hk
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    exact mem_Ioc.mpr ⟨lt_of_not_ge hk',((mem_keys hs).mp hk).1.fits.2⟩
  · intro u hu j _
    have := hm u hu
    dsimp [g]
    positivity
  · rintro ⟨y,j⟩ hk
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    have h := ((mem_keys hs).mp hk).1
    simpa only [g, code, List.length_map, List.length_append, Nat.add_sub_cancel_left,
      pow_add, inv_pow, mul_assoc] using C.large a y j ha h.palette h.good h.period (lt_of_not_ge hk')
  · rw [remainder,mul_sum]
    refine sum_le_sum fun u hu => ?_
    dsimp only [g]
    rw [← mul_sum,← mul_sum]
    have := hm u hu
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (ternary_tail hβ _ _) (by positivity)) (by positivity)

/-- Assemble reset prices from a finite lookup table and the bound on each
individual share. The keys themselves need not be enumerated. -/
def prices (hs : ResetShape s) (C : Cost β M s H U basic mass)
    (D : Table) (R : ℕ → List α → ℝ) (rem : ℕ → ℕ)
    (hb : Bounds β 13 s.length (fun Y => Good Y ∧ Y ⊆ s) (PriceTrie.lift H D s) R)
    (hm : ∀ u ∈ U s.length, 0 ≤ mass u)
    (ht : remainder β H U mass s.length ≤ (rem s.length : ℝ)/10^12)
    (hd : ∀ i z, subtotal U basic s.length i z + rem s.length ≤ D s.length i z) :
    ResetPrices β 13 rate13 M s where
  d := PriceTrie.lift H D s
  R := R
  keys := keys hs U
  amount := C.amount
  bounds := hb
  cover := C.cover
  support := by
    rintro a Y ⟨y,h⟩ ha _ _ hk hp
    exact (mem_keys hs).mpr ⟨hk,C.support a y h ha hk.palette hk.good hk.period hp⟩
  nonneg := fun a _ k _ => C.nonneg a k
  sum := by
    intro a ha Y hY
    rw [← sum_filter_add_sum_filter_not _ (fun k => k.2 ≤ H+1)]
    apply le_trans (add_le_add (short_bound hs C hb.base ha hY.2) (long_bound hs C hb.base ha hm Y))
    rw [← mul_add]
    have hp := zero_lt_one.trans hb.base
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (add_le_add le_rfl ht)
    rw [← add_div, ← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hd _ _)) (by positivity)

/-- An overestimate of the legal extensions is sound. -/
abbrev Test := List ℕ → List ℕ → Bool
abbrev Rows := ℕ → List (List ℕ)
abbrev Basic := ℕ → ℕ → List ℕ → ℕ → ℕ

end
def unit (ok : Test) (f : List ℕ → ℕ → ℕ) (u z : List ℕ) : ℕ :=
  if ok u z then f u (z.length+1) else 0

noncomputable section
def cell (ok : Test) (f : List ℕ → ℕ → ℕ) (u z : List ℕ) (h : ℕ) : ℕ :=
  let t := suffixN z (h-1)
  if u.getLastD 0 :: t <:+ z then 0 else unit ok f u t

def row (ok : Test) (f : List ℕ → ℕ → ℕ) (u z : List ℕ) :=
  ∑ h ∈ Ioc 0 (z.length+1), cell ok f u z h

theorem cell_end (ok : Test) (f : List ℕ → ℕ → ℕ) (u z : List ℕ) :
    cell ok f u z (z.length+1) = unit ok f u z := by
  have hno : ¬(u.getLastD 0 :: z <:+ z) := by
    intro h
    have := h.length_le
    simp at this
  simp only [cell,suffixN,Nat.add_sub_cancel,Nat.sub_self,List.drop_zero,if_neg hno]

theorem cell_shift {h : ℕ} (ok : Test) (f : List ℕ → ℕ → ℕ) (u z : List ℕ) (x : ℕ)
    (hj : 0 < h ∧ h ≤ z.length) :
    cell ok f u (x::z) h = cell ok f u z h := by
  have he : suffixN (x::z) (h-1) = suffixN z (h-1) := by
    rw [suffixN,suffixN,List.length_cons,show z.length+1-(h-1)=z.length-(h-1)+1 by omega]
    simp
  have hiff : (u.getLastD 0 :: suffixN z (h-1) <:+ x::z) ↔
      (u.getLastD 0 :: suffixN z (h-1) <:+ z) := by
    constructor
    · rintro ⟨p,hp⟩
      cases p with
      | nil =>
        have := congrArg List.length hp
        simp only [suffixN,List.length_append,List.length_cons,List.length_drop,List.length_nil] at this
        omega
      | cons b p =>
        simp only [List.cons_append,List.cons.injEq] at hp
        exact ⟨p,hp.2⟩
    · rintro ⟨p,hp⟩
      exact ⟨x::p,by rw [List.cons_append,hp]⟩
  simp only [cell,he,hiff]

theorem row_step (ok : Test) (f : List ℕ → ℕ → ℕ) (u z : List ℕ) (x : ℕ) :
    row ok f u (x::z) + (if u.getLastD 0 = x then unit ok f u z else 0) =
    row ok f u z + unit ok f u (x::z) := by
  have hmid : cell ok f u (x::z) (z.length+1) =
      if u.getLastD 0 = x then 0 else unit ok f u z := by
    have hiff : (u.getLastD 0 :: z <:+ x::z) ↔ u.getLastD 0 = x := by
      constructor
      · rintro ⟨p,hp⟩
        have he := congrArg List.length hp
        simp only [List.length_append,List.length_cons] at he
        have : p = [] := List.length_eq_zero_iff.mp (by omega)
        subst p
        exact (List.cons.inj hp).1
      · intro h'; rw [h']
    have he : suffixN (x::z) (z.length+1-1) = z := by simp [suffixN]
    simp only [cell,he,hiff]
  unfold row
  rw [sum_Ioc_succ_top (Nat.zero_le _),cell_end, List.length_cons,
    sum_Ioc_succ_top (Nat.zero_le z.length),hmid,
    sum_Ioc_succ_top (Nat.zero_le z.length)]
  have he := sum_congr (s₁:=Ioc 0 z.length) rfl
    (fun h hh => cell_shift ok f u z x (mem_Ioc.mp hh))
  rw [he,cell_end]
  split <;> omega

end
/-- Add the new suffix and delete the preceding suffix exactly when
the prepended letter matches the last letter of the active word. -/
def total (ok : Test) (L : Rows) (basic : Basic) (c i : ℕ) (z : List ℕ) : ℕ :=
  ((L c).map (fun u => unit ok (basic c i) u z)).sum

def cancel (ok : Test) (L : Rows) (basic : Basic) (c i x : ℕ) (z : List ℕ) : ℕ :=
  ((L c).map (fun u => if u.getLastD 0 = x then unit ok (basic c i) u z else 0)).sum

def charges (ok : Test) (L : Rows) (basic : Basic) (c i : ℕ) : List ℕ → ℕ
  | [] => total ok L basic c i []
  | x::z => charges ok L basic c i z + total ok L basic c i (x::z) - cancel ok L basic c i x z

def table (ok : Test) (L : Rows) (basic : Basic) (rem : ℕ → ℕ) : Table :=
  fun c i z => charges ok L basic c i z + rem c

theorem charges_eq (ok : Test) (L : Rows) (basic : Basic) (c i : ℕ)
    (hl : (L c).Nodup) (z : List ℕ) :
    charges ok L basic c i z = ∑ u ∈ (L c).toFinset, row ok (basic c i) u z := by
  induction z with
  | nil =>
    rw [charges,total,← List.sum_toFinset _ hl]
    refine sum_congr rfl fun u _ => ?_
    rw [row,List.length_nil,sum_Ioc_succ_top (Nat.zero_le _),Ioc_self,sum_empty,zero_add]
    exact (cell_end _ _ _ _).symm
  | cons x z ih =>
    rw [charges,ih,total,cancel,← List.sum_toFinset _ hl,← List.sum_toFinset _ hl,
      ← sum_add_distrib]
    have he := sum_congr (s₁ := (L c).toFinset) rfl
      (fun u _ => (row_step ok (basic c i) u z x).symm)
    rw [he,sum_add_distrib,Nat.add_sub_cancel]

theorem table_bound (ok : Test) (L : Rows) (basic : Basic) (rem : ℕ → ℕ) (c : ℕ)
    (hl : (L c).Nodup) (hok : ∀ u ∈ L c, ∀ z, Good (u ++ z) → ok u z = true)
    (i : ℕ) (z : List ℕ) :
    subtotal (fun k => (L k).toFinset) basic c i z + rem c ≤ table ok L basic rem c i z := by
  rw [table, charges_eq ok L basic c i hl]
  apply Nat.add_le_add_right
  refine sum_le_sum fun u hu => sum_le_sum fun h hh => ?_
  by_cases he : applicable u z h
  · have hlen : (suffixN z (h-1)).length+1 = h := by
      have := mem_Ioc.mp hh
      simp only [suffixN,List.length_drop]
      omega
    simp only [cell,unit,if_pos he,if_neg he.2,hok u (List.mem_toFinset.mp hu) _ he.1,
      if_true,hlen,le_refl]
  · rw [if_neg he]
    exact Nat.zero_le _


/-- Check for squares starting in the active prefix. Squares contained
entirely in z have already been excluded by the outer trie. -/
def crosses : Test
  | [], _ => true
  | x::u, z => crosses u z && PriceTrie.clearPrefix (x::u ++ z) ((u.length+1+z.length)/2)

def rawTest (u z : List ℕ) : Bool :=
  if u.all (· < 4) && z.all (· < 4) then crosses u z else true

theorem crosses_ok {u z : List ℕ} (hg : Good (u ++ z)) (hd : ∀ x ∈ u ++ z, x < 4) :
    crosses u z = true := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have hg' : Good (u ++ z) := fun p q r h e => hg (x::p) q r h (congrArg (List.cons x) e)
    rw [crosses, ih hg' (fun y hy => hd y (List.mem_cons_of_mem _ hy)),Bool.true_and]
    exact PriceTrie.good_prefix hg hd _ (by rw [List.length_append,List.length_cons]; omega)

theorem rawTest_ok (u z : List ℕ) (hg : Good (u ++ z)) : rawTest u z = true := by
  unfold rawTest
  split
  · rename_i hd
    simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hd
    apply crosses_ok hg
    intro x hx
    exact (List.mem_append.mp hx).elim (hd.1 x) (hd.2 x)
  · rfl

/-- First filter by a three-letter block shared by many continuations. -/
def gate (u : List ℕ) : List ℕ → Bool
  | x :: y :: z :: _ => rawTest u [x,y,z]
  | _ => true

def test (u z : List ℕ) : Bool := gate u z && rawTest u z

theorem test_ok (u z : List ℕ) (hg : Good (u ++ z)) : test u z = true := by
  rw [test,rawTest_ok u z hg,Bool.and_true]
  match z with
  | x :: y :: t :: zs =>
    rw [gate]
    apply rawTest_ok
    intro p q r hn he
    apply hg p q (r ++ zs) hn
    rw [← List.append_assoc, ← he]
    simp
  | [] | [_] | [_,_] => rfl

/-- A common denominator for the whole geometric tail permits a single
upward rounding, even for active prefixes of different lengths. -/
def numerator (m n H c : ℕ) (μ : List ℕ → ℕ) (u : List ℕ) : ℕ :=
  μ u * 10^6 * n^(2*(u.length-c) + H + 2) * m^(26-2*(u.length-c))

def denominator (m n H : ℕ) : ℕ := m^(26 + H + 1) * (m-n)

def tailNat (m n H : ℕ) (L : Rows) (μ : List ℕ → ℕ) (c : ℕ) : ℕ :=
  PriceTrie.up ((L c).map (numerator m n H c μ)).sum (denominator m n H)

theorem term_eq {m n : ℕ} (hm : n < m) (hn : 0 < n) (H c : ℕ) (μ : List ℕ → ℕ)
    (u : List ℕ) (hu : u.length ≤ 13) :
    let b := (m:ℝ)/n
    ((μ u : ℝ) / 10^6) * b⁻¹^(2*(u.length-c)) * ((b^(H+1))⁻¹ / (b-1)) =
      (numerator m n H c μ u : ℝ) / denominator m n H / 10^12 := by
  dsimp only [numerator, denominator]
  have hm' : (0:ℝ) < m := by exact_mod_cast hn.trans hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd : (0:ℝ) < (m:ℝ)-n := sub_pos.mpr (by exact_mod_cast hm)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub hm.le]
  rw [show 26+H+1 = (26-2*(u.length-c)) + (2*(u.length-c)) + (H+1) by omega]
  simp only [pow_add, pow_one, div_pow, inv_div]
  field_simp

theorem tail_bound {m n : ℕ} (hm : n < m) (hn : 0 < n) (H : ℕ) (L : Rows)
    (μ : List ℕ → ℕ) (c : ℕ) (hl : (L c).Nodup) (hu : ∀ u ∈ L c, u.length ≤ 13) :
    remainder ((m:ℝ)/n) H (fun k => (L k).toFinset) (fun u => (μ u:ℝ)/10^6) c ≤
      (tailNat m n H L μ c : ℝ)/10^12 := by
  have hm' := hn.trans hm
  have hd : 0 < denominator m n H := Nat.mul_pos (pow_pos hm' _) (Nat.sub_pos_of_lt hm)
  unfold remainder
  calc
    _ = ∑ u ∈ (L c).toFinset, (numerator m n H c μ u : ℝ) / denominator m n H / 10^12 :=
        sum_congr rfl fun u h => term_eq hm hn H c μ u (hu u (List.mem_toFinset.mp h))
    _ = (((L c).map (numerator m n H c μ)).sum : ℝ) / denominator m n H / 10^12 := by
      rw [← List.sum_toFinset _ hl, Nat.cast_sum]
      simp only [div_eq_mul_inv, sum_mul]
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ (by exact_mod_cast hd :
      0 < (denominator m n H : ℝ))).mpr (PriceTrie.up_bound _ _ hd)) (by positivity)


/-- Two alternatives for each three-letter initial segment of an omitted
suffix. A preceding letter enforces a mismatch and permits further terms. -/
def TailOK (β : ℝ) (_H : ℕ) (U : Finset (List ℕ)) (f : List ℕ → ℕ) (R : ℕ) : Prop :=
  ∀ z : List ℕ, z.length = 3 → (∀ x ∈ z, x < 3) → Good z →
    (∑ u ∈ U, if Good (u ++ z) then f u else 0) ≤ R ∧
    ∀ x : ℕ, x < 3 → Good (x::z) →
      ((∑ u ∈ U, if Good (u ++ z) ∧ u.getLastD 0 ≠ x then f u else 0 : ℕ) : ℝ) + β⁻¹ * R ≤ R

private theorem initial_good {u v : List ℕ} (h : u <+: v) (hg : Good v) : Good u := by
  obtain ⟨q,rfl⟩ := h
  rintro a b d hb rfl
  exact hg a b (d++q) hb (by simp)

private theorem ending_good {u v : List ℕ} (h : u <:+ v) (hg : Good v) : Good u := by
  obtain ⟨q,rfl⟩ := h
  rintro a b d hb rfl
  exact hg (q++a) b d hb (by simp)

noncomputable def piece (U : Finset (List ℕ)) (f : List ℕ → ℕ) (z : List ℕ) (j : ℕ) :=
  ∑ u ∈ U, if applicable u z j then f u else 0

private theorem tail_step {B : Finset (List ℕ)} {f : List ℕ → ℕ} {R : ℕ} {β : ℝ} {H h : ℕ}
    (ht : TailOK β H B f R) {z : List ℕ} (hg : Good z) (hd : ∀ x ∈ z, x < 3)
    (hlo : 4 ≤ h) (hhi : h ≤ z.length+1) :
    (piece B f z h : ℝ) + (if h ≤ z.length then β⁻¹ * R else 0) ≤ R := by
  let t := suffixN z (h-1)
  have hs : t <:+ z := List.drop_suffix _ _
  have hlen : t.length = h-1 := by simp only [t, suffixN,List.length_drop]; omega
  have ht3 := ht (t.take 3) (by rw [List.length_take];omega)
    (fun x hx => hd x (hs.subset (List.take_subset _ _ hx)))
    (initial_good (List.take_prefix _ _) (ending_good hs hg))
  have hpre (u : List ℕ) (ha : applicable u z h) : Good (u ++ t.take 3) :=
    initial_good ⟨t.drop 3, by rw [List.append_assoc,List.take_append_drop]⟩ ha.1
  unfold piece
  split
  · rename_i hj
    obtain ⟨l,hl⟩ := hs
    have hne : l ≠ [] := by
      intro he
      have := congrArg List.length hl
      rw [List.length_append,he,List.length_nil] at this
      omega
    let x := l.getLast hne
    have hx : x::t <:+ z := by
      refine ⟨l.dropLast,?_⟩
      have he : l.dropLast ++ [x] ++ t = l ++ t := by rw [List.dropLast_append_getLast hne]
      simpa [List.append_assoc] using he.trans hl
    have hxg := initial_good (show x::t.take 3 <+: x::t from
      ⟨t.drop 3, by simp⟩) (ending_good hx hg)
    apply le_trans _ (ht3.2 x (hd _ (hx.subset (by simp))) hxg)
    apply add_le_add_left
    apply Nat.cast_le.mpr
    refine sum_le_sum fun u _ => ?_
    by_cases hu : applicable u z h
    · have hneq : u.getLastD 0 ≠ x := by intro he; exact hu.2 (he.symm ▸ hx)
      rw [if_pos hu, if_pos ⟨hpre u hu,hneq⟩]
    · rw [if_neg hu]; exact Nat.zero_le _
  · rw [add_zero]
    refine Nat.cast_le.mpr (le_trans (sum_le_sum ?_) ht3.1)
    intro u _
    by_cases hu : applicable u z h
    · rw [if_pos hu,if_pos (hpre u hu)]
    · rw [if_neg hu]; exact Nat.zero_le _

variable {β : ℝ} {H : ℕ}

private theorem tail_sum {B : Finset (List ℕ)} {f : List ℕ → ℕ} {R : ℕ}
    (ht : TailOK β H B f R) (hb : 0 < β) {z : List ℕ}
    (hg : Good z) (hd : ∀ x ∈ z, x < 3) (h : ℕ) (hlo : 4 ≤ h) (k : ℕ) (hk : k ≤ h) :
    ∑ j ∈ Icc h (z.length+1), β⁻¹^(j-k) * (piece B f z j : ℝ) ≤
      β⁻¹^(h-k) * R := by
  by_cases hhi : h ≤ z.length+1
  · have he : Icc h (z.length+1) = insert h (Icc (h+1) (z.length+1)) := by
      ext j; simp only [mem_Icc,mem_insert]; omega
    rw [he,sum_insert (by simp)]
    have hstep := tail_step ht hg hd hlo hhi
    apply le_trans _ (mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ β⁻¹^(h-k)))
    rw [mul_add]
    apply add_le_add le_rfl
    split
    · rw [← mul_assoc, ← pow_succ, show h-k+1=h+1-k by omega]
      exact tail_sum ht hb hg hd (h+1) (by omega) k (by omega)
    · rw [Icc_eq_empty_of_lt (by omega),sum_empty,mul_zero]
  · rw [Icc_eq_empty_of_lt (by omega),sum_empty]
    positivity
termination_by z.length+1-h

variable {α : Type} {s Y : List α} {a : ℕ} {U : ℕ → Finset (List ℕ)} {basic : Basic}
  {mass : List ℕ → ℝ} {M : List α → ℕ → ℝ}

def Decay (C : Cost β M s H U basic mass) : Prop :=
  ∀ a y h, s.length ≤ a → y ⊆ s → Good (s ++ y) → H+2 ≤ h →
    C.amount a (y,h) ≤ β⁻¹^a *
      (((basic s.length (min 13 a) ((s ++ y).map (label s)) (H+2) : ℝ)/10^12) *
      β⁻¹^(h-(H+2)))

theorem sharp_bound (hs : ResetShape s) (C : Cost β M s H U basic mass)
    (hc : Decay C) (hb : 0 < β) (hH : 2 ≤ H) (ha : s.length ≤ a) (hy : Good Y ∧ Y ⊆ s)
    (R : ℕ) (ht : TailOK β H (U s.length) (fun u => basic s.length (min 13 a) u (H+2)) R) :
    ∑ k ∈ (keys hs U a Y).filter (fun k => ¬k.2 ≤ H+1), C.amount a k ≤
      β⁻¹^a * ((↑(if H ≤ Y.length then R else 0) : ℝ) / 10^12) := by
  by_cases hY : H ≤ Y.length
  · rw [if_pos hY]
    let z := Y.map (label s)
    let f := fun u => basic s.length (min 13 a) u (H+2)
    let g := fun u j => (β⁻¹^a / 10^12) * (β⁻¹^(j-(H+2)) *
      ((if applicable u z j then f u else 0 : ℕ) : ℝ))
    refine le_trans (compare hs _ (filter_subset _ _) (Icc (H+2) (z.length+1)) ?_
      (C.amount a) g ?_ ?_) ?_
    · intro k hk
      obtain ⟨hk,hk'⟩ := mem_filter.mp hk
      have := ((mem_keys hs).mp hk).1.fits
      simp only [z,List.length_map,mem_Icc]
      omega
    · intro u _ j _
      dsimp only [g]
      positivity
    · rintro ⟨y,j⟩ hk
      obtain ⟨hk,hk'⟩ := mem_filter.mp hk
      have h := ((mem_keys hs).mp hk).1
      have hh : applicable ((s ++ y).map (label s)) z j := by
        simpa only [historyKey,Nat.sub_self,List.drop_zero,z] using mapped hs hy.2 h h.fits.2
      dsimp only [g,code]
      rw [if_pos hh]
      apply le_trans (hc a y j ha h.palette h.good (lt_of_not_ge hk'))
      dsimp only [f]
      exact le_of_eq (by ring)
    · have hd (x) (hx : x ∈ z) : x < 3 := by
        obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hx
        exact label_lt hs (hy.2 hy')
      have hh := tail_sum ht hb (good_map hs hy.2 hy.1) hd (H+2) (by omega) (H+2) le_rfl
      rw [Nat.sub_self,pow_zero,one_mul] at hh
      rw [sum_comm,← mul_div_assoc,← div_mul_eq_mul_div]
      apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ β⁻¹ ^ a / 10^12))
      simp only [piece,g,f,z,Nat.cast_sum,mul_sum,le_refl]
  · have he : (keys hs U a Y).filter (fun k => ¬k.2 ≤ H+1) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨hk,hk'⟩ := mem_filter.mp hk
      have := ((mem_keys hs).mp hk).1.fits
      omega
    rw [he,if_neg hY]; simp

def sharpTable (ok : Test) (L : Rows) (basic : Basic) (H : ℕ) (rem : ℕ → ℕ → ℕ) : Table :=
  fun c i z => charges ok L basic c i z + if H ≤ z.length then rem c i else 0

theorem sharpTable_bound (ok : Test) (L : Rows) (basic : Basic) (rem : ℕ → ℕ → ℕ) (c : ℕ)
    (hl : (L c).Nodup) (hok : ∀ u ∈ L c, ∀ z, Good (u ++ z) → ok u z = true)
    (H i : ℕ) (z : List ℕ) :
    subtotal (fun k => (L k).toFinset) basic c i z + (if H ≤ z.length then rem c i else 0) ≤
      sharpTable ok L basic H rem c i z :=
  table_bound ok L basic (fun k => if H ≤ z.length then rem k i else 0) c hl hok i z

noncomputable def sharpPrices (hs : ResetShape s) (C : Cost β M s H U basic mass)
    (D : Table) (R : ℕ → List α → ℝ) (rem : ℕ → ℕ → ℕ)
    (hb : Bounds β 13 s.length (fun Y => Good Y ∧ Y ⊆ s) (PriceTrie.lift H D s) R)
    (hc : Decay C) (hH : 2 ≤ H)
    (ht : ∀ i, s.length ≤ i → i ≤ 13 → TailOK β H (U s.length)
      (fun u => basic s.length i u (H+2)) (rem s.length i))
    (hd : ∀ i z, subtotal U basic s.length i z +
      (if H ≤ z.length then rem s.length i else 0) ≤ D s.length i z) :
    ResetPrices β 13 rate13 M s where
  d := PriceTrie.lift H D s
  R := R
  keys := keys hs U
  amount := C.amount
  bounds := hb
  cover := C.cover
  support := by
    rintro a Y ⟨y,h⟩ ha _ _ hk hp
    exact (mem_keys hs).mpr ⟨hk,C.support a y h ha hk.palette hk.good hk.period hp⟩
  nonneg := fun a _ k _ => C.nonneg a k
  sum := by
    intro a ha Y hY
    rw [← sum_filter_add_sum_filter_not _ (fun k => k.2 ≤ H+1)]
    have hp := zero_lt_one.trans hb.base
    have htail := sharp_bound hs C hc hp hH ha hY _
      (ht (min 13 a) (le_min hb.window ha) (min_le_left _ _))
    apply le_trans (add_le_add (short_bound hs C hb.base ha hY.2) htail)
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← add_div,← Nat.cast_add]
    have he : H ≤ Y.length ↔ H ≤ (historyKey s Y H).length := by
      simp only [historyKey,List.length_drop,List.length_map]
      omega
    rw [if_congr he rfl rfl]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hd _ _)) (by positivity)

end SquareFreeLists.PriceSum

namespace SquareFreeLists.PriceSupport.Q22

def d : ℕ := 270964795978980

def W (k : ℕ) : ℕ := (0x7cf7de64e327b2605feb1ab43f8bf780499f13307bfdf1203881ec2457f8bca02b5f3422e8e2e240214a2cf5dfe502e0198d20cb69e8fd80139c9740fbf7a0e00f0d83b9521023600b8dbc0374d25f4008de2f7edf990b8006ce767cef5c2c80053969da9388ece004028565a57fc9800313e5e92f184200025cbeb284cdf20001d02aca119716800164448e735334c001117354da72ba0000d1e2801148b7e000a1186b0d58e100007ba5c1392aed20005ee79664a4dbe00048d7e2869a00000037e9092941f2c0002ae9db553a24e >>> (64*k)) % 2^64

def index (u : List ℕ) : ℕ := u.foldl (fun x y => 3*x+y) 1

def mass (u : List ℕ) : ℕ :=
  let t := index u
  (if t < 212565 then (if t < 23618 then (if t < 7467 then (if t < 867 then (if t < 277 then (if t < 96 then (if t < 32 then 641723 else (if t < 92 then 946468 else 781958)) else (if t < 97 then 730574 else (if t < 276 then 598406 else 422896))) else (if t < 291 then (if t < 289 then 708621 else (if t < 290 then 403789 else 546794)) else (if t < 831 then (if t < 829 then 778556 else 550975) else (if t < 833 then 394287 else 541586)))) else (if t < 2499 then (if t < 875 then (if t < 871 then 525964 else (if t < 874 then 712396 else 372047)) else (if t < 2489 then (if t < 2487 then 643520 else 358922) else (if t < 2494 then 639523 else 513701))) else (if t < 2615 then (if t < 2603 then 705611 else (if t < 2613 then 685257 else 622842)) else (if t < 2625 then (if t < 2624 then 366930 else 484725) else (if t < 2626 then 486886 else 394287))))) else (if t < 22403 then (if t < 7810 then (if t < 7498 then (if t < 7468 then 394287 else (if t < 7484 then 486886 else 669281)) else (if t < 7499 then 574570 else (if t < 7809 then 366930 else 366930))) else (if t < 7845 then (if t < 7840 then 622842 else (if t < 7841 then 486886 else 394287)) else (if t < 7876 then (if t < 7872 then 478058 else 631529) else (if t < 7880 then 634344 else 513701)))) else (if t < 23428 then (if t < 22453 then (if t < 22404 then 513701 else (if t < 22452 then 634344 else 622842)) else (if t < 22496 then (if t < 22494 then 366930 else 422896) else (if t < 22498 then 394287 else 478058))) else (if t < 23522 then (if t < 23430 then 478058 else (if t < 23432 then 373706 else 486886)) else (if t < 23536 then (if t < 23523 then 634344 else 513701) else (if t < 23617 then 622842 else 394287)))))) else (if t < 70922 then (if t < 70286 then (if t < 67214 then (if t < 23640 then (if t < 23628 then 486886 else (if t < 23630 then 366930 else 550975)) else (if t < 67210 then 669281 else (if t < 67213 then 669281 else 366930))) else (if t < 67359 then (if t < 67357 then 550975 else (if t < 67358 then 373706 else 486886)) else (if t < 67489 then (if t < 67484 then 478058 else 550975) else (if t < 67494 then 513701 else 622842)))) else (if t < 70610 then (if t < 70566 then (if t < 70291 then 622842 else (if t < 70296 then 486886 else 634344)) else (if t < 70570 then (if t < 70567 then 550975 else 366930) else (if t < 70608 then 669281 else 486886))) else (if t < 70886 then (if t < 70851 then 394287 else (if t < 70855 then 513701 else 634344)) else (if t < 70891 then (if t < 70890 then 478058 else 394287) else (if t < 70921 then 358922 else 622842))))) else (if t < 202484 then (if t < 202071 then (if t < 201641 then (if t < 201630 then 366930 else (if t < 201632 then 622842 else 366930)) else (if t < 201642 then 478058 else (if t < 201643 then 358922 else 394287))) else (if t < 202452 then (if t < 202075 then 486886 else (if t < 202079 then 634344 else 622842)) else (if t < 202467 then (if t < 202453 then 366930 else 358922) else (if t < 202483 then 669281 else 486886)))) else (if t < 211700 then (if t < 210875 then (if t < 210858 then 394287 else (if t < 210859 then 394287 else 486886)) else (if t < 210890 then (if t < 210889 then 634344 else 550975) else (if t < 211699 then 366930 else 394287))) else (if t < 211712 then (if t < 211701 then 358922 else (if t < 211710 then 478058 else 366930)) else (if t < 211831 then (if t < 211826 then 622842 else 634344) else (if t < 212555 then 513701 else 669281))))))) else (if t < 1814689 then (if t < 632625 then (if t < 604931 then (if t < 212765 then (if t < 212672 then (if t < 212567 then 550975 else (if t < 212659 then 366930 else 622842)) else (if t < 212673 then 513701 else (if t < 212763 then 358922 else 486886))) else (if t < 604892 then (if t < 212767 then 373706 else (if t < 604891 then 478058 else 486886)) else (if t < 604923 then (if t < 604896 then 373706 else 478058) else (if t < 604927 then 622842 else 358922)))) else (if t < 607359 then (if t < 606227 then (if t < 606215 then 513701 else (if t < 606225 then 634344 else 550975)) else (if t < 606238 then (if t < 606237 then 366930 else 486886) else (if t < 607357 then 394287 else 478058))) else (if t < 607451 then (if t < 607402 then 394287 else (if t < 607403 then 366930 else 622842)) else (if t < 632576 then (if t < 607452 then 634344 else 513701) else (if t < 632577 then 513701 else 634344))))) else (if t < 637665 then (if t < 635105 then (if t < 632669 then (if t < 632626 then 550975 else (if t < 632667 then 366930 else 358922)) else (if t < 632671 then 394287 else (if t < 635097 then 478058 else 513701))) else (if t < 635137 then (if t < 635132 then 622842 else (if t < 635136 then 478058 else 358922)) else (if t < 635479 then (if t < 635478 then 486886 else 366930) else (if t < 635493 then 550975 else 669281)))) else (if t < 638017 then (if t < 637697 then (if t < 637666 then 366930 else (if t < 637696 then 622842 else 358922)) else (if t < 637977 then (if t < 637701 then 394287 else 478058) else (if t < 637979 then 394287 else 486886))) else (if t < 638296 then (if t < 638020 then 669281 else (if t < 638291 then 366930 else 634344)) else (if t < 1814675 then (if t < 638301 then 486886 else 622842) else (if t < 1814676 then 634344 else 486886)))))) else (if t < 1898013 then (if t < 1822078 then (if t < 1818646 then (if t < 1814781 then (if t < 1814770 then 622842 else (if t < 1814771 then 394287 else 486886)) else (if t < 1814793 then 366930 else (if t < 1818645 then 669281 else 366930))) else (if t < 1818681 then (if t < 1818676 then 550975 else (if t < 1818677 then 358922 else 394287)) else (if t < 1818716 then (if t < 1818712 then 478058 else 634344) else (if t < 1822073 then 513701 else 622842)))) else (if t < 1897729 then (if t < 1822210 then (if t < 1822208 then 513701 else (if t < 1822209 then 478058 else 486886)) else (if t < 1822354 then (if t < 1822353 then 358922 else 550975) else (if t < 1822357 then 366930 else 669281))) else (if t < 1897876 then (if t < 1897732 then 669281 else (if t < 1897733 then 366930 else 550975)) else (if t < 1897878 then (if t < 1897877 then 358922 else 486886) else (if t < 1898008 then 478058 else 513701))))) else (if t < 1913000 then (if t < 1906435 then (if t < 1905316 then (if t < 1905293 then 622842 else (if t < 1905315 then 669281 else 486886)) else (if t < 1905410 then (if t < 1905397 then 394287 else 622842) else (if t < 1905411 then 422896 else 634344))) else (if t < 1906480 then (if t < 1906437 then 478058 else (if t < 1906439 then 394287 else 358922)) else (if t < 1912996 then (if t < 1906481 then 366930 else 622842) else (if t < 1912998 then 478058 else 373706)))) else (if t < 1914053 then (if t < 1913104 then (if t < 1913090 then 486886 else (if t < 1913091 then 358922 else 513701)) else (if t < 1913937 then (if t < 1913932 then 622842 else 513701) else (if t < 1914051 then 634344 else 622842))) else (if t < 1914874 then (if t < 1914062 then 366930 else (if t < 1914873 then 478058 else 366930)) else (if t < 1914904 then (if t < 1914888 then 550975 else 634344) else (if t < 1914905 then 486886 else 394287))))))))

def fields (u : List ℕ) : ℕ :=
  let t := index u
  (if t < 212565 then (if t < 23618 then (if t < 7467 then (if t < 867 then (if t < 277 then (if t < 96 then (if t < 32 then 0x1c6015c010b00cb009900770059004200340028001d00160011000d00090007000500040003000200010001 else (if t < 92 then 0x2ce022b01a8014700f500ba008f006c0051003f002f0023001b0015000f000b000800060004000300020001 else 0x25001c6015c010b00cb009900770059004200340028001d00160011000d0009000700050004000300020001)) else (if t < 97 then 0x204018b013000eb00b5008500660050003b002c0023001a0013000f000c0008000600050003000200020001 else (if t < 276 then 0x1a9014300fb00bd009200700054003f00310025001c00150010000c00090007000500030003000200010001 else 0x10a00cf00a00077005b004800350028001f00170012000e000a000700060005000300020002000200010001))) else (if t < 291 then (if t < 289 then 0x1f30181012600e500b000830064004f003a002b0022001a0013000f000b0008000600050003000200020001 else (if t < 290 then 0x11b00dc00a700820065004c0037002c002200180013000f000b000800070005000300030002000100010001 else 0x184012800e400ae00860069004e003a002e002300190014000f000b00080007000500030003000200010001)) else (if t < 831 then (if t < 829 then 0x22201a9014300fb00bd009200700054003f00310025001c00150010000c0009000700050003000300020001 else 0x156010a00cf00a00077005b004800350028001f00170012000e000a00070006000500030002000200020001) else (if t < 833 then 0x10a00ce009f007a005f00480035002a002100170012000e000b000800070005000300030002000100010001 else 0x182012500e200ac00860068004e003a002e002300190014000f000b00080006000500030003000200010001)))) else (if t < 2499 then (if t < 875 then (if t < 871 then 0x175011b00dc00a700820065004c0037002c002200180013000f000b00080007000500030003000200010001 else (if t < 874 then 0x1f50184012800e400ae00860069004e003a002e002300190014000f000b0008000700050003000300020001 else 0x10500cb009e0074005a004600350028001f00170012000e000a000700060005000300020002000100010001)) else (if t < 2489 then (if t < 2487 then 0x1c40157010b00cf00a10077005d004800350028001f00170012000e000a0007000600050003000200020001 else 0x1) else (if t < 2494 then 0x1c30156010a00cf00a00077005b004800350028001f00170012000e000a0007000600050003000200020001 else 0x160010a00ce009f007a005f00480035002a002100170012000e000b00080007000500030003000200010001))) else (if t < 2615 then (if t < 2603 then 0x1f10182012500e200ac00860068004e003a002e002300190014000f000b0008000600050003000300020001 else (if t < 2613 then 0x1e30175011b00dc00a700820065004c0037002c002200180013000f000b0008000700050003000300020001 else 0x18f012f00ea00b7008d006900530041002f0023001c0015000f000d00090006000500050003000200020001)) else (if t < 2625 then (if t < 2624 then 0xff00c6009a00710057004500330028001f00170012000e000a000700060005000300020002000100010001 else 0x151010500cb009e0074005a004600350028001f00170012000e000a00070006000500030002000200010001) else (if t < 2626 then 0x14b00f800bc009200710059004300330027001e00160011000d000a00070005000400030003000200010001 else 0x10900cc009b0079005e00480034002a002100170012000e000a000800070005000300030002000100010001))))) else (if t < 22403 then (if t < 7810 then (if t < 7498 then (if t < 7468 then 0x10800cb009a0078005e004800340029002100170012000e000a000800070005000300030002000100010001 else (if t < 7484 then 0x14b00f800bc009200710058004300320027001e00160011000d000a00070005000400030003000200010001 else 0x1c80160010a00ce009f007a005f00480035002a002100170012000e000b0008000700050003000300020001)) else (if t < 7499 then 0x18d012d00e900b5008c006800530041002f0023001c0015000f000d00090006000500040003000200020001 else (if t < 7809 then 0xfd00c4009900700056004400330027001f00170012000e000a000700060005000300020002000100010001 else 0xfe00c5009900700057004500330027001f00170012000e000a000700060005000300020002000100010001))) else (if t < 7845 then (if t < 7840 then 0x178011e00dc00ab00850062004f003e002d0020001a0014000e000c00090006000500050003000200020001 else (if t < 7841 then 0x10500c4009500720059004600350029002000180011000e000b000800060004000300020003000200010001 else 0x10700cb009a0078005e00470034002a002100170012000e000a000700070005000300030002000100010001)) else (if t < 7876 then (if t < 7872 then 0x14a00ff00c6009a00710057004500330028001f00170012000e000a00070006000500030002000200010001 else 0x1be0151010500cb009e0074005a004600350028001f00170012000e000a0007000600050003000200020001) else (if t < 7880 then 0x1a7014b00f800bc009200710059004300330027001e00160011000d000a0007000500040003000300020001 else 0x15e010900cc009b0079005e00480034002a002100170012000e000a00080007000500030003000200010001)))) else (if t < 23428 then (if t < 22453 then (if t < 22404 then 0x15c010800cb009a0078005e004800340029002100170012000e000a00080007000500030003000200010001 else (if t < 22452 then 0x1a6014b00f800bc009200710058004300320027001e00160011000d000a0007000500040003000300020001 else 0x15a010800ca009d007a005b00480039002a001e00180013000d000b00080006000500050003000200020001)) else (if t < 22496 then (if t < 22494 then 0xf700c00096006d0054004400320026001e00170012000e000a000700060005000300020002000100010001 else 0x10500c4009500720059004600350029002000180011000e000b000800060004000300020002000200010001) else (if t < 22498 then 0x10500c900980077005c00460033002a002100170012000e000a000700070005000300030002000100010001 else 0x14600fd00c4009900700056004400330027001f00170012000e000a00070006000500030002000200010001))) else (if t < 23522 then (if t < 23430 then 0x14800fe00c5009900700057004500330027001f00170012000e000a00070006000500030002000200010001 else (if t < 23432 then 0xe800b40089006a0053003f002e0026001e0015000f000c0009000600060005000300030002000100010001 else 0x10500c4009500720058004600340029002000180011000e000b000800060004000300020003000200010001)) else (if t < 23536 then (if t < 23523 then 0x14f010500c4009500720059004600350029002000180011000e000b00080006000400030002000300020001 else 0x15b010700cb009a0078005e00470034002a002100170012000e000a00070007000500030003000200010001) else (if t < 23617 then 0x1b2014a00ff00c6009a00710057004500330028001f00170012000e000a0007000600050003000200020001 else 0x10000c600950073005a004600320028002000170012000e000a000800070005000300030002000100010001)))))) else (if t < 70922 then (if t < 70286 then (if t < 67214 then (if t < 23640 then (if t < 23628 then 0x14a00f800bc009200710058004200320026001e00160011000d000a00070005000400030003000200010001 else (if t < 23630 then 0xf500bf0095006d0053004200310026001e00170012000e000a000700060005000300020002000100010001 else 0x13100e800b6008b00690050004000330025001c00150010000c000a00070005000400030002000200020001)) else (if t < 67210 then 0x1c5015e010900cc009b0079005e00480034002a002100170012000e000a0008000700050003000300020001 else (if t < 67213 then 0x1c3015c010800cb009a0078005e004800340029002100170012000e000a0008000700050003000300020001 else 0xf500be0095006d0053004200310026001e00160012000e000a000700060005000300020002000100010001))) else (if t < 67359 then (if t < 67357 then 0x13100e800b6008b00690050004000320025001c00150010000c000a00070005000400030002000200020001 else (if t < 67358 then 0xc2009600730058004500350027002000190012000d000a0008000500050004000300030002000100010001 else 0x10500c4009500720058004500340028002000180011000e000b000800060004000300020003000200010001)) else (if t < 67489 then (if t < 67484 then 0x14000f700c00096006d0054004400320026001e00170012000e000a00070006000500030002000200010001 else 0x14f010500c4009500720059004600350029002000180011000e000b00080006000400030002000200020001) else (if t < 67494 then 0x157010500c900980077005c00460033002a002100170012000e000a00070007000500030003000200010001 else 0x1ac014600fd00c4009900700056004400330027001f00170012000e000a0007000600050003000200020001)))) else (if t < 70610 then (if t < 70566 then (if t < 70291 then 0x1b0014800fe00c5009900700057004500330027001f00170012000e000a0007000600050003000200020001 else (if t < 70296 then 0x13400e800b40089006a0053003f002e0026001e0015000f000c000900060006000500030003000200010001 else 0x14f010500c4009500720058004600340029002000180011000e000b00080006000400030002000300020001)) else (if t < 70570 then (if t < 70567 then 0xc1009300730059004300310029002100170012000e000a0007000700050003000300020001000100020001 else 0xf000bc0092006b0052004100300025001e00170012000e000a000700060005000300020002000100010001) else (if t < 70608 then 0x1c2015b010700cb009a0078005e00470034002a002100170012000e000a0007000700050003000300020001 else 0x13e00ee00b6008d006d0055003f002f0025001d00160011000d000a00070005000400030003000200010001))) else (if t < 70886 then (if t < 70851 then 0xfd00c4009400720059004500320028002000160012000e000a000800070005000300030002000100010001 else (if t < 70855 then 0x151010000c600950073005a004600320028002000170012000e000a00080007000500030003000200010001 else 0x1a5014a00f800bc009200710058004200320026001e00160011000d000a0007000500040003000300020001)) else (if t < 70891 then (if t < 70890 then 0x13c00f500bf0095006d0053004200310026001e00170012000e000a00070006000500030002000200010001 else 0x10000c600960075005b004400320029002100170012000e000a000700070005000300030002000100010001) else (if t < 70921 then 0x92006b0052004100300025001e00170012000e000a00070006000500030002000200010001000100010001 else 0x157010500c8009c0078005800470038002a001e00180013000d000b00080005000500050003000200020001))))) else (if t < 202484 then (if t < 202071 then (if t < 201641 then (if t < 201630 then 0xf700c00096006d0054004300320026001e00160012000e000a000700060005000300020002000100010001 else (if t < 201632 then 0x154010300c6009b0077005700460038002a001e00180013000d000b00080005000500050003000200020001 else 0xf700c00096006d0054004300320026001e00160011000e000a000700060005000300020002000100010001)) else (if t < 201642 then 0x13c00f500be0095006d0053004200310026001e00160012000e000a00070006000500030002000200010001 else (if t < 201643 then 0x91006b0052004100300025001e00170012000e000a00070006000500030002000200010001000100010001 else 0x10000c600960075005b004400320029002000170012000e000a000700070005000300030002000100010001))) else (if t < 202452 then (if t < 202075 then 0x10300c2009600730058004500350027002000190012000d000a000800050005000400030003000200010001 else (if t < 202079 then 0x14f010500c4009500720058004500340028002000180011000e000b00080006000400030002000300020001 else 0x1a6014000f700c00096006d0054004400320026001e00170012000e000a0007000600050003000200020001)) else (if t < 202467 then (if t < 202453 then 0xef00bc0092006b0052004100300025001e00170012000e000a000700060005000300020002000100010001 else 0xc1009300730059004300310029002100170012000e000a0007000700050003000300020001000100010001) else (if t < 202483 then 0x1bd0157010500c900980077005c00460033002a002100170012000e000a0007000700050003000300020001 else 0x13600e800b2008b006b0054003e002e0024001d00160011000d000a00070005000400030003000200010001)))) else (if t < 211700 then (if t < 210875 then (if t < 210858 then 0xfd00c4009400720059004500320028002000160011000e000a000800070005000300030002000100010001 else (if t < 210859 then 0xfa00c2009200710058004400310028002000160012000e000a000800070005000300030002000100010001 else 0x13e00ee00b6008d006d0055003f002f0025001d00150011000d000a00070005000400030003000200010001)) else (if t < 210890 then (if t < 210889 then 0x191013400e800b40089006a0053003f002e0026001e0015000f000c00090006000600050003000300020001 else 0xc1009300730059004300310028002100170012000e000a0007000700050003000300020001000100020001) else (if t < 211699 then 0xf000bc0092006b0052004100300025001d00170012000e000a000700060005000300020002000100010001 else 0xfc00c1009300730059004300310029002100170012000e000a000700070005000300030002000100010001))) else (if t < 211712 then (if t < 211701 then 0x1 else (if t < 211710 then 0x13400f000bc0092006b0052004100300025001e00170012000e000a00070006000500030002000200010001 else 0xf300bd0093006b0053004200310026001e00160012000e000a000700060005000300020002000100010001)) else (if t < 211831 then (if t < 211826 then 0x157010500c8009c00780058004700380029001e00180013000d000b00080005000400050003000200020001 else 0x195013e00ee00b6008d006d0055003f002f0025001d00160011000d000a0007000500040003000300020001) else (if t < 212555 then 0x14f00fd00c4009400720059004500320028002000160012000e000a00080007000500030003000200010001 else 0x1b60151010000c600950073005a004600320028002000170012000e000a0008000700050003000300020001))))))) else (if t < 1814689 then (if t < 632625 then (if t < 604931 then (if t < 212765 then (if t < 212672 then (if t < 212567 then 0x13000e800b6008b00690050004000320024001c00150010000c000a00070005000400030002000200020001 else (if t < 212659 then 0xf300bd0094006d0053004200310026001e00160011000e000a000700060005000300020002000100010001 else 0x19e013c00f500bf0095006d0053004200310026001e00170012000e000a0007000600050003000200020001)) else (if t < 212673 then 0x151010000c600960075005b004400320029002100170012000e000a00070007000500030003000200010001 else (if t < 212763 then 0xbb0092006b0052004100300025001e00170012000e000a0007000600050003000200020001000100010001 else 0x10000c1009200700057004300310027001f00180011000e000b000800060004000300020003000200010001))) else (if t < 604892 then (if t < 212767 then 0xc2009600730058004500350027002000190012000d000a0008000500050004000200030002000100010001 else (if t < 604891 then 0x14000f700c00096006d0054004300320026001e00160012000e000a00070006000500030002000200010001 else 0xfb00be0090006e0056004200300026001f00180011000e000b000800060004000300020003000200010001)) else (if t < 604923 then (if t < 604896 then 0xc2009600730058004500350027002000190012000d000a0008000500050004000200030002000100010001 else 0x14000f700c00096006d0054004300320026001e00160011000e000a00070006000500030002000200010001) else (if t < 604927 then 0x19e013c00f500be0095006d0053004200310026001e00160012000e000a0007000600050003000200020001 else 0xbb0091006b0052004100300025001e00170012000e000a0007000600050003000200020001000100010001)))) else (if t < 607359 then (if t < 606227 then (if t < 606215 then 0x151010000c600960075005b004400320029002000170012000e000a00070007000500030003000200010001 else (if t < 606225 then 0x14f010300c2009600730058004500350027002000190012000d000a00080005000500040003000300020001 else 0xc1009300730059004300310028002000170012000e000a0007000700050003000300020001000100020001)) else (if t < 606238 then (if t < 606237 then 0xf000bc0092006b0052004100300025001d00160012000e000a000700060005000300020002000100010001 else 0x13000e400ae008600680052003c002d0024001c00140010000d000a00070005000400030003000200010001) else (if t < 607357 then 0xfa00c2009200710058004400310027002000160012000e000a000800070005000300030002000100010001 else 0x13300ef00bc0092006b0052004100300025001e00170012000e000a00070006000500030002000200010001))) else (if t < 607451 then (if t < 607402 then 0xfc00c1009300730059004300310029002100170012000e000a000700070005000300030002000100010001 else (if t < 607403 then 0xf300bd0093006b0053004200310025001e00160012000e000a000700060005000300020002000100010001 else 0x152010000c4009a00760056004600370028001d00180013000d000b00080005000400050003000200020001)) else (if t < 632576 then (if t < 607452 then 0x18d013600e800b2008b006b0054003e002e0024001d00160011000d000a0007000500040003000300020001 else 0x14f00fd00c4009400720059004500320028002000160011000e000a00080007000500030003000200010001) else (if t < 632577 then 0x14a00fa00c2009200710058004400310028002000160012000e000a00080007000500030003000200010001 else 0x195013e00ee00b6008d006d0055003f002f0025001d00150011000d000a0007000500040003000300020001))))) else (if t < 637665 then (if t < 635105 then (if t < 632669 then (if t < 632626 then 0x11400d400a1007d006100470039002d0021001800140010000b000800060004000300040003000200020001 else (if t < 632667 then 0xf300bd0093006b0053004200310026001e00160012000e000a000700060005000300020002000100010001 else 0x1)) else (if t < 632671 then 0xfc00c1009300730059004300310028002100170012000e000a000700070005000300030002000100010001 else (if t < 635097 then 0x13400f000bc0092006b0052004100300025001d00170012000e000a00070006000500030002000200010001 else 0x14c00fc00c1009300730059004300310029002100170012000e000a00070007000500030003000200010001))) else (if t < 635137 then (if t < 635132 then 0x196013400f000bc0092006b0052004100300025001e00170012000e000a0007000600050003000200020001 else (if t < 635136 then 0x13b00f300bd0093006b0053004200310026001e00160012000e000a00070006000500030002000200010001 else 0xc2009600730058004500350027002000190012000d000a0008000500050004000200020002000100010001)) else (if t < 635479 then (if t < 635478 then 0x10000c1009200700057004300310027001f00170011000e000b000800060004000300020003000200010001 else 0xe300b1008a0065004e003e002e0024001c00140010000d000a000700060005000300020002000100010001) else (if t < 635493 then 0x12b00e400b400890068004f003f00310023001b00150010000c000a00070005000400030002000200020001 else 0x1b2014f00fd00c4009400720059004500320028002000160012000e000a0008000700050003000300020001)))) else (if t < 638017 then (if t < 637697 then (if t < 637666 then 0xe400b3008b0065004f003e002d0023001c00140010000d000a000700060005000300020002000100010001 else (if t < 637696 then 0x154010300c6009b0077005700460037002a001e00180013000d000b00080005000500050003000200020001 else 0x90006a0052004100300025001e00170012000e000a00070006000500030002000200010001000100010001)) else (if t < 637977 then (if t < 637701 then 0x10000c600960075005b004400320029002000160012000e000a000700070005000300030002000100010001 else 0x13a00f300bd0094006d0053004200310026001e00160011000e000a00070006000500030002000200010001) else (if t < 637979 then 0xec00b7008a006b00540041002f0025001e00150010000d000a000800070005000300030002000100010001 else 0x13600e700b2008a006b0054003e002e0024001c00160011000d000a00070005000400030003000200010001))) else (if t < 638296 then (if t < 638020 then 0x1b60151010000c600960075005b004400320029002100170012000e000a0007000700050003000300020001 else (if t < 638291 then 0xee00bb0092006b0052004100300025001e00170012000e000a000700060005000300020002000100010001 else 0x148010000c1009200700057004300310027001f00180011000e000b00080006000400030002000300020001)) else (if t < 1814675 then (if t < 638301 then 0x10300c2009600730058004500350027002000190012000d000a000800050005000400020003000200010001 else 0x1a6014000f700c00096006d0054004300320026001e00160012000e000a0007000600050003000200020001) else (if t < 1814676 then 0x14200fb00be0090006e0056004200300026001f00180011000e000b00080006000400030002000300020001 else 0x10300c2009600730058004500350027002000190012000d000a000800050005000400020003000200010001)))))) else (if t < 1898013 then (if t < 1822078 then (if t < 1818646 then (if t < 1814781 then (if t < 1814770 then 0x1a6014000f700c00096006d0054004300320026001e00160011000e000a0007000600050003000200020001 else (if t < 1814771 then 0xec00b7008a006b00540041002f0025001e00150010000d0009000800070005000300030002000100010001 else 0x13600e700b2008a006a0054003e002e0024001c00160011000d000a00070005000400030003000200010001)) else (if t < 1814793 then 0xee00bb0091006b0052004100300025001e00170012000e000a000700060005000300020002000100010001 else (if t < 1818645 then 0x1b60151010000c600960075005b004400320029002000170012000e000a0007000700050003000300020001 else 0xf300bd0093006b0053004200310026001e00160012000e000a000700060005000300020002000100010001))) else (if t < 1818681 then (if t < 1818676 then 0xc1009200700057004300310027001f00170011000e000b0008000600040003000200030002000200020001 else (if t < 1818677 then 0x1 else 0xfc00c1009300730059004300310028002000170012000e000a000700070005000300030002000100010001)) else (if t < 1818716 then (if t < 1818712 then 0x13400f000bc0092006b0052004100300025001d00160012000e000a00070006000500030002000200010001 else 0x183013000e400ae008600680052003c002d0024001c00140010000d000a0007000500040003000300020001) else (if t < 1822073 then 0x14a00fa00c2009200710058004400310027002000160012000e000a00080007000500030003000200010001 else 0x195013300ef00bc0092006b0052004100300025001e00170012000e000a0007000600050003000200020001)))) else (if t < 1897729 then (if t < 1822210 then (if t < 1822208 then 0x14c00fc00c1009300730059004300310029002100170012000e000a00070007000500030003000200010001 else (if t < 1822209 then 0x13b00f300bd0093006b0053004200310025001e00160012000e000a00070006000500030002000200010001 else 0xf800bc008d006c00550041002f0026001e00160010000e000b000800060004000300020003000200010001)) else (if t < 1822354 then (if t < 1822353 then 0xc2009600730058004500350027002000190012000d000a0008000500050004000200020002000100010001 else 0x12100dd00ad00840065004d003d00300022001a00140010000c000a00070005000400030002000200020001) else (if t < 1822357 then 0xe100b000890064004d003e002e0024001c00140010000d000a000700060005000300020002000100010001 else 0x1b2014f00fd00c4009400720059004500320028002000160011000e000a0008000700050003000300020001))) else (if t < 1897876 then (if t < 1897732 then 0x1ac014a00fa00c2009200710058004400310028002000160012000e000a0008000700050003000300020001 else (if t < 1897733 then 0xe300b1008a0065004e003e002e0024001c00140010000d0009000700060005000300020002000100010001 else 0x12b00e400b400890068004f003f00310023001b00150010000c000a00070005000400030002000200020001)) else (if t < 1897878 then (if t < 1897877 then 0x6b0053004200310026001e00160012000e000a000700060005000300020002000100010001000100010001 else 0x10000c1009200700057004300310027001f00170011000e000b000800060004000300020003000200010001) else (if t < 1898008 then 0x13b00f300bd0093006b0053004200310026001e00160012000e000a00070006000500030002000200010001 else 0x14c00fc00c1009300730059004300310028002100170012000e000a00070007000500030003000200010001))))) else (if t < 1913000 then (if t < 1906435 then (if t < 1905316 then (if t < 1905293 then 0x196013400f000bc0092006b0052004100300025001d00170012000e000a0007000600050003000200020001 else (if t < 1905315 then 0x1ae014c00fc00c1009300730059004300310029002100170012000e000a0007000700050003000300020001 else 0x12c00df00aa008500680051003c002d0023001b00150011000d000a00070005000400030003000200010001)) else (if t < 1905410 then (if t < 1905397 then 0xec00b7008a006b00540041002f0025001e00150010000d000a000800070005000300030002000100010001 else 0x19f013b00f300bd0093006b0053004200310026001e00160012000e000a0007000600050003000200020001) else (if t < 1905411 then 0x10300c2009600730058004500350027002000190012000d000a000800050005000400020002000200010001 else 0x148010000c1009200700057004300310027001f00170011000e000b00080006000400030002000300020001))) else (if t < 1906480 then (if t < 1906437 then 0x12500e300b1008a0065004e003e002e0024001c00140010000d000a00070006000500030002000200010001 else (if t < 1906439 then 0xfa00c1009300730059004300310028001f00150011000e000a000700070005000300030002000100010001 else 0x90006a0051004100300025001e00170012000e000a00070006000500030002000200010001000100010001)) else (if t < 1912996 then (if t < 1906481 then 0xe400b3008b0065004f003e002d0023001c00140010000d0009000700060005000300020002000100010001 else 0x14f00ff00c4009800750056004500360029001e00180013000d000b00080005000500050003000200020001) else (if t < 1912998 then 0x12800e400b3008b0065004f003e002d0023001c00140010000d000a00070006000500030002000200010001 else 0xc2009600730058004500350027002000190012000d000a0008000500050004000200030002000100010001)))) else (if t < 1914053 then (if t < 1913104 then (if t < 1913090 then 0xfb00be0090006e0056004200300026001e00180011000e000b000800060004000300020003000200010001 else (if t < 1913091 then 0xba0090006a0052004100300025001e00170012000e000a0007000600050003000200020001000100010001 else 0x151010000c600960075005b004400320029002000160012000e000a00070007000500030003000200010001)) else (if t < 1913937 then (if t < 1913932 then 0x19c013a00f300bd0094006d0053004200310026001e00160011000e000a0007000600050003000200020001 else 0x13900ec00b7008a006b00540041002f0025001e00150010000d000a00080007000500030003000200010001) else (if t < 1914051 then 0x18d013600e700b2008a006b0054003e002e0024001c00160011000d000a0007000500040003000300020001 else 0x14800f900be009500730054004400360027001c00170013000d000b00080005000400050003000200020001))) else (if t < 1914874 then (if t < 1914062 then 0xf300bd0093006b0053004200310025001d00160012000e000a000700060005000300020002000100010001 else (if t < 1914873 then 0x13200ee00bb0092006b0052004100300025001e00170012000e000a00070006000500030002000200010001 else 0xe900b5008d0068004f003f002f0024001b00150011000e000a000700060005000300020002000100010001)) else (if t < 1914904 then (if t < 1914888 then 0xc1009300730059004300310028001f00160012000e000a0007000700050003000300020001000100020001 else 0x14f010300c2009600730058004500350027002000190012000d000a00080005000500040002000300020001) else (if t < 1914905 then 0x13000e400ae008600680052003c002d0024001c00140010000c000a00070005000400030003000200010001 else 0xfa00c2009200710058004400310027001f00160012000e000a000800070005000300030002000100010001))))))))

def hi (u : List ℕ) : ℕ :=
  let t := index u
  (if t < 212565 then (if t < 23618 then (if t < 7467 then (if t < 867 then (if t < 277 then (if t < 96 then (if t < 32 then 64172300 else (if t < 92 then 102146800 else 83491300)) else (if t < 97 then 73057400 else (if t < 276 then 59840600 else 37764400))) else (if t < 291 then (if t < 289 then 70862100 else (if t < 290 then 40378900 else 54672500)) else (if t < 831 then (if t < 829 then 77855600 else 49133300) else (if t < 833 then 38059400 else 54135700)))) else (if t < 2499 then (if t < 875 then (if t < 871 then 52535000 else (if t < 874 then 71131700 else 37108400)) else (if t < 2489 then (if t < 2487 then 64185800 else 0) else (if t < 2494 then 63924900 else 49517200))) else (if t < 2615 then (if t < 2603 then 70433200 else (if t < 2613 then 68350600 else 56473800)) else (if t < 2625 then (if t < 2624 then 36072100 else 48279800) else (if t < 2626 then 45774300 else 37734700))))) else (if t < 22403 then (if t < 7810 then (if t < 7498 then (if t < 7468 then 37439400 else (if t < 7484 then 45730100 else 64424400)) else (if t < 7499 then 56042600 else (if t < 7809 then 35594600 else 35777200))) else (if t < 7845 then (if t < 7840 then 53150400 else (if t < 7841 then 36099600 else 37375700)) else (if t < 7876 then (if t < 7872 then 46931500 else 62814400) else (if t < 7880 then 59554600 else 49094700)))) else (if t < 23428 then (if t < 22453 then (if t < 22404 then 48710500 else (if t < 22452 then 59497100 else 48925300)) else (if t < 22496 then (if t < 22494 then 34894100 else 35958400) else (if t < 22498 then 36955800 else 46310400))) else (if t < 23522 then (if t < 23430 then 46548000 else (if t < 23432 then 33122100 else 36029200)) else (if t < 23536 then (if t < 23523 then 46967400 else 48627600) else (if t < 23617 then 61060300 else 36240800)))))) else (if t < 70922 then (if t < 70286 then (if t < 67214 then (if t < 23640 then (if t < 23628 then 45484000 else (if t < 23630 then 34474300 else 43009200)) else (if t < 67210 then 63874600 else (if t < 67213 then 63374800 else 34495800))) else (if t < 67359 then (if t < 67357 then 42913000 else (if t < 67358 then 27690200 else 35964100)) else (if t < 67489 then (if t < 67484 then 45398900 else 46783700) else (if t < 67494 then 48081400 else 60252100)))) else (if t < 70610 then (if t < 70566 then (if t < 70291 then 60561200 else (if t < 70296 then 43093500 else 46875700)) else (if t < 70570 then (if t < 70567 then 27288000 else 33818900) else (if t < 70608 then 63267000 else 43673900))) else (if t < 70886 then (if t < 70851 then 35768600 else (if t < 70855 then 47151100 else 59176900)) else (if t < 70891 then (if t < 70890 then 44852800 else 36212300) else (if t < 70921 then 19910800 else 48309500))))) else (if t < 202484 then (if t < 202071 then (if t < 201641 then (if t < 201630 then 34794600 else (if t < 201632 then 47741600 else 34750500)) else (if t < 201642 then 44880800 else (if t < 201643 then 19910800 else 36129500))) else (if t < 202452 then (if t < 202075 then 36026300 else (if t < 202079 then 46791100 else 59066300)) else (if t < 202467 then (if t < 202453 then 33604300 else 27263700) else (if t < 202483 then 62556200 else 42693900)))) else (if t < 211700 then (if t < 210875 then (if t < 210858 then 35697100 else (if t < 210859 then 35240800 else 43552400)) else (if t < 210890 then (if t < 210889 then 56066800 else 27263700) else (if t < 211699 then 33724000 else 35503000))) else (if t < 211712 then (if t < 211701 then 0 else (if t < 211710 then 44000100 else 34123300)) else (if t < 211831 then (if t < 211826 then 48209400 else 56821900) else (if t < 212555 then 46536700 else 61345900))))))) else (if t < 1814689 then (if t < 632625 then (if t < 604931 then (if t < 212765 then (if t < 212672 then (if t < 212567 then 42835600 else (if t < 212659 then 34156600 else 58355700)) else (if t < 212673 then 47114000 else (if t < 212763 then 25689100 else 35274100))) else (if t < 604892 then (if t < 212767 then 27579000 else (if t < 604891 then 45275100 else 34555400)) else (if t < 604923 then (if t < 604896 then 27577000 else 45275100) else (if t < 604927 then 58392100 else 25633900)))) else (if t < 607359 then (if t < 606227 then (if t < 606215 then 47006200 else (if t < 606225 then 46872000 else 27239600)) else (if t < 606238 then (if t < 606237 then 33638000 else 41624100) else (if t < 607357 then 35224100 else 43722300))) else (if t < 607451 then (if t < 607402 then 35471400 else (if t < 607403 then 34070900 else 47317900)) else (if t < 632576 then (if t < 607452 then 55546900 else 46443700) else (if t < 632577 then 45850000 else 56663800))))) else (if t < 637665 then (if t < 635105 then (if t < 632669 then (if t < 632626 then 38874900 else (if t < 632667 then 34070900 else 0)) else (if t < 632671 then 35471400 else (if t < 635097 then 43876600 else 46191200))) else (if t < 635137 then (if t < 635132 then 57246400 else (if t < 635136 then 44457900 else 27577000)) else (if t < 635479 then (if t < 635478 then 35164000 else 31865100) else (if t < 635493 then 42169600 else 60546600)))) else (if t < 638017 then (if t < 637697 then (if t < 637666 then 32132700 else (if t < 637696 then 47681400 else 19804400)) else (if t < 637977 then (if t < 637701 then 36096700 else 44439400) else (if t < 637979 then 33381900 else 42541800))) else (if t < 638296 then (if t < 638020 then 61297600 else (if t < 638291 then 33422700 else 45893400)) else (if t < 1814675 then (if t < 638301 then 35881700 else 58987100) else (if t < 1814676 then 44958200 else 35855400)))))) else (if t < 1898013 then (if t < 1822078 then (if t < 1818646 then (if t < 1814781 then (if t < 1814770 then 58987100 else (if t < 1814771 then 33354500 else 42616500)) else (if t < 1814793 then 33350900 else (if t < 1818645 then 61157400 else 33998200))) else (if t < 1818681 then (if t < 1818676 then 27257600 else (if t < 1818677 then 0 else 35440000)) else (if t < 1818716 then (if t < 1818712 then 43764700 else 54155000) else (if t < 1822073 then 45828200 else 56964100)))) else (if t < 1897729 then (if t < 1822210 then (if t < 1822208 then 46150000 else (if t < 1822209 then 44376100 else 34006000)) else (if t < 1822354 then (if t < 1822353 then 27577000 else 40862000) else (if t < 1822357 then 31569200 else 60425500))) else (if t < 1897876 then (if t < 1897732 then 59653100 else (if t < 1897733 then 31865100 else 42006100)) else (if t < 1897878 then (if t < 1897877 then 15651800 else 35133500) else (if t < 1898008 then 44376100 else 46150000))))) else (if t < 1913000 then (if t < 1906435 then (if t < 1905316 then (if t < 1905293 then 57085600 else (if t < 1905315 then 60097000 else 41162400)) else (if t < 1905410 then (if t < 1905397 then 33326700 else 57922400) else (if t < 1905411 then 35855400 else 45750000))) else (if t < 1906480 then (if t < 1906437 then 41515800 else (if t < 1906439 then 35158400 else 19804400)) else (if t < 1912996 then (if t < 1906481 then 32053300 else 46849000) else (if t < 1912998 then 41842700 else 27577000)))) else (if t < 1914053 then (if t < 1913104 then (if t < 1913090 then 34525800 else (if t < 1913091 then 25545500 else 46963500)) else (if t < 1913937 then (if t < 1913932 then 57817800 else 43431500) else (if t < 1914051 then 55349000 else 45738000))) else (if t < 1914874 then (if t < 1914062 then 34013200 else (if t < 1914873 then 43484600 else 32495100)) else (if t < 1914904 then (if t < 1914888 then 27214400 else 46683800) else (if t < 1914905 then 41509900 else 35136700))))))))

def lo (u : List ℕ) : ℕ :=
  let t := index u
  (if t < 212565 then (if t < 23618 then (if t < 7467 then (if t < 867 then (if t < 277 then (if t < 96 then (if t < 32 then 61389100 else (if t < 92 then 97701500 else 79981500)) else (if t < 97 then 69977700 else (if t < 276 then 57313800 else 36247200))) else (if t < 291 then (if t < 289 then 67957500 else (if t < 290 then 38733700 else 52437500)) else (if t < 831 then (if t < 829 then 74671900 else 47225100) else (if t < 833 then 36540800 else 51998200)))) else (if t < 2499 then (if t < 875 then (if t < 871 then 50464600 else (if t < 874 then 68318800 else 35672600)) else (if t < 2489 then (if t < 2487 then 61614400 else 0) else (if t < 2494 then 61527800 else 47607700))) else (if t < 2615 then (if t < 2603 then 67746500 else (if t < 2613 then 65748400 else 54331600)) else (if t < 2625 then (if t < 2624 then 34678300 else 46476500) else (if t < 2626 then 44011600 else 36263400))))) else (if t < 22403 then (if t < 7810 then (if t < 7498 then (if t < 7468 then 36095200 else (if t < 7484 then 44067000 else 62026200)) else (if t < 7499 then 54010800 else (if t < 7809 then 34253500 else 34485800))) else (if t < 7845 then (if t < 7840 then 51175200 else (if t < 7841 then 34799500 else 35987000)) else (if t < 7876 then (if t < 7872 then 45181000 else 60552500) else (if t < 7880 then 57341000 else 47246200)))) else (if t < 23428 then (if t < 22453 then (if t < 22404 then 47027000 else (if t < 22452 then 57413100 else 47122000)) else (if t < 22496 then (if t < 22494 then 33689400 else 34793200) else (if t < 22498 then 35575300 else 44627500))) else (if t < 23522 then (if t < 23430 then 44930200 else (if t < 23432 then 31867100 else 34807100)) else (if t < 23536 then (if t < 23523 then 45338900 else 46886000) else (if t < 23617 then 58864600 else 34949100)))))) else (if t < 70922 then (if t < 70286 then (if t < 67214 then (if t < 23640 then (if t < 23628 then 43942300 else (if t < 23630 then 33253700 else 41453600)) else (if t < 67210 then 61555200 else (if t < 67213 then 61269600 else 33264300))) else (if t < 67359 then (if t < 67357 then 41537000 else (if t < 67358 then 26606500 else 34787000)) else (if t < 67489 then (if t < 67484 then 43892600 else 45330700) else (if t < 67494 then 46349700 else 58143500)))) else (if t < 70610 then (if t < 70566 then (if t < 70291 then 58537800 else (if t < 70296 then 41518400 else 45348800)) else (if t < 70570 then (if t < 70567 then 26425700 else 32644500) else (if t < 70608 then 61086000 else 42192400))) else (if t < 70886 then (if t < 70851 then 34500000 else (if t < 70855 then 45533900 else 57250700)) else (if t < 70891 then (if t < 70890 then 43325000 else 34888200) else (if t < 70921 then 19120000 else 46621500))))) else (if t < 202484 then (if t < 202071 then (if t < 201641 then (if t < 201630 then 33576400 else (if t < 201632 then 46209500 else 33616300)) else (if t < 201642 then 43338800 else (if t < 201643 then 19091900 else 35025000))) else (if t < 202452 then (if t < 202075 then 34664500 else (if t < 202079 then 45322600 else 57186000)) else (if t < 202467 then (if t < 202453 then 32619400 else 26440200) else (if t < 202483 then 60387200 else 41158100)))) else (if t < 211700 then (if t < 210875 then (if t < 210858 then 34594700 else (if t < 210859 then 34183500 else 42083100)) else (if t < 210890 then (if t < 210889 then 54092700 else 26414900) else (if t < 211699 then 32668200 else 34429000))) else (if t < 211712 then (if t < 211701 then 0 else (if t < 211710 then 42531300 else 32997400)) else (if t < 211831 then (if t < 211826 then 46589100 else 54970800) else (if t < 212555 then 44948700 else 59324300))))))) else (if t < 1814689 then (if t < 632625 then (if t < 604931 then (if t < 212765 then (if t < 212672 then (if t < 212567 then 41436500 else (if t < 212659 then 33153200 else 56446500)) else (if t < 212673 then 45454500 else (if t < 212763 then 24910800 else 34077800))) else (if t < 604892 then (if t < 212767 then 26663400 else (if t < 604891 then 43745400 else 33552600)) else (if t < 604923 then (if t < 604896 then 26652000 else 43797300) else (if t < 604927 then 56464500 else 24874100)))) else (if t < 607359 then (if t < 606227 then (if t < 606215 then 45632700 else (if t < 606225 then 45163100 else 26416400)) else (if t < 606238 then (if t < 606237 then 32632600 else 40329000) else (if t < 607357 then 34176400 else 42498500))) else (if t < 607451 then (if t < 607402 then 34448000 else (if t < 607403 then 32995900 else 45680200)) else (if t < 632576 then (if t < 607452 then 53623300 else 45072100) else (if t < 632577 then 44536300 else 54828400))))) else (if t < 637665 then (if t < 635105 then (if t < 632669 then (if t < 632626 then 37476500 else (if t < 632667 then 32998800 else 0)) else (if t < 632671 then 34415000 else (if t < 635097 then 42562100 else 44856200))) else (if t < 635137 then (if t < 635132 then 55412400 else (if t < 635136 then 42991100 else 26652200)) else (if t < 635479 then (if t < 635478 then 34046900 else 30925400) else (if t < 635493 then 40693900 else 58561900)))) else (if t < 638017 then (if t < 637697 then (if t < 637666 then 31140500 else (if t < 637696 then 46150800 else 18960700)) else (if t < 637977 then (if t < 637701 then 35025300 else 43194000) else (if t < 637979 then 32276700 else 41265200))) else (if t < 638296 then (if t < 638020 then 59220800 else (if t < 638291 then 32455300 else 44398700)) else (if t < 1814675 then (if t < 638301 then 34738700 else 56994200) else (if t < 1814676 then 43714400 else 34723900)))))) else (if t < 1898013 then (if t < 1822078 then (if t < 1818646 then (if t < 1814781 then (if t < 1814770 then 57061900 else (if t < 1814771 then 32286700 else 41278700)) else (if t < 1814793 then 32407600 else (if t < 1818645 then 59453100 else 32934700))) else (if t < 1818681 then (if t < 1818676 then 25906600 else (if t < 1818677 then 0 else 34417000)) else (if t < 1818716 then (if t < 1818712 then 42515800 else 52543200) else (if t < 1822073 then 44527100 else 55369700)))) else (if t < 1897729 then (if t < 1822210 then (if t < 1822208 then 44881000 else (if t < 1822209 then 42989100 else 32895600)) else (if t < 1822354 then (if t < 1822353 then 26619400 else 39193900) else (if t < 1822357 then 30669900 else 58722800))) else (if t < 1897876 then (if t < 1897732 then 58024700 else (if t < 1897733 then 30925200 else 40508700)) else (if t < 1897878 then (if t < 1897877 then 14771800 else 34054900) else (if t < 1898008 then 42992900 else 44838000))))) else (if t < 1913000 then (if t < 1906435 then (if t < 1905316 then (if t < 1905293 then 55452600 else (if t < 1905315 then 58441500 else 39957500)) else (if t < 1905410 then (if t < 1905397 then 32237200 else 56011500) else (if t < 1905411 then 34724200 else 44358400))) else (if t < 1906480 then (if t < 1906437 then 40291500 else (if t < 1906439 then 34103200 else 18915400)) else (if t < 1912996 then (if t < 1906481 then 31004300 else 45293800) else (if t < 1912998 then 40571800 else 26587500)))) else (if t < 1914053 then (if t < 1913104 then (if t < 1913090 then 33540700 else (if t < 1913091 then 24703200 else 45633100)) else (if t < 1913937 then (if t < 1913932 then 56275800 else 42052100) else (if t < 1914051 then 53762900 else 44189500))) else (if t < 1914874 then (if t < 1914062 then 32967100 else (if t < 1914873 then 42284800 else 31441300)) else (if t < 1914904 then (if t < 1914888 then 26404100 else 45259800) else (if t < 1914905 then 40191200 else 34064400))))))))

def count (u : List ℕ) (k : ℕ) : ℕ := (fields u >>> (16*k)) % 2^16

def book : Transport.Book := ⟨fun v k => count (v.map Fin.val) k,fun v => lo (v.map Fin.val),fun v => hi (v.map Fin.val)⟩

end SquareFreeLists.PriceSupport.Q22

namespace SquareFreeLists.PriceSupport.Q22

def rows : Rows := ⟨mass,count,hi,W,d⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem rows_check : rows.check = true := by rfl

end SquareFreeLists.PriceSupport.Q22

namespace SquareFreeLists.PriceSupport.Q22
open Transport

variable {σ : Scaling.Scales}

theorem checked (hc : σ.cut = 22) (hg : σ.K = 100000000)
    (hw : ∀ j, j < 22 → (W j : ℝ) = 270964795978980 * σ.W j) (H : ℕ) :
    Checked beta σ book H (fun c => (words mass c).toFinset)
      (basicNat mass count W d) (fun u => (mass u : ℝ) / 1000000) := by
  have hl : rows.Link σ book := by
    refine ⟨hc,hg,by decide,?_,fun _ _ _ _ => le_rfl,fun _ _ => le_rfl⟩
    intro j hj
    simpa only [rows,d,Nat.cast_ofNat] using hw j hj
  exact Rows.checked hl rows_check H

noncomputable def cost {α : Type} {s : List α} (hc : σ.cut = 22) (hg : σ.K = 100000000)
    (hw : ∀ j, j < 22 → (W j : ℝ) = 270964795978980 * σ.W j)
    (hm : Monotone σ.W) (hb : Sound σ book) (hs : ResetShape s) (H : ℕ) :
    Cost beta (net σ book) s H (fun c => (words mass c).toFinset)
      (basicNat mass count W d) (fun u => (mass u : ℝ) / 1000000) :=
  (checked hc hg hw H).cost (by unfold beta; norm_num) (by omega) hm hb hs

end SquareFreeLists.PriceSupport.Q22

namespace SquareFreeLists.TailExec
open PriceSupport PriceSum

def rem (c i : ℕ) : ℕ :=
  if c = 3 then (if i = 3 then 26423916071 else 25511142482) else 18381751787

/-- Compute the charge for each permitted prefix, retaining the last letter for the
mismatch test. The cheap zero test skips an expensive compatibility calculation. -/
def totals (L : List (List ℕ)) (f : List ℕ → ℕ) (z : List ℕ) (x : Option ℕ) : ℕ :=
  (L.map fun u =>
    if f u = 0 then 0 else
      if test u z && decide (some (u.getLastD 0) ≠ x) then f u else 0).sum

def check (m n : ℕ) (L : List (List ℕ)) (f : List ℕ → ℕ) (R : ℕ) : Bool :=
  (grow [] 3).all fun z =>
    z.length != 3 ||
    (decide (totals L f z none ≤ R) &&
      (List.range 3).all fun x =>
        !good (x::z) || decide (totals L f z (some x) * m + n * R ≤ R * m))

open PriceSupport.Q22

def verify (c i : ℕ) : Bool :=
  check 26021 20000 (PriceSupport.words mass c) (fun u => basicNat mass Q22.count W d c i u 19)
    (rem c i)

open scoped Classical

theorem sound {m n H R : ℕ} {L : List (List ℕ)} {f : List ℕ → ℕ}
    (hm : 0 < m) (_hn : 0 < n) (hl : L.Nodup) (h : check m n L f R = true) :
    TailOK ((m : ℝ)/n) H L.toFinset f R := by
  intro z hz hd hg
  have hmem : z ∈ grow [] 3 := mem_grow hg hd ⟨z,rfl⟩ (by simp [hz])
  have ht := List.all_eq_true.mp h z hmem
  simp only [hz,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true] at ht
  constructor
  · apply le_trans _ ht.1
    rw [totals,← List.sum_toFinset _ hl]
    apply Finset.sum_le_sum
    intro u _
    by_cases hu : Good (u ++ z)
    · by_cases hh : f u = 0 <;> simp [hh,hu,test_ok u z hu]
    · simp [hu]
  intro x hx hxg
  have ht' := ht.2 x (List.mem_range.mpr hx)
  have hs : totals L f z (some x) * m + n * R ≤ R * m := by
    simpa [(good_iff _).mpr hxg] using ht'
  have hle : (∑ u ∈ L.toFinset, if Good (u ++ z) ∧ u.getLastD 0 ≠ x then f u else 0) ≤
      totals L f z (some x) := by
    rw [totals,← List.sum_toFinset _ hl]
    apply Finset.sum_le_sum
    intro u _
    by_cases hu : Good (u ++ z) ∧ u.getLastD 0 ≠ x
    · by_cases hh : f u = 0 <;> simp [hh,hu,test_ok u z hu.1]
    · simp only [if_neg hu,Nat.zero_le]
  apply le_trans (add_le_add (Nat.cast_le.mpr hle) le_rfl)
  rw [inv_div]
  field_simp
  have hh : (totals L f z (some x) : ℝ) * m + n * R ≤ (R:ℝ) * m := by exact_mod_cast hs
  linarith

set_option maxHeartbeats 5000000 in
private theorem three : (List.range 11).all (fun j => verify 3 (3+j)) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem four : (List.range 10).all (fun j => verify 4 (4+j)) = true := by decide +kernel

theorem verified {c i : ℕ} (hc : c = 3 ∨ c = 4) (hi : c ≤ i) (hi' : i ≤ 13) :
    TailOK ((26021 : ℝ) / 20000) 17 (PriceSupport.words mass c).toFinset
      (fun u => basicNat mass Q22.count W d c i u 19) (rem c i) := by
  have hv : verify c i = true := by
    rcases hc with rfl|rfl
    · simpa [Nat.add_sub_of_le hi] using List.all_eq_true.mp three (i-3)
        (List.mem_range.mpr (by omega))
    · simpa [Nat.add_sub_of_le hi] using List.all_eq_true.mp four (i-4)
        (List.mem_range.mpr (by omega))
  exact sound (m := 26021) (n := 20000) (by decide) (by decide) (words_nodup mass c) hv

/-- Integer empty-node prices from the H = 17, rounded-tail computation. -/
def roots17 : PriceTrie.Roots
  | 3, i => [134674058338,166422259554,202359157250,263279381540,303695362104,
      341409079392,374867595457,409376738943,425015338544,507454321905,512871474963][i-3]?.getD 0
  | 4, i => [115595133250,142099969385,169211667503,191960745512,210887076819,
      217651998795,217651998795,217651998795,227353498060,227353498060][i-4]?.getD 0
  | _, _ => 0

end SquareFreeLists.TailExec


namespace SquareFreeLists.Signed
open Packed

variable {B n w : ℕ}

theorem pack_mul (B n d : ℕ) (c : ℕ → ℕ) :
    pack B n (fun i => d * c i) = d * pack B n c := by
  induction n generalizing c with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, ih (fun t => c (t+1)), Nat.mul_add, Nat.mul_left_comm B]

theorem pack_sub (B n : ℕ) (x y : ℕ → ℕ) (h : ∀ i < n, y i ≤ x i) :
    pack B n (fun i => x i - y i) = pack B n x - pack B n y := by
  have he : pack B n (fun i => x i - y i) + pack B n y = pack B n x := by
    rw [← pack_add]
    induction n generalizing x y with
    | zero => rfl
    | succ n ih =>
      rw [pack,pack,Nat.sub_add_cancel (h 0 (by omega))]
      rw [ih (fun t => x (t+1)) (fun t => y (t+1)) (fun i hi => h _ (by omega))]
  omega

theorem pack_and (w n : ℕ) (x y : ℕ → ℕ)
    (hx : ∀ i < n, x i < 2^w) (hy : ∀ i < n, y i < 2^w) :
    pack (2^w) n (fun i => x i &&& y i) = (pack (2^w) n x &&& pack (2^w) n y) := by
  induction n generalizing x y with
  | zero => simp [pack]
  | succ n ih =>
    have h₁ := hx 0 (by omega)
    have h₂ := hy 0 (by omega)
    have h := ih (fun i => x (i+1)) (fun i => y (i+1))
      (fun i hi => hx _ (by omega)) (fun i hi => hy _ (by omega))
    rw [← Nat.mod_add_div (pack (2^w) (n+1) x &&& pack (2^w) (n+1) y) (2^w)]
    simp only [Nat.and_mod_two_pow, Nat.and_div_two_pow, pack, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (show 0 < 2 by decide)),
      Nat.div_eq_of_lt h₁, Nat.div_eq_of_lt h₂, Nat.zero_add, h]

theorem high_bit {x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) :
    (x + 2^w - y) &&& 2^w = 2^w * (if y ≤ x then 1 else 0) := by
  let d := x + 2^w - y
  change (d &&& 2^w) = _
  have hp : 0 < 2^w := by omega
  rw [← Nat.mod_add_div (d &&& 2^w) (2^w), Nat.and_mod_two_pow, Nat.and_div_two_pow,
    Nat.mod_self, Nat.and_zero, Nat.zero_add, Nat.div_self hp]
  by_cases h : y ≤ x
  · have hd : d = (x-y)+2^w * 1 := by unfold d; omega
    rw [if_pos h, hd, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega)]
    simp
  · have hd : d < 2^w := by unfold d; omega
    rw [if_neg h, Nat.div_eq_of_lt hd]
    simp

theorem low_bit {x y : ℕ} (hx : x < 2^w) (_hy : y < 2^w) :
    (x + 2^w - y) &&& ((2^w-1) * (if y ≤ x then 1 else 0)) = x - y := by
  by_cases h : y ≤ x
  · rw [if_pos h,Nat.mul_one,Nat.and_two_pow_sub_one_eq_mod,
      show x+2^w-y=(x-y)+2^w by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg h, Nat.mul_zero, Nat.and_zero]
    omega

/-- Position the high bit in every slot of width w+1. -/
def guard (w n : ℕ) : ℕ :=
  (((1 <<< ((w+1)*n)) - 1) / ((1 <<< (w+1)) - 1)) <<< w

theorem pack_ones {B : ℕ} (h : 1 < B) (n : ℕ) :
    pack B n (fun _ => 1) = (B^n - 1) / (B - 1) := by
  have hm : (B-1) * pack B n (fun _ => 1) + 1 = B^n := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [pack, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (B-1), pow_succ', ← ih]
      rw [Nat.mul_add, Nat.mul_one]
      omega
  rw [← hm, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]

theorem guard_eq (w n : ℕ) :
    guard w n = pack (2^(w+1)) n (fun _ => 2^w) := by
  have hp : 0 < 2^w := Nat.pow_pos (by decide)
  have h : 1 < 2^(w+1) := by rw [pow_succ]; omega
  simp only [guard, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul, ← pack_ones h]
  rw [Nat.mul_comm, ← pack_mul]
  simp

/-- Truncated subtraction independently inside each unsigned slot. -/
def clip (w n X Y : ℕ) : ℕ :=
  let H := guard w n
  let D := X + H - Y
  let F := D &&& H
  D &&& (F - (F >>> w))

theorem pack_congr {x y : ℕ → ℕ} (h : ∀ i < n, x i = y i) :
    pack B n x = pack B n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,h 0 (by omega)]
    exact congrArg (fun u => y 0 + B*u) (ih (fun j hj => h (j+1) (by omega)))

theorem clip_pack (w n : ℕ) (x y : ℕ → ℕ)
    (hx : ∀ i < n, x i < 2^w) (hy : ∀ i < n, y i < 2^w) :
    clip w n (pack (2^(w+1)) n x) (pack (2^(w+1)) n y) =
      pack (2^(w+1)) n (fun i => x i - y i) := by
  let b := 2^(w+1)
  let d := fun i => x i + 2^w - y i
  let s := fun i => if y i ≤ x i then 1 else 0
  have hp : 0 < 2^w := Nat.pow_pos (by decide)
  have hd (i : ℕ) (hi : i < n) : d i < 2^(w+1) := by
    unfold d
    rw [pow_succ]
    have := hx i hi
    omega
  have he : pack b n x + guard w n - pack b n y = pack b n d := by
    rw [guard_eq, ← pack_add, ← pack_sub]
    · intro i hi
      have := hy i hi
      omega
  have hf : (pack b n d &&& guard w n) = 2^w * pack b n s := by
    rw [guard_eq, ← pack_and (w+1) n d (fun _ => 2^w) hd
      (fun _ _ => by rw [pow_succ]; omega), ← pack_mul]
    exact pack_congr fun i hi => high_bit (hx i hi) (hy i hi)
  dsimp only [clip]
  rw [he, hf, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ hp]
  rw [show 2^w * pack b n s - pack b n s = (2^w - 1) * pack b n s by
    rw [Nat.sub_mul, Nat.one_mul], ← pack_mul]
  have hs (i : ℕ) (_hi : i < n) : (2^w-1) * s i < 2^(w+1) := by
    unfold s
    rw [pow_succ]
    split <;> simp
    omega
  rw [← pack_and (w+1) n d _ hd hs]
  exact pack_congr fun i hi => low_bit (hx i hi) (hy i hi)

theorem pack_append (B m n : ℕ) (x : ℕ → ℕ) :
    pack B (m+n) x = pack B m x + B^m * pack B n (fun j => x (m+j)) := by
  induction m generalizing x with
  | zero => simp [pack]
  | succ m ih =>
    rw [Nat.succ_add, pack, pack, ih, pow_succ', Nat.mul_add, Nat.add_assoc,
      Nat.mul_assoc]
    simp only [Nat.succ_add]

def blocks (B h n : ℕ) (x : ℕ → ℕ → ℕ) : ℕ :=
  pack (B^h) n (fun t => pack B h (x t))

theorem flatten (B h n : ℕ) (hh : 0 < h) (x : ℕ → ℕ → ℕ) :
    blocks B h n x = pack B (n*h) (fun t => x (t/h) (t%h)) := by
  induction n generalizing x with
  | zero => simp [blocks,pack]
  | succ n ih =>
    have e : pack B h (fun t => x (t/h) (t%h)) = pack B h (x 0) := by
      apply pack_congr
      intro t ht
      rw [Nat.div_eq_of_lt ht,Nat.mod_eq_of_lt ht]
    rw [Nat.succ_mul, Nat.add_comm (n*h), pack_append, e]
    change pack B h (x 0) + B^h * blocks B h n (fun t => x (t+1)) = _
    simp only [ih, Nat.add_div_left _ hh, Nat.add_mod_left]

theorem clip_blocks (w h n : ℕ) (hh : 0 < h) (x y : ℕ → ℕ → ℕ)
    (hx : ∀ t < n, ∀ a < h, x t a < 2^w)
    (hy : ∀ t < n, ∀ a < h, y t a < 2^w) :
    clip w (n*h) (blocks (2^(w+1)) h n x) (blocks (2^(w+1)) h n y) =
      blocks (2^(w+1)) h n (fun t a => x t a - y t a) := by
  rw [flatten _ _ _ hh, flatten _ _ _ hh, flatten _ _ _ hh]
  exact clip_pack w (n*h) (fun t => x (t/h) (t%h)) (fun t => y (t/h) (t%h))
    (fun t ht => hx _ ((Nat.div_lt_iff_lt_mul hh).mpr ht) _ (Nat.mod_lt _ hh))
    (fun t ht => hy _ ((Nat.div_lt_iff_lt_mul hh).mpr ht) _ (Nat.mod_lt _ hh))

theorem trim_pack {m : ℕ} (x : ℕ → ℕ) (hm : m ≤ n) (hs : ∀ i < m, x i < B) :
    pack B n x % B^m = pack B n (fun i => if i < m then x i else 0) := by
  have e : pack B n x % B^m = pack B m x :=
    Eq.trans (pack_prefix B x hm) (Nat.mod_eq_of_lt (pack_lt hs))
  rw [e]
  conv_rhs => rw [← Nat.add_sub_of_le hm, pack_append]
  have hz (i : ℕ) : (if m+i < m then x (m+i) else 0) = 0 := if_neg (by omega)
  simp only [hz, pack_zero, Nat.mul_zero, Nat.add_zero]
  exact pack_congr fun i hi => (if_pos hi).symm

def trunc (w h m X : ℕ) : ℕ := X &&& ((1 <<< (w*h*m))-1)

theorem clip_seed (w h n m : ℕ) (hh : 0 < h) (hm : m ≤ n) (x y : ℕ → ℕ → ℕ)
    (hx : ∀ t < n, ∀ a < h, x t a < 2^w)
    (hy : ∀ t < n, ∀ a < h, y t a < 2^w) :
    trunc (w+1) h m
      (clip w (n*h) (blocks (2^(w+1)) h n x) (blocks (2^(w+1)) h n y)) =
      blocks (2^(w+1)) h n (fun t a => if t < m then x t a - y t a else 0) := by
  rw [clip_blocks w h n hh x y hx hy]
  simp only [trunc, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  simp only [
    Nat.pow_mul, blocks]
  rw [trim_pack _ hm]
  · apply pack_congr
    intro t _
    by_cases ht : t < m
    · simp [ht]
    · simp [ht, pack_zero]
  · intro t ht
    apply pack_lt
    intro a ha
    have := hx t (Nat.lt_of_lt_of_le ht hm) a ha
    rw [pow_succ]
    omega

/-- One zero test certifies every inequality in a block. -/
theorem checked_le {x y : ℕ → ℕ} {r s : ℕ}
    (hx : ∀ a < n, r * x a < 2^w) (hy : ∀ a < n, s * y a < 2^w)
    (chk : clip w n (r * pack (2^(w+1)) n x) (s * pack (2^(w+1)) n y) = 0)
    {a : ℕ} (ha : a < n) : r * x a ≤ s * y a := by
  rw [← pack_mul, ← pack_mul, clip_pack w n _ _ hx hy] at chk
  have hsmall (i : ℕ) (hi : i < n) : r*x i - s*y i < 2^(w+1) := by
    have := hx i hi
    rw [pow_succ]
    omega
  have h := digit_pack hsmall ha
  rw [chk] at h
  simp only [Packed.digit,Nat.zero_div,Nat.zero_mod] at h
  omega

variable {ι : Type}
section PackedRows
variable [DecidableEq ι]

def dataRow (B h n : ℕ) (x : ℕ → ℕ → ι → ℕ) (i : ι) : ℕ :=
  blocks B h n (fun t a => x a t i)

theorem packed_trajectory (succ : ι → List ι) (w h n : ℕ)
    (input : ℕ → ℕ → ι → ℕ) (value pin : ι → ℕ) (cut : List ι)
    (row : ∀ i, value i = bitRow w h n (dataRow (2^w) h n input i)
          ((succ i).map (splice value pin cut)))
    (checked : mismatch value pin cut = 0)
    (small : ∀ i, ∀ t < n, ∀ a < h, trajectory succ (input a) t i < 2^w) (i : ι) :
    value i = dataRow (2^w) h n (fun a => trajectory succ (input a)) i := by
  rw [splice_eq _ _ _ checked] at row
  let inj := fun t i => pack (2^w) h (fun a => input a t i)
  have hrow (j : ι) : value j =
      (pack ((2^w)^h) n (fun t => inj t j) + (2^w)^h * ((succ j).map value).sum)
        % ((2^w)^h)^n := by
    rw [row j, bitRow_eq]
    rfl
  have hs (t : ℕ) (ht : t < n) : trajectory succ inj t i < (2^w)^h := by
    rw [show inj = _ from rfl, lanes succ (2^w) h input]
    exact pack_lt (small i t ht)
  rw [trajectory_eq succ inj value (Nat.pow_pos (Nat.pow_pos (by decide))) hrow i hs]
  exact pack_congr fun t _ => lanes succ _ h input t i

def delta (x y : ℕ → ℕ → ι → ℕ) (m a t : ℕ) (i : ι) :=
  if t < m then x a t i - y a t i else 0

/-- Correctness of one whole sign of the error accumulator, including all lanes. -/
theorem packed_error (succ : ι → List ι) (w h n m : ℕ) (hh : 0 < h) (hm : m ≤ n)
    (x y : ℕ → ℕ → ι → ℕ) (X Y value pin : ι → ℕ) (cut : List ι)
    (xe : ∀ i, X i = dataRow (2^(w+1)) h n x i)
    (ye : ∀ i, Y i = dataRow (2^(w+1)) h n y i)
    (hx : ∀ i, ∀ t < n, ∀ a < h, x a t i < 2^w)
    (hy : ∀ i, ∀ t < n, ∀ a < h, y a t i < 2^w)
    (row : ∀ i, value i = bitRow (w+1) h n
      (trunc (w+1) h m (clip w (n*h) (X i) (Y i)))
      ((succ i).map (splice value pin cut)))
    (check : mismatch value pin cut = 0)
    (small : ∀ i, ∀ t < n, ∀ a < h, trajectory succ (delta x y m a) t i < 2^(w+1)) (i : ι) :
    value i = dataRow (2^(w+1)) h n (fun a => trajectory succ (delta x y m a)) i := by
  apply packed_trajectory succ (w+1) h n (delta x y m) value pin cut _ check small i
  intro j
  rw [row j, xe j, ye j, dataRow, dataRow, clip_seed w h n m hh hm _ _ (hx j) (hy j)]
  rfl

end PackedRows

section Real

open Canonical Finset

variable {Q : Module.End ℝ (ι → ℝ)}

noncomputable def cast (x : ι → ℕ) : ι → ℝ := fun i => x i

theorem cast_add (x y : ι → ℕ) : cast (fun i => x i + y i) = cast x + cast y := by
  funext i
  simp [cast]

theorem cast_sub (x y : ι → ℕ) :
    cast (fun i => x i - y i) = ternaryPlus (cast x - cast y) := by
  funext i
  simp only [cast, ternaryPlus, Pi.sub_apply]
  by_cases h : y i ≤ x i
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr (by omega)))]

theorem cast_powers (succ : ι → List ι) (x : ι → ℕ) (t : ℕ) :
    cast (powers succ x t) = (transfer succ ^ t) (cast x) := by
  funext i
  exact (transfer_cast succ x (powers succ x) rfl (fun _ _ => rfl) t i).symm

theorem accum_zero (g : ℕ → ι → ℝ) (p : ℕ) :
    ternaryAccum Q g p 0 = if 0 < p then ternaryPlus (g 0) else 0 := by
  induction p with
  | zero => simp [ternaryAccum]
  | succ p ih =>
    unfold ternaryAccum at *
    rw [sum_range_succ, ih]
    cases p <;> simp [Module.End.one_apply]

theorem accum_step (g : ℕ → ι → ℝ) (p t : ℕ) :
    ternaryAccum Q g p (t+1) = (if t+1 < p then ternaryPlus (g (t+1)) else 0) +
      Q (ternaryAccum Q g p t) := by
  induction p with
  | zero => simp [ternaryAccum]
  | succ p ih =>
    unfold ternaryAccum at *
    rw [sum_range_succ, sum_range_succ, map_add, ih]
    rcases lt_trichotomy p (t+1) with h|rfl|h
    · have hpt : p ≤ t := by omega
      simp only [if_neg (show ¬ t+1 < p by omega), if_neg (show ¬ t+1 < p+1 by omega),
        if_pos h.le, if_pos hpt, Nat.succ_sub hpt, pow_succ', Module.End.mul_apply,
        zero_add]
    · simp [Module.End.one_apply, add_comm]
    · simp [show ¬p ≤ t+1 by omega, show ¬p ≤ t by omega, h, show t+1 < p+1 by omega]

theorem cast_delta (succ : ι → List ι) (x y : ℕ → ℕ → ι → ℕ) (m a t : ℕ) :
    cast (trajectory succ (delta x y m a) t) =
      ternaryAccum (transfer succ) (fun j => cast (x a j) - cast (y a j)) m t := by
  have h0 (j : ℕ) : cast (delta x y m a j) =
      if j < m then ternaryPlus (cast (x a j) - cast (y a j)) else 0 := by
    by_cases h : j < m
    · unfold delta
      simp only [if_pos h, cast_sub]
    · funext i
      simp [delta, h, cast]
  induction t with
  | zero => rw [trajectory, h0, accum_zero]
  | succ t ih =>
    rw [trajectory, cast_add, h0, accum_step, ← ih]
    congr 1
    exact cast_powers succ _ 1 |>.trans (by rw [pow_one])

theorem mono_pow (h : Monotone Q) (t : ℕ) : Monotone (Q^t) := by
  induction t with
  | zero => rw [pow_zero]; exact fun _ _ hxy => hxy
  | succ t ih =>
    intro x y hxy
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    exact h (ih hxy)

theorem plus_equal (hm : Monotone Q) {x y : ι → ℝ} (hxy : x ≤ y) (he : Q x = Q y) :
    Q (ternaryPlus x) = Q (ternaryPlus y) := by
  apply le_antisymm (hm (fun i => max_le_max (hxy i) le_rfl))
  have h : ternaryPlus y ≤ ternaryPlus x + (y-x) := by
    intro i
    simp only [ternaryPlus, Pi.add_apply, Pi.sub_apply]
    exact max_le (by linarith [le_max_left (x i) 0])
      (by linarith [hxy i, le_max_right (x i) 0])
  have h' := hm h
  rwa [map_add,map_sub,he,sub_self,add_zero] at h'

/-- Once the two ordered source columns agree after r steps, their positive
and negative accumulated errors agree at every horizon t ≥ r. -/
theorem restricted_accum (hm : Monotone Q) {f I J : ι → ℝ} {d : ℝ}
    {r t : ℕ} (hIJ : I ≤ J) (hd : 0 ≤ d) (he : (Q^r) I = (Q^r) J)
    (ht : r ≤ t) (l p : ℕ) :
    ternaryAccum Q (ternaryGap Q f I d l) p t = ternaryAccum Q (ternaryGap Q f J d l) p t ∧
    ternaryAccum Q (-(ternaryGap Q f I d l)) p t =
      ternaryAccum Q (-(ternaryGap Q f J d l)) p t := by
  have he' : (Q^t) I = (Q^t) J := by
    rw [← Nat.sub_add_cancel ht, pow_add, Module.End.mul_apply, Module.End.mul_apply, he]
  have gap (i : ℕ) (hi : i ≤ t) :
      ternaryGap Q f I d l i ≤ ternaryGap Q f J d l i ∧
      (Q^(t-i)) (ternaryGap Q f I d l i) = (Q^(t-i)) (ternaryGap Q f J d l i) := by
    unfold ternaryGap
    constructor
    · intro j
      exact sub_le_sub (mul_le_mul_of_nonneg_left (mono_pow hm i hIJ j) hd) le_rfl
    · simp only [map_sub, map_smul]
      have hpow : (Q^(t-i)) ((Q^i) I) = (Q^(t-i)) ((Q^i) J) := by
        simpa only [pow_add, Module.End.mul_apply] using
          (show (Q^((t-i)+i)) I = (Q^((t-i)+i)) J by rwa [Nat.sub_add_cancel hi])
      rw [hpow]
  constructor
  · apply sum_congr rfl
    intro i _
    split
    · exact plus_equal (mono_pow hm _) (gap i ‹_›).1 (gap i ‹_›).2
    · rfl
  · apply sum_congr rfl
    intro i _
    split
    · refine (plus_equal (mono_pow hm _) (show -ternaryGap Q f J d l i ≤ -ternaryGap Q f I d l i from fun j => neg_le_neg ((gap i ‹_›).1 j)) ?_).symm
      rw [map_neg, map_neg, (gap i ‹_›).2]
    · rfl

theorem scaled_le {L a P z : ℕ} (hL : 0 < L) (h : L * a ≤ P * z) :
    (a : ℝ) ≤ ((P : ℝ) / L) * z := by
  have h' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [div_mul_eq_mul_div, le_div_iff₀ h', mul_comm]
  exact_mod_cast h

theorem error_of_nat (succ : ι → List ι) (root : ι) (f : ι → ℕ)
    (x y : ℕ → ℕ → ι → ℕ) (a q l M T L P : ℕ) (hL : 0 < L)
    (g : ℕ → ι → ℝ)
    (gap : ∀ j, g j = cast (x a j) - cast (y a j))
    (full : ∀ i, L * trajectory succ (delta x y (l+M) a) (l+T) i ≤
      P * powers succ f T i)
    (early : ∀ t, q < t → t < l+T →
      L * trajectory succ (delta x y (l+M) a) t root ≤ P * powers succ f (t-l) root) :
    TernaryErrorBound (transfer succ) (freeRow succ root) (cast f) g q l M T (P / (L : ℝ)) := by
  have hz (v : ι → ℝ) : freeRow succ root 0 v = v root := by
    change (transfer succ ^ 0) v root = _
    rw [pow_zero]; rfl
  rw [funext gap]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← cast_delta, ← cast_powers]
    intro i
    exact scaled_le hL (full i)
  · intro t ht ht'
    rw [hz, hz, ← cast_delta, ← cast_powers]
    exact scaled_le hL (early t ht ht')

theorem error_transfer (succ : ι → List ι) (root : ι) {f : ι → ℝ}
    {g h : ℕ → ι → ℝ} {q l M T r : ℕ} {P : ℝ}
    (h₁ : r ≤ l+T) (h₂ : r ≤ q+1)
    (he : ∀ t, r ≤ t →
      ternaryAccum (transfer succ) g (l+M) t =
        ternaryAccum (transfer succ) h (l+M) t)
    (hg : TernaryErrorBound (transfer succ) (freeRow succ root) f g q l M T P) :
    TernaryErrorBound (transfer succ) (freeRow succ root) f h q l M T P := by
  refine ⟨hg.nonneg, ?_, ?_⟩
  · rw [← he _ h₁]
    exact hg.full
  · intro t ht ht'
    rw [← he t (by omega)]
    exact hg.early t ht ht'

end Real

/-- A delayed nonnegative source can only increase the next population. -/
theorem step_le (succ : ι → List ι) (inj : ℕ → ι → ℕ) (t : ℕ) (i : ι) :
    ((succ i).map (trajectory succ inj t)).sum ≤ trajectory succ inj (t+1) i := by
  rw [trajectory]
  exact Nat.le_add_left _ _

/-- At most t+1 contributions, each dominated by the same unsigned column. -/
theorem error_le (succ : ι → List ι) (x y : ℕ → ℕ → ι → ℕ) (m a : ℕ)
    (step : ∀ t i, ((succ i).map (x a t)).sum ≤ x a (t+1) i)
    (t : ℕ) (i : ι) :
    trajectory succ (delta x y m a) t i ≤ (t+1) * x a t i := by
  have h (j : ℕ) (v : ι) : delta x y m a j v ≤ x a j v := by
    unfold delta
    split <;> omega
  induction t generalizing i with
  | zero => rw [trajectory,Nat.one_mul]; exact h _ _
  | succ t ih =>
    have hs := sum_bound (r := 1) (s := t+1) (x := trajectory succ (delta x y m a) t)
      (y := x a t) (fun j => by rw [Nat.one_mul]; exact ih j) (succ i)
    rw [Nat.one_mul] at hs
    rw [trajectory, Nat.succ_mul (t+1), Nat.add_comm _ (x a (t+1) i)]
    exact Nat.add_le_add (h _ _) (hs.trans (Nat.mul_le_mul_left _ (step t i)))

theorem input_small (succ : ι → List ι) (f src : ι → ℕ)
    (hpos : ∀ i, 1 ≤ f i) (hMax : ∀ i, f i ≤ 255)
    (hf : ∀ i, 3 * ((succ i).map f).sum ≤ 4 * f i)
    (hsrc : ∀ i, src i ≤ 2^50) {t : ℕ} (ht : t ≤ 113) (i : ι) :
    powers succ src t i < 2^106 := by
  have hsrc' (j : ι) : src j ≤ 2^50 * f j :=
    (hsrc j).trans (Nat.le_mul_of_pos_right _ (hpos j))
  apply powers_small succ src (fun j => 2^50 * f j) hsrc' _ ht i
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hMax i))).trans_lt (by decide)
  · intro j
    have hs := sum_bound (r := 1) (s := 2^50) (x := fun k => 2^50 * f k) (y := f)
      (fun _ => by rw [Nat.one_mul]) (succ j)
    rw [Nat.one_mul] at hs
    apply (Nat.mul_le_mul_left 3 hs).trans
    rw [Nat.mul_left_comm 3, Nat.mul_left_comm 4]
    exact Nat.mul_le_mul_left _ (hf j)

/-- The numerical comparison uses one 144-bit slot per history. -/
def compareBlock (h t Bound Error Reference : ℕ) : ℕ :=
  clip 143 h (100000000 * readSlot (144*h) t Error)
    (Bound * readSlot 144 (t*h) Reference)

theorem block_sound {h t : ℕ} (hh : 0 < h) (ht : t < n)
    (x : ℕ → ℕ → ℕ) (z p : ℕ → ℕ)
    (hx : ∀ j < n, ∀ a < h, x j a < 2^113)
    (hz : ∀ j < n, z j < 2^106) (hp : ∀ a < h, p a < 2^37)
    (hc : compareBlock h t (pack (2^144) h p) (blocks (2^144) h n x)
       (blocks (2^144) h n (fun j _ => z j)) = 0)
    {a : ℕ} (ha : a < h) :
    100000000 * x t a ≤ p a * z t := by
  have hx' : readSlot (144*h) t (blocks (2^144) h n x) = pack (2^144) h (x t) := by
    rw [readSlot_eq,Nat.pow_mul]
    exact digit_pack (c := fun j => pack (2^144) h (x j))
      (fun j hj => pack_lt (fun b hb => (hx j hj b hb).trans (by decide))) ht
  have hz' : readSlot 144 (t*h) (blocks (2^144) h n (fun j _ => z j)) = z t := by
    rw [readSlot_eq,flatten _ _ _ hh]
    have hm (i : ℕ) (hi : i < n*h) : z (i/h) < 2^144 :=
      (hz _ ((Nat.div_lt_iff_lt_mul hh).mpr hi)).trans (by decide)
    rw [digit_pack hm (Nat.mul_lt_mul_of_pos_right ht hh), Nat.mul_div_cancel _ hh]
  rw [compareBlock,hx',hz',Nat.mul_comm _ (z t)] at hc
  rw [Nat.mul_comm _ (z t)]
  exact checked_le (w := 143) (x := x t) (y := p)
    (fun i hi => by have := hx t ht i hi; omega)
    (fun i hi => (Nat.mul_lt_mul_of_lt_of_lt (hz t ht) (hp i hi)).trans_le (by decide))
    hc ha

def errors (succ : ι → List ι) (x y : ℕ → ℕ → ι → ℕ) (m a : ℕ) :=
  trajectory succ (delta x y m a)

def refCol (succ : ι → List ι) (f : ι → ℕ) (l _a t : ℕ) (i : ι) :=
  if l ≤ t then powers succ f (t-l) i else 0

theorem errors_small {succ : ι → List ι} {x y : ℕ → ℕ → ι → ℕ} {m h : ℕ}
    (hs : ∀ a < h, ∀ t i, ((succ i).map (x a t)).sum ≤ x a (t+1) i)
    (hx : ∀ a < h, ∀ t ≤ 113, ∀ i, x a t i < 2^106)
    {a : ℕ} (ha : a < h) {t : ℕ} (ht : t ≤ 113) (i : ι) :
    errors succ x y m a t i < 2^113 := by
  apply (error_le succ x y m a (hs a ha) t i).trans_lt
  exact (Nat.mul_le_mul (show t+1 ≤ 114 by omega) (hx a ha t ht i).le).trans_lt (by decide)

/-- The unsigned input bounds suffice to prevent carries in a full comparison. -/
theorem bound_from_blocks (succ : ι → List ι) (root : ι) (f : ι → ℕ)
    (x y : ℕ → ℕ → ι → ℕ) (h a q l M T : ℕ)
    (ha : a < h) (hl : l ≤ q) (hT : l+T ≤ 113)
    (p : ℕ → ℕ) (hp : ∀ b < h, p b < 2^37)
    (hs : ∀ b < h, ∀ t i, ((succ i).map (x b t)).sum ≤ x b (t+1) i)
    (hx : ∀ b < h, ∀ t ≤ 113, ∀ i, x b t i < 2^106)
    (hz : ∀ t ≤ 113, ∀ i, powers succ f t i < 2^106)
    (E Z : ι → ℕ)
    (he : ∀ i, E i = dataRow (2^144) h (l+T+1) (errors succ x y (l+M)) i)
    (hr : ∀ i, Z i = dataRow (2^144) h (l+T+1) (refCol succ f l) i)
    (full : ∀ i, compareBlock h (l+T) (pack (2^144) h p) (E i) (Z i) = 0)
    (early : ∀ t, q < t → t < l+T →
      compareBlock h t (pack (2^144) h p) (E root) (Z root) = 0)
    (g : ℕ → ι → ℝ)
    (gap : ∀ j, g j = cast (x a j) - cast (y a j)) :
    TernaryErrorBound (Canonical.transfer succ) (Canonical.freeRow succ root)
      (cast f) g q l M T ((p a : ℝ) / 100000000) := by
  have bound (t : ℕ) (i : ι) (ht : t ≤ l+T) (ht' : l ≤ t)
      (hc : compareBlock h t (pack (2^144) h p) (E i) (Z i) = 0) :
      100000000 * errors succ x y (l+M) a t i ≤ p a * powers succ f (t-l) i := by
    rw [he i, hr i] at hc
    have hz' (j : ℕ) (hj : j < l+T+1) : refCol succ f l 0 j i < 2^106 := by
      unfold refCol
      split
      · exact hz _ (by omega) i
      · decide
    have htest := block_sound (by omega : 0 < h) (Nat.lt_succ_of_le ht)
      (fun j b => errors succ x y (l+M) b j i)
      (fun j => refCol succ f l 0 j i) p
      (fun j hj b hb => errors_small hs hx hb (by omega) i) hz' hp hc ha
    simpa only [refCol, if_pos ht'] using htest
  apply error_of_nat succ root f x y a q l M T 100000000 (p a) (by decide) g gap
  · intro i
    have h := bound (l+T) i le_rfl (by omega) (full i)
    rwa [Nat.add_sub_cancel_left] at h
  · intro t ht ht'
    exact bound t root ht'.le (by omega) (early t ht ht')

def delayed (f : ι → ℕ) (l _a t : ℕ) (i : ι) := if t = l then f i else 0

theorem delayed_eq (succ : ι → List ι) (f : ι → ℕ) (l a t : ℕ) (i : ι) :
    trajectory succ (delayed f l a) t i = refCol succ f l a t i := by
  have hz (u : ℕ) (hu : u < l) (j : ι) : trajectory succ (delayed f l a) u j = 0 := by
    induction u generalizing j with
    | zero => simp [trajectory, delayed, Nat.ne_of_lt hu]
    | succ u ih =>
      have h := funext (fun k => ih (by omega) k)
      simp [trajectory, delayed, Nat.ne_of_lt hu, h]
  by_cases h : l ≤ t
  · rw [refCol, if_pos h]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    clear h
    induction d generalizing i with
    | zero =>
      rw [Nat.add_zero]
      cases l with
      | zero => simp [trajectory, delayed, powers]
      | succ l =>
        have he := funext (hz l (by omega))
        simp [trajectory, delayed, powers, he]
    | succ d ih =>
      have he : delayed f l a (l+d+1) i = 0 := if_neg (by omega)
      change delayed f l a (l+d+1) i +
        ((succ i).map (trajectory succ (delayed f l a) (l+d))).sum = _
      rw [he, Nat.zero_add, funext ih, powers]
  · rw [refCol, if_neg h]
    exact hz _ (by omega) _

theorem data_initial (B h n : ℕ) (s : ℕ → ι → ℕ) (i : ι) :
    dataRow B h (n+1) (fun a => initial (s a)) i = pack B h (fun a => s a i) := by
  unfold dataRow blocks
  rw [pack]
  have hz (t : ℕ) : pack B h (fun a => initial (s a) (t+1) i) = 0 := by
    simp [initial, pack_zero]
  simp only [hz, pack_zero, Nat.mul_zero, Nat.add_zero]
  rfl

theorem data_delayed (B h l n : ℕ) (f : ι → ℕ) (i : ι) (hl : l < n) :
    dataRow B h n (delayed f l) i =
      pack B h (fun _ => f i) * (B^h)^l := by
  have he (j : ℕ) :
      pack B h (fun a => delayed f l a j i) =
      pack B h (fun _ => f i) * (if j = l then 1 else 0) := by
    by_cases hj : j = l <;> simp [delayed, hj, pack_zero]
  simp only [dataRow, blocks, he]
  rw [pack_mul, pack_single, if_pos hl]

theorem ref_step (succ : ι → List ι) (f : ι → ℕ) (l a t : ℕ) (i : ι) :
    ((succ i).map (refCol succ f l a t)).sum ≤ refCol succ f l a (t+1) i := by
  rw [← funext (delayed_eq succ f l a t), ← delayed_eq]
  exact step_le succ (delayed f l a) _ _

def unsigned (succ : ι → List ι) (s : ℕ → ι → ℕ) (a : ℕ) := powers succ (s a)

theorem unsigned_step (succ : ι → List ι) (s : ℕ → ι → ℕ) (a t : ℕ) (i : ι) :
    ((succ i).map (unsigned succ s a t)).sum ≤ unsigned succ s a (t+1) i := le_rfl

def collect {k : ℕ} [NeZero k] (f : Fin k → ℕ) : ℕ :=
  (Q18.tabulate f).foldl (· ||| ·) 0

theorem collect_zero {k : ℕ} [NeZero k] {f : Fin k → ℕ} (h : collect f = 0)
    (i : Fin k) : f i = 0 := by
  have gen (l : List ℕ) (z : ℕ) (hl : l.foldl (· ||| ·) z = 0) :
      z = 0 ∧ ∀ y ∈ l, y = 0 := by
    induction l generalizing z with
    | nil => exact ⟨hl, by simp⟩
    | cons b l ih =>
      obtain ⟨he, hy⟩ := ih (z ||| b) hl
      obtain ⟨hz, hb⟩ := Nat.or_eq_zero_iff.mp he
      refine ⟨hz, fun y hmem => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact hb
      · exact hy y hmem
  apply (gen (Q18.tabulate f) 0 h).2
  apply List.mem_map.mpr
  refine ⟨i.val, List.mem_range'.mpr ⟨i.val, i.isLt, by simp⟩, ?_⟩
  exact congrArg f (Fin.ext (Nat.mod_eq_of_lt i.isLt))

abbrev State := Fin 2283
abbrev Column := State → ℕ

def pairTest (h p n : ℕ) (E F Z : Column) (t : ℕ) (i : State) : ℕ :=
  compareBlock h t p (E i) (Z i) ||| compareBlock h t n (F i) (Z i)

def rowTest (A Z E F : Column) (c : List State) (ax az ae af : Column) : ℕ :=
  mismatch A ax c ||| mismatch Z az c ||| mismatch E ae c ||| mismatch F af c

def check (h p n : ℕ) (A Z E F : Column) (c : List State) (ax az ae af : Column) : ℕ :=
  rowTest A Z E F c ax az ae af |||
    collect (pairTest h p n E F Z 113) |||
    collect (fun i : Fin 73 => pairTest h p n E F Z (i.val+40) 0)

def charge (h : ℕ) (x y : Column) (i : State) : ℕ :=
  trunc 144 h 97 (clip 143 (114*h) (x i) (y i))


open Canonical

def compareLow (h t Bound Pop Ref : ℕ) : ℕ :=
  clip 143 h (Bound * readSlot 144 (t*h) Ref)
    (100000000 * readSlot (144*h) t Pop)

theorem low_sound {h t : ℕ} (hh : 0 < h) (ht : t < n)
    (x : ℕ → ℕ → ℕ) (z p : ℕ → ℕ)
    (hx : ∀ j < n, ∀ a < h, x j a < 2^113)
    (hz : ∀ j < n, z j < 2^106) (hp : ∀ a < h, p a < 2^37)
    (hc : compareLow h t (pack (2^144) h p) (blocks (2^144) h n x)
       (blocks (2^144) h n (fun j _ => z j)) = 0)
    {a : ℕ} (ha : a < h) :
    p a * z t ≤ 100000000 * x t a := by
  have hx' : readSlot (144*h) t (blocks (2^144) h n x) = pack (2^144) h (x t) := by
    rw [readSlot_eq,Nat.pow_mul]
    exact digit_pack (c := fun j => pack (2^144) h (x j))
      (fun j hj => pack_lt (fun b hb => (hx j hj b hb).trans (by decide))) ht
  have hz' : readSlot 144 (t*h) (blocks (2^144) h n (fun j _ => z j)) = z t := by
    rw [readSlot_eq,flatten _ _ _ hh]
    have hm (i : ℕ) (hi : i < n*h) : z (i/h) < 2^144 :=
      (hz _ ((Nat.div_lt_iff_lt_mul hh).mpr hi)).trans (by decide)
    rw [digit_pack hm (Nat.mul_lt_mul_of_pos_right ht hh), Nat.mul_div_cancel _ hh]
  rw [compareLow,hx',hz',Nat.mul_comm _ (z t)] at hc
  rw [Nat.mul_comm _ (z t)]
  exact checked_le (w := 143) (x := p) (y := x t)
    (fun i hi => (Nat.mul_lt_mul_of_lt_of_lt (hz t ht) (hp i hi)).trans_le (by decide))
    (fun i hi => by have := hx t ht i hi; omega)
    hc ha

def bandTest (h lo hi : ℕ) (A Z : Column) (t : ℕ) (i : State) : ℕ :=
  compareLow h t lo (A i) (Z i) ||| compareBlock h t hi (A i) (Z i)

def band (h lo hi : ℕ) (A Z : Column) : ℕ :=
  collect (bandTest h lo hi A Z 97) |||
    collect (fun i : Fin 59 => bandTest h lo hi A Z (i.val+38) 0)

theorem scaled_band {x z lo hi : ℕ} (hlo : lo*z ≤ 100000000*x)
    (hhi : 100000000*x ≤ hi*z) :
    -((x : ℝ) - z) ≤ (1 - (lo : ℝ) / 100000000) * z ∧
    (x : ℝ) - z ≤ ((hi : ℝ) / 100000000 - 1) * z := by
  have hl : (lo : ℝ)*z ≤ 100000000*x := by exact_mod_cast hlo
  have hu : 100000000*(x : ℝ) ≤ hi*z := by exact_mod_cast hhi
  constructor <;> linarith

theorem main_bounds (succ : State → List State) (f : Column) (s : ℕ → Column)
    (h a : ℕ) (ha : a < h) (lo hi : ℕ → ℕ) (A Z : Column)
    (lop : ∀ b < h, lo b ≤ 100000000)
    (hip : ∀ b < h, 100000000 ≤ hi b ∧ hi b < 2^37)
    (sa : ∀ b < h, ∀ t ≤ 113, ∀ i, powers succ (s b) t i < 2^106)
    (sz : ∀ t ≤ 113, ∀ i, powers succ f t i < 2^106)
    (ea : ∀ i, A i = dataRow (2^144) h 114 (unsigned succ s) i)
    (ez : ∀ i, Z i = dataRow (2^144) h 114 (refCol succ f 13) i)
    (hc : band h (pack (2^144) h lo) (pack (2^144) h hi) A Z = 0) :
    TernaryMainBound (transfer succ) (freeRow succ 0) (cast f)
      (-(ternaryGap (transfer succ) (cast f) (cast (s a)) 1 13)) 13 25 84
        (1-(lo a : ℝ)/100000000) ∧
    TernaryMainBound (transfer succ) (freeRow succ 0) (cast f)
      (ternaryGap (transfer succ) (cast f) (cast (s a)) 1 13) 13 25 84
        ((hi a : ℝ)/100000000-1) := by
  obtain ⟨hf,he⟩ := Nat.or_eq_zero_iff.mp hc
  have test (j : ℕ) (hj : j ≤ 84) (i : State)
      (hcheck : bandTest h (pack (2^144) h lo) (pack (2^144) h hi) A Z (13+j) i = 0) :
      -(ternaryGap (transfer succ) (cast f) (cast (s a)) 1 13 (13+j) i) ≤
        (1-(lo a : ℝ)/100000000) * (transfer succ ^ j) (cast f) i ∧
      ternaryGap (transfer succ) (cast f) (cast (s a)) 1 13 (13+j) i ≤
        ((hi a : ℝ)/100000000-1) * (transfer succ ^ j) (cast f) i := by
    rw [bandTest,ea i,ez i] at hcheck
    have hx (t : ℕ) (ht : t < 114) (b : ℕ) (hb : b < h) : unsigned succ s b t i < 2^113 :=
      (sa _ hb _ (by omega) i).trans (by decide)
    have hz (t : ℕ) (ht : t < 114) : refCol succ f 13 0 t i < 2^106 := by
      unfold refCol
      split
      · exact sz _ (by omega) _
      · decide
    have hlo := low_sound (by omega : 0 < h) (by omega : 13+j < 114)
      (fun t b => unsigned succ s b t i) (fun t => refCol succ f 13 0 t i) lo hx hz
      (fun b hb => (lop b hb).trans_lt (by decide)) (Nat.or_eq_zero_iff.mp hcheck).1 ha
    have hhi := block_sound (by omega : 0 < h) (by omega : 13+j < 114)
      (fun t b => unsigned succ s b t i) (fun t => refCol succ f 13 0 t i) hi hx hz
      (fun b hb => (hip b hb).2) (Nat.or_eq_zero_iff.mp hcheck).2 ha
    have hb := scaled_band hlo hhi
    simp only [refCol, if_pos (show 13 ≤ 13+j by omega), Nat.add_sub_cancel_left] at hb
    simp only [ternaryGap, if_pos (show 13 ≤ 13+j by omega), Nat.add_sub_cancel_left,
      one_smul, ← cast_powers, Pi.sub_apply]
    exact hb
  have early (j : ℕ) (h₁ : 25 ≤ j) (h₂ : j < 84) :
      bandTest h (pack (2^144) h lo) (pack (2^144) h hi) A Z (13+j) 0 = 0 := by
    have htest := collect_zero he ⟨j-25, by omega⟩
    change bandTest _ _ _ _ _ (j-25+38) 0 = 0 at htest
    rwa [show j-25+38 = 13+j by omega] at htest
  have hl : (lo a : ℝ) ≤ 100000000 := by exact_mod_cast lop a ha
  have hu : (100000000 : ℝ) ≤ hi a := by exact_mod_cast (hip a ha).1
  have hroot (v : State → ℝ) : freeRow succ 0 0 v = v 0 := by
    change (transfer succ ^ 0) v 0 = _
    rw [pow_zero]; rfl
  refine ⟨⟨by linarith, fun i => (test 84 le_rfl i (collect_zero hf i)).1, ?_⟩,
    ⟨by linarith, fun i => (test 84 le_rfl i (collect_zero hf i)).2, ?_⟩⟩
  · intro j hj hm
    rw [hroot,hroot]
    exact (test j hm.le 0 (early j hj hm)).1
  · intro j hj hm
    rw [hroot,hroot]
    exact (test j hm.le 0 (early j hj hm)).2


theorem checked_all (succ : State → List State) (c : List State)
    (h : ℕ) (hh : 0 < h) (f : Column) (s : ℕ → Column) (p n : ℕ → ℕ)
    (A Z E F ax az ae af : Column)
    (P : ∀ a < h, p a < 2^37) (N : ∀ a < h, n a < 2^37)
    (sa : ∀ b < h, ∀ t ≤ 113, ∀ i, powers succ (s b) t i < 2^106)
    (sz : ∀ t ≤ 113, ∀ i, powers succ f t i < 2^106)
    (ra : ∀ i, A i = bitRow 144 h 114 (pack (2^144) h (fun b => s b i))
      ((succ i).map (splice A ax c)))
    (rz : ∀ i, Z i = bitRow 144 h 114 (pack (2^144) h (fun _ => f i) * ((2^144)^h)^13)
      ((succ i).map (splice Z az c)))
    (re : ∀ i, E i = bitRow 144 h 114 (charge h A Z i) ((succ i).map (splice E ae c)))
    (rf : ∀ i, F i = bitRow 144 h 114 (charge h Z A i) ((succ i).map (splice F af c)))
    (hc : check h (pack (2^144) h p) (pack (2^144) h n) A Z E F c ax az ae af = 0)
    (lo hi : ℕ → ℕ)
    (lop : ∀ b < h, lo b ≤ 100000000)
    (hip : ∀ b < h, 100000000 ≤ hi b ∧ hi b < 2^37)
    (hm : band h (pack (2^144) h lo) (pack (2^144) h hi) A Z = 0)
    {a : ℕ} (ha : a < h) :
    TernaryCertificate (transfer succ) (freeRow succ 0) (cast f) (cast (s a))
      39 13 25 84 100 1 ((lo a : ℝ) / 100000000) ((hi a : ℝ) / 100000000)
      ((p a : ℝ) / 100000000) ((n a : ℝ) / 100000000) := by
  simp only [check, rowTest, Nat.or_eq_zero_iff] at hc
  obtain ⟨⟨⟨⟨⟨ca,cz⟩,ce⟩,cf⟩,full⟩,early⟩ := hc
  let x := unsigned succ s
  let y := refCol succ f 13
  have sy (b : ℕ) (_ : b < h) (t : ℕ) (ht : t ≤ 113) (i : State) : y b t i < 2^106 := by
    unfold y refCol
    split
    · exact sz _ (by omega) _
    · decide
  have axeq (i : State) : A i = dataRow (2^144) h 114 x i := by
    have e := funext (fun b => funext (fun t => funext (initial_eq succ (s b) t)))
    unfold x unsigned
    rw [← e]
    apply packed_trajectory succ 144 h 114 (fun b => initial (s b)) A ax c _ ca _ i
    · intro j
      rw [data_initial]
      exact ra j
    · intro j t ht b hb
      rw [initial_eq]
      exact (sa b hb t (by omega) j).trans (by decide)
  have azeq (i : State) : Z i = dataRow (2^144) h 114 y i := by
    have e := funext (fun b => funext (fun t => funext (delayed_eq succ f 13 b t)))
    unfold y
    rw [← e]
    apply packed_trajectory succ 144 h 114 (delayed f 13) Z az c _ cz _ i
    · intro j
      rw [data_delayed _ _ _ _ _ _ (by decide)]
      exact rz j
    · intro j t ht b hb
      rw [delayed_eq]
      exact (sy b hb t (by omega) j).trans (by decide)
  have hx (i : State) (t : ℕ) (ht : t < 114) (b : ℕ) (hb : b < h) : x b t i < 2^143 :=
    (sa b hb t (by omega) i).trans (by decide)
  have hy (i : State) (t : ℕ) (ht : t < 114) (b : ℕ) (hb : b < h) : y b t i < 2^143 :=
    (sy b hb t (by omega) i).trans (by decide)
  have sx := fun b (_ : b < h) => unsigned_step succ s b
  have sr := fun b (_ : b < h) => ref_step succ f 13 b
  have ee (i : State) : E i = dataRow (2^144) h 114 (errors succ x y 97) i :=
    packed_error succ 143 h 114 97 hh (by decide) x y A Z E ae c axeq azeq hx hy re ce
      (fun j t ht b hb => (errors_small (y := y) (m := 97) sx sa hb (by omega : t ≤ 113) j).trans
        (by decide)) i
  have ef (i : State) : F i = dataRow (2^144) h 114 (errors succ y x 97) i :=
    packed_error succ 143 h 114 97 hh (by decide) y x Z A F af c azeq axeq hy hx rf cf
      (fun j t ht b hb => (errors_small (y := x) (m := 97) sr sy hb (by omega : t ≤ 113) j).trans
        (by decide)) i
  have step (t : ℕ) (ht : 39 < t) (ht' : t < 113) :
      pairTest h (pack (2^144) h p) (pack (2^144) h n) E F Z t 0 = 0 := by
    have u := collect_zero early ⟨t-40, by omega⟩
    change pairTest _ _ _ _ _ _ (t-40+40) _ = 0 at u
    rwa [Nat.sub_add_cancel (by omega : 40 ≤ t)] at u
  have gap (j : ℕ) : ternaryGap (transfer succ) (cast f) (cast (s a)) 1 13 j =
      cast (x a j) - cast (y a j) := by
    unfold ternaryGap x unsigned y
    rw [one_smul,cast_powers]
    by_cases hj : 13 ≤ j
    · rw [if_pos hj, show refCol succ f 13 a j = powers succ f (j-13) from
        funext (fun _ => if_pos hj),cast_powers]
    · rw [if_neg hj,show refCol succ f 13 a j = (fun _ => 0) from funext (fun _ => if_neg hj)]
      have he : cast (fun _ : State => 0) = 0 := by funext i; simp [cast]
      rw [he]
  have main := main_bounds succ f s h a ha lo hi A Z lop hip sa sz axeq azeq hm
  refine ⟨main.1, main.2, ?_, ?_⟩
  · exact bound_from_blocks succ 0 f x y h a 39 13 84 100 ha (by decide) (by decide) p P
      sx sa sz E Z ee azeq
      (fun i => (Nat.or_eq_zero_iff.mp (collect_zero full i)).1)
      (fun t ht ht' => (Nat.or_eq_zero_iff.mp (step t ht ht')).1) _ gap
  · refine bound_from_blocks succ 0 f y x h a 39 13 84 100 ha (by decide) (by decide) n N
      sr sy sz F Z ef azeq
      (fun i => (Nat.or_eq_zero_iff.mp (collect_zero full i)).2)
      (fun t ht ht' => (Nat.or_eq_zero_iff.mp (step t ht ht')).2) _ ?_
    intro j
    rw [Pi.neg_apply, gap, neg_sub]

theorem slot_bound (w t x : ℕ) : readSlot w t x < 2^w := by
  rw [readSlot_eq, Packed.digit]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem scale_gap (succ : State → List State) (f u : Column) (d : ℕ) :
    ternaryGap (transfer succ) (cast f) (cast (fun i => d * u i)) 1 13 =
      ternaryGap (transfer succ) (cast f) (cast u) d 13 := by
  have he : cast (fun i => d * u i) = (d : ℝ) • cast u := by
    funext i
    simp [cast]
  funext i
  rw [ternaryGap,ternaryGap,he,map_smul,one_smul]

theorem scale_certificate (succ : State → List State) (f u : Column) (d : ℕ)
    {L H P N : ℝ}
    (hc : TernaryCertificate (transfer succ) (freeRow succ 0) (cast f)
      (cast (fun i => d * u i)) 39 13 25 84 100 1 L H P N) :
    TernaryCertificate (transfer succ) (freeRow succ 0) (cast f)
      (cast u) 39 13 25 84 100 d L H P N := by
  constructor
  · rw [← scale_gap]
    exact hc.lower
  · rw [← scale_gap]
    exact hc.upper
  · rw [← scale_gap]
    exact hc.positive
  · rw [← scale_gap]
    exact hc.negative

theorem repeat_seed (h : ℕ) (f : ℕ) :
    pack (2^144) h (fun _ => f) * ((2^144)^h)^13 =
      (f * pack (2^144) h (fun _ => 1)) <<< (144*h*13) := by
  rw [Nat.shiftLeft_eq,Nat.pow_mul,Nat.pow_mul,← pack_mul]
  simp

end SquareFreeLists.Signed

namespace SquareFreeLists.Signed
open Packed

theorem charge_eq (h : ℕ) (hh : 0 < h)
    (x y : ℕ → ℕ → Column) (A Z : Column)
    (ea : ∀ i, A i = dataRow (2^144) h 114 x i)
    (ez : ∀ i, Z i = dataRow (2^144) h 114 y i)
    (hx : ∀ b < h, ∀ t ≤ 113, ∀ i, x b t i < 2^106)
    (hy : ∀ b < h, ∀ t ≤ 113, ∀ i, y b t i < 2^106)
    (i : State) :
    charge h A Z i = blocks (2^144) h 97 (fun t b => x b t i - y b t i) := by
  have tx (t : ℕ) (ht : t < 114) (b : ℕ) (hb : b < h) : x b t i < 2^143 :=
    (hx b hb t (by omega) i).trans (by decide)
  have ty (t : ℕ) (ht : t < 114) (b : ℕ) (hb : b < h) : y b t i < 2^143 :=
    (hy b hb t (by omega) i).trans (by decide)
  rw [charge, ea, ez, dataRow, dataRow, clip_blocks 143 h 114 hh _ _ tx ty]
  simp only [trunc, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.pow_mul, blocks]
  apply Eq.trans (pack_prefix _ _ (by decide : (97 : ℕ) ≤ 114))
  apply Nat.mod_eq_of_lt
  apply pack_lt
  intro t ht
  apply pack_lt
  intro b hb
  have := hx b hb t (by omega) i
  omega

theorem unsigned_rows (succ : State → List State) (c : List State)
    (h : ℕ) (f : Column) (s : ℕ → Column)
    (A Z ax az : Column)
    (sa : ∀ b < h, ∀ t ≤ 113, ∀ i, powers succ (s b) t i < 2^106)
    (sz : ∀ t ≤ 113, ∀ i, powers succ f t i < 2^106)
    (ra : ∀ i, A i = bitRow 144 h 114 (pack (2^144) h (fun b => s b i))
      ((succ i).map (splice A ax c)))
    (rz : ∀ i, Z i = bitRow 144 h 114 (pack (2^144) h (fun _ => f i) * ((2^144)^h)^13)
      ((succ i).map (splice Z az c)))
    (ca : mismatch A ax c = 0) (cz : mismatch Z az c = 0) :
    (∀ i, A i = dataRow (2^144) h 114 (unsigned succ s) i) ∧
    (∀ i, Z i = dataRow (2^144) h 114 (refCol succ f 13) i) ∧
    (∀ b < h, ∀ t ≤ 113, ∀ i, refCol succ f 13 b t i < 2^106) := by
  let x := unsigned succ s
  let y := refCol succ f 13
  have sy (b : ℕ) (_ : b < h) (t : ℕ) (ht : t ≤ 113) (i : State) : y b t i < 2^106 := by
    unfold y refCol
    split
    · exact sz _ (by omega) _
    · decide
  have axeq (i : State) : A i = dataRow (2^144) h 114 x i := by
    have e := funext (fun b => funext (fun t => funext (initial_eq succ (s b) t)))
    unfold x unsigned
    rw [← e]
    apply packed_trajectory succ 144 h 114 (fun b => initial (s b)) A ax c _ ca _ i
    · intro j
      rw [data_initial]
      exact ra j
    · intro j t ht b hb
      rw [initial_eq]
      exact (sa b hb t (by omega) j).trans (by decide)
  have azeq (i : State) : Z i = dataRow (2^144) h 114 y i := by
    have e := funext (fun b => funext (fun t => funext (delayed_eq succ f 13 b t)))
    unfold y
    rw [← e]
    apply packed_trajectory succ 144 h 114 (delayed f 13) Z az c _ cz _ i
    · intro j
      rw [data_delayed _ _ _ _ _ _ (by decide)]
      exact rz j
    · intro j t ht b hb
      rw [delayed_eq]
      exact (sy b hb t (by omega) j).trans (by decide)
  exact ⟨axeq,azeq,sy⟩

end SquareFreeLists.Signed
