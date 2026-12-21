module

public import SquareFree.Core
public import SquareFree.PureSigned

@[expose] public section

namespace SquareFreeLists.Q18
open Canonical.Q18

noncomputable abbrev ratio : ℝ := 26021 / 20000
noncomputable abbrev ceilingRatio : ℝ := 1302861 / 1000000
noncomputable abbrev stretch : ℝ := (ceilingRatio / ratio)^84
noncomputable abbrev tail : ℝ := ((ratio^39)⁻¹ / (ratio - 1)) * (ceilingRatio / ratio)^100

theorem stretch_ok : stretch ≤ (stretchNum : ℝ) / 10^16 := by
  norm_num [stretch,ceilingRatio,ratio,stretchNum]

theorem tail_ok : tail ≤ (tailNum : ℝ) / 10^16 := by
  norm_num [tail,ceilingRatio,ratio,tailNum]

def arithmeticTest (a : Fin 57) : Prop :=
  0 < sigD a ∧ sigLo a ≤ 10^8 ∧ 10^8 ≤ sigHi a ∧
  endpointL a * sigD a * 10^18 +
    45160799329830 * (10^8 * stretchNum + sigP a * tailNum + sigXp a) ≤
    45160799329830 * (10^24 + sigLo a * stretchNum) ∧
  45160799329830 * (10^24 + sigHi a * stretchNum + sigN a * tailNum + sigXn a) ≤
    endpointH a * sigD a * 10^18 + 45160799329830 * (10^8 * stretchNum)

instance (a : Fin 57) : Decidable (arithmeticTest a) := by unfold arithmeticTest; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem arithmetic_ok : ∀ a : Fin 57, a ≠ 9 → arithmeticTest a := by decide +kernel

/-- All comparisons are outward. The errors of periods 19–39 use the two
rows sigXp, sigXn in units of 10⁻²⁴. -/
theorem endpoint_arithmetic (a : Fin 57) (ha : a ≠ 9) :
    (endpointL a : ℝ) / 10^6 ≤
      (45160799329830 / (sigD a : ℝ)) *
        (1 - (1 - (sigLo a : ℝ) / 100000000) * stretch -
          ((sigP a : ℝ) / 100000000) * tail - (sigXp a : ℝ) / 10^24) ∧
    (45160799329830 / (sigD a : ℝ)) *
        (1 + ((sigHi a : ℝ) / 100000000 - 1) * stretch +
          ((sigN a : ℝ) / 100000000) * tail + (sigXn a : ℝ) / 10^24) ≤
      (endpointH a : ℝ) / 10^6 := by
  obtain ⟨hd,hl,hh,h₁,h₂⟩ := arithmetic_ok a ha
  have hd' : (0:ℝ) < sigD a := by exact_mod_cast hd
  have hl' : (sigLo a : ℝ) ≤ 10^8 := by exact_mod_cast hl
  have hh' : (10:ℝ)^8 ≤ sigHi a := by exact_mod_cast hh
  have hlo : (endpointL a : ℝ) * sigD a * 10^18 +
      45160799329830 * (10^8 * (stretchNum : ℝ) + sigP a * (tailNum : ℝ) + sigXp a) ≤
      45160799329830 * (10^24 + sigLo a * (stretchNum : ℝ)) := by exact_mod_cast h₁
  have hhi : (45160799329830:ℝ) *
      (10^24 + sigHi a * (stretchNum : ℝ) + sigN a * (tailNum : ℝ) + sigXn a) ≤
      endpointH a * (sigD a : ℝ) * 10^18 + 45160799329830 * (10^8 * (stretchNum : ℝ)) := by
    exact_mod_cast h₂
  constructor
  · rw [div_mul_eq_mul_div,le_div_iff₀ hd']
    have hu := mul_le_mul_of_nonneg_left stretch_ok
      (by linarith only [hl'] : 0 ≤ 1 - (sigLo a : ℝ) / 100000000)
    have hv := mul_le_mul_of_nonneg_left tail_ok (Nat.cast_nonneg (α := ℝ) (sigP a))
    linarith only [hu,hv,hlo]
  rw [div_mul_eq_mul_div,div_le_iff₀ hd']
  have hu := mul_le_mul_of_nonneg_left stretch_ok
    (by linarith only [hh'] : 0 ≤ (sigHi a : ℝ) / 100000000 - 1)
  have hv := mul_le_mul_of_nonneg_left tail_ok (Nat.cast_nonneg (α := ℝ) (sigN a))
  linarith only [hu,hv,hhi]

end SquareFreeLists.Q18

namespace SquareFreeLists.Q18
open Reversal Canonical LongError

structure KernelFacts : Prop where
  start : f (state 18 []) = 754942328676942
  spectrum : (1302860 / 1000000 : ℝ) • f ≤ op f ∧
    op f ≤ (1302861 / 1000000 : ℝ) • f
  liftF : Lift Canonical.Q18.desc (fun i => (fValue i : ℝ)) f
  weight : ∀ {k : ℕ}, k ≤ 37 → W k = (numerator k : ℝ) / 270964795978980
  root : ∀ {k a : ℕ}, k ≤ 113 → a < 57 →
      Packed.digit (2^56) a (Packed.digit ((2^56)^57) k rootValue) =
        Packed.powers succ (Packed.source tag a) k 0
  terminal : ∀ a : Fin 57, a ≠ 9 →
    TernaryCertificate (Canonical.transfer succ) (Canonical.freeRow succ 0)
      (fun i => (fValue i : ℝ)) (fun i => (Packed.source tag a.val i : ℝ))
      39 13 25 84 100 (sigD a) ((sigLo a : ℝ) / 100000000) ((sigHi a : ℝ) / 100000000)
      ((sigP a : ℝ) / 100000000) ((sigN a : ℝ) / 100000000)

end SquareFreeLists.Q18

namespace SquareFreeLists.Q18

theorem kernelFacts : KernelFacts :=
  ⟨checked_f_start,checked_spectrum,checked_f,checked_W,root_pow,terminal_cert⟩

end SquareFreeLists.Q18

namespace SquareFreeLists.Q18
open Reversal LongError Finset Canonical Canonical.Q18 Transport

noncomputable def allowance : ℝ :=
  1302860 / 1000000 - (ratio + ((ratio^39)⁻¹ / (ratio-1)) * ratio)

/-- Inductive allowance for the period 19–39 part only. -/
def GrowthInput : Prop :=
  ∀ n, (∀ i < n, ratio * U i f ≤ U (i+1) f) → near (n+1) f ≤ allowance * U n f

/-- The two finite-window corrections for each active terminal, using
the same signed gaps as the transfer certificate. -/
def CorrectionInput : Prop :=
  ∀ a : Fin 57, a ≠ 9 → ∀ k, 25 ≤ k →
    let z := ∑ i ∈ range (13+min 84 k), near (k+13-i)
      (ternaryGap Q f (indicator (shape a)) (sigD a) 13 i)
    z ≤ ((sigXp a : ℝ)/10^24) * U k f ∧ -z ≤ ((sigXn a : ℝ)/10^24) * U k f

theorem growth (h : GrowthInput) (j : ℕ) :
    0 < U j f ∧ ratio * U j f ≤ U (j+1) f ∧ U (j+1) f ≤ ceilingRatio * U j f := by
  have hf : 0 ≤ f := Lift.zero.le kernelFacts.liftF Canonical.Q18.closed (fun _ => Nat.cast_nonneg _)
  have hstart : 0 < U 0 f := by
    rw [Reversal.at_zero,kernelFacts.start]
    norm_num
  refine Split.growth (concrete Letter 18)
    (E := fun n => ternaryError Q U n - near n) (c := 39) ⟨residual⟩ hf hstart
    kernelFacts.spectrum.1 kernelFacts.spectrum.2 (by norm_num [ratio])
    (cost := allowance) (by unfold allowance; linarith) ?_ j
  intro n hn
  rw [LinearMap.sub_apply,sub_sub_cancel]
  exact h n hn

theorem weight_growth (h : GrowthInput) (j : ℕ) :
    0 < W j ∧ ratio * W j ≤ W (j+1) ∧ W (j+1) ≤ ceilingRatio * W j := by
  obtain ⟨hp,hl,hu⟩ := growth h j
  change 0 < U j f / 270964795978980 ∧ ratio * (U j f / 270964795978980) ≤
      U (j+1) f / 270964795978980 ∧
      U (j+1) f / 270964795978980 ≤ ceilingRatio * (U j f / 270964795978980)
  rw [← mul_div_assoc,← mul_div_assoc]
  exact ⟨by positivity,div_le_div_of_nonneg_right hl (by norm_num),
    div_le_div_of_nonneg_right hu (by norm_num)⟩

noncomputable def scales (h : GrowthInput) : Scaling.Scales where
  cut := 22
  K := 100000000
  L := shortScale
  W := W
  a := 1302861
  b := 1000000
  hcut := by decide
  hK := by decide
  hL := fun _ _ => by unfold shortScale; positivity
  hW := fun j => (weight_growth h j).1
  ha := by decide
  hb := by decide
  grow := fun j => by
    push_cast
    exact (weight_growth h j).2.2

theorem genuine_count (v : List Letter) (hv : Valid v) (j : ℕ) (hj : j + v.length ≤ 37) :
    (initialCount input.root v j : ℝ) = 6 * F v j :=
  initialCount_eq kernelFacts.root hv.1 (two_of_good hv.1 (by have := hv.2.2.1; omega))
    hv.2.2.2 j hj

theorem dead_ninth (j : ℕ) (hj : 24 ≤ j) : F (shape 9) j = 0 :=
  ninth_zero genuine_count j hj

theorem stationary (h : GrowthInput) (hc : CorrectionInput) (a : Fin 57) (j : ℕ) (hj : 25 ≤ j) :
    (endpointL a : ℝ) * W j ≤ 1000000 * F (shape a) j ∧
      1000000 * F (shape a) j ≤ (endpointH a : ℝ) * W j := by
  by_cases ha : a = 9
  · subst a
    change (endpointL 9 : ℝ) * W j ≤ 1000000 * F (shape 9) j ∧
      1000000 * F (shape 9) j ≤ (endpointH 9 : ℝ) * W j
    rw [dead_ninth j (by omega),show endpointL 9 = 0 by decide,show endpointH 9 = 0 by decide]
    simp
  have cert := kernelFacts.liftF.certificate (source_lift a) Canonical.Q18.closed (kernelFacts.terminal a ha)
  have hd : (0 : ℝ) < sigD a := Nat.cast_pos.mpr (arithmetic_ok a ha).1
  have bh := Split.continuation (concrete Letter 18)
    (D := near) (c := 39) ⟨residual⟩ kernelFacts.spectrum.2
    (β := ratio) (by norm_num [ratio]) (by norm_num [ratio])
    (fun n => (growth h n).1) (fun n => (growth h n).2.1)
    (by decide : 13 ≤ 39) (by decide : 84 ≤ 100) hd
    (by norm_num : (0 : ℝ) < 45160799329830) cert hj (hc a ha j hj)
  have rev : U (j+13) (indicator (shape a)) / 6 = F (shape a) j := by
    have hz := (shape_spec a).1
    have e := reversal (shape_two a) (show (shape a).length ≤ 18 by omega) j
    rw [hz] at e
    rw [← e]
    ring
  have he : U j f / (6 * 45160799329830) = W j := by
    rw [show (6:ℝ) * 45160799329830 = 270964795978980 by norm_num]
    rfl
  dsimp only at bh
  rw [rev,he] at bh
  have h1 := (endpoint_arithmetic a ha).1.trans bh.1
  have h2 := bh.2.trans (endpoint_arithmetic a ha).2
  have hw := (weight_growth h j).1
  have hu := (le_div_iff₀ hw).mp h1
  have hl := (div_le_iff₀ hw).mp h2
  constructor <;> linarith only [hu,hl]

theorem attest (h : GrowthInput) (hc : CorrectionInput) : Attested (scales h) input := by
  refine ⟨rfl,rfl,genuine_count,?_,?_,?_,stationary h hc⟩
  · intro j hj
    change (numerator j : ℝ) = 270964795978980 * W j
    rw [kernelFacts.weight (by omega : j ≤ 37)]
    ring
  · intro j
    have hx := (weight_growth h j).2.2
    change 1000000 * W (j+1) ≤ 1302861 * W j
    unfold ceilingRatio at hx
    linarith
  intro j
  have hx := (weight_growth h j).2.1
  change 26021 * W j ≤ 20000 * W (j+1)
  unfold ratio at hx
  linarith

theorem weight_prefix (h : GrowthInput) (j : ℕ) (hj : j < 22) :
    (PriceSupport.Q22.W j : ℝ) = 270964795978980 * (scales h).W j := by
  have hnum : ∀ i : Fin 22, PriceSupport.Q22.W i.val = numerator i.val := by decide +kernel
  change (PriceSupport.Q22.W j : ℝ) = 270964795978980 * W j
  rw [show PriceSupport.Q22.W j = numerator j from hnum ⟨j,hj⟩,
    kernelFacts.weight (by omega : j ≤ 37)]
  ring

end SquareFreeLists.Q18

namespace SquareFreeLists.Canonical.Q18
open Reversal Transport PriceSupport Finset

def prefixOK (v : List Letter) (a : Fin 57) : Bool :=
  decide (v = (shape a).take v.length)

/-- Select matching full terminal indices once before reading all horizons. -/
def withTips (v : List Letter) : List (Fin 57) → (List (Fin 57) → Bool) → Bool
  | [], k => k []
  | a::t, k => if prefixOK v a then withTips v t (fun z => k (a::z)) else withTips v t k

def tips (v : List Letter) := (List.finRange 57).filter (prefixOK v)

def testCount (v : List Letter) (t : List (Fin 57)) (j : ℕ) :=
  if j+v.length < 13 then Circular.countFrom v j else
    (t.map (fun a : Fin 57 => Packed.readSlot 56 a.val
      (Packed.readSlot (56*57) (j+v.length) input.root))).sum / 6

def testLow (v : List Letter) (t : List (Fin 57)) (j : ℕ) :=
  testCount v t j * 1000000 * 270964795978980 * 1000000^(j-25) /
    (input.num (min j 25) * 1302861^(j-25))

def testHigh (v : List Letter) (t : List (Fin 57)) (j : ℕ) :=
  Scaling.roundFee (testCount v t j * 1000000 * 270964795978980 * 20000^(j-25)) 1
    (input.num (min j 25) * 26021^(j-25))

def testBook (v : List Letter) (t : List (Fin 57)) : Bool :=
  let d := 13-v.length
  let lo := (t.map input.L).sum * 1000000^d / 1302861^d
  let hi := Scaling.roundFee ((t.map input.H).sum * 20000^d) 1 (26021^d)
  decide (Q22.book.lo v = 100 * min lo ((bridge v).inf' (bridge_nonempty v) (testLow v t))) &&
  decide (Q22.book.hi v = 100 * max hi ((bridge v).sup (testHigh v t))) &&
  (List.range 22).all fun j => decide (Q22.book.count v j = testCount v t j)

def checkBook (v : List Letter) := withTips v (List.finRange 57) (testBook v)

def runBooks : Bool :=
  (grow [0,1] 11).all fun u => u.length < 3 || checkBook (natLabels u)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem all_books : runBooks = true := by rfl

theorem withTips_eq (v : List Letter) (s : List (Fin 57)) (k : List (Fin 57) → Bool) :
    withTips v s k = k (s.filter (prefixOK v)) := by
  induction s generalizing k with
  | nil => rfl
  | cons a s ih =>
    cases he : prefixOK v a <;> simp only [withTips,he,List.filter_cons,if_true,
      Bool.false_eq_true,if_false,ih]

variable {v : List Letter}

theorem tips_eq (hv : Valid v) (g : Fin 57 → ℕ) :
    ((tips v).map g).sum = selectSum v g := by
  have hn : (tips v).Nodup := (List.nodup_finRange 57).filter _
  have ht : (tips v).toFinset =
      (univ.filter fun a : Fin 57 => canon v = (shape a).take v.length) := by
    ext a
    simp [tips,prefixOK,hv.2.1]
  rw [← List.sum_toFinset _ hn,ht,sum_filter]
  rfl

theorem testCount_eq (hv : Valid v) (j : ℕ) :
    testCount v (tips v) j = shortNat input v j := by
  rw [testCount,shortNat,if_pos (legal hv),initialCount]
  split
  · exact (Nat.mul_div_cancel_left _ (by decide : 0 < 6)).symm
  rw [tips_eq hv]
  rfl

theorem labels_eq (v : List Letter) : natLabels (v.map Fin.val) = v := by
  have h : Fin.ofNat 3 ∘ (Fin.val : Letter → ℕ) = id := by
    funext a
    fin_cases a <;> rfl
  rw [natLabels,List.map_map,h,List.map_id]

theorem books_match (hv : Valid v) :
    Q22.book.lo v = (book input).lo v ∧ Q22.book.hi v = (book input).hi v ∧
      ∀ j, j < 22 → Q22.book.count v j = (book input).count v j := by
  have h := List.all_eq_true.mp all_books _ (valid_mem hv)
  have hx : testBook v (tips v) = true := by
    simpa only [List.length_map,decide_eq_true_eq,labels_eq,checkBook,withTips_eq,tips,
      Bool.or_eq_true,not_lt.mpr hv.2.2.1,false_or] using h
  have hl : testLow v (tips v) = finiteLower input v := by
    funext j
    rw [testLow,testCount_eq hv]
    rfl
  have hh : testHigh v (tips v) = finiteUpper input v := by
    funext j
    rw [testHigh,testCount_eq hv]
    rfl
  simp only [testBook,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    hl,hh,tips_eq hv,testCount_eq hv] at hx
  simp only [book,if_pos (legal hv)]
  exact ⟨hx.1.1,hx.1.2,hx.2⟩

theorem price_sound {σ : Scaling.Scales} (h : Attested σ input) : Sound σ Q22.book := by
  constructor
  · intro v hv j hj
    rw [(books_match hv).2.2 j (h.cut ▸ hj)]
    exact h.sound.exact v hv j hj
  intro v hv j hj
  rw [(books_match hv).1,(books_match hv).2.1]
  exact h.sound.band v hv j hj

theorem price_gap : Q22.book.hi [0,1,0] ≤ Q22.book.lo [0,1,2] := by decide +kernel

theorem price_initial {σ : Scaling.Scales} (h : Attested σ input) (j : ℕ) :
    F ([0,1,0] : List Letter) j ≤ F ([0,1,2] : List Letter) j :=
  (price_sound h).initial (early h) price_gap j

end SquareFreeLists.Canonical.Q18

namespace SquareFreeLists.Q18
open Scaling
open PriceSupport

/-- Executable counterparts of the three horizon-dependent rounding
quantities. Only the first 23 weight numerators are needed. -/
def feeUnits (j : ℕ) : ℕ :=
  if j < 22 then roundFee (Q22.W j) (shortScale j) 270964795978980 else 100000000

def stepNum (j : ℕ) : ℕ :=
  if j+1 < 22 then shortScale (j+1) else if j < 22 then 100000000 else 1000000

def stepDen (j : ℕ) : ℕ :=
  if j+1 < 22 then shortScale j
  else if j < 22 then roundFee (Q22.W (j+1)) (shortScale j) 270964795978980 else 1302861

theorem ceil_roundFee (m w d : ℕ) (hd : 0 < d) :
    ⌈(m:ℝ) / d * w⌉₊ = roundFee m w d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_mul_eq_mul_div]
  apply le_antisymm
  · rw [Nat.ceil_le,div_le_iff₀ hd']
    exact_mod_cast roundFee_ge m w hd
  let t := ⌈(m:ℝ) * w / d⌉₊
  have ht : m * w ≤ t * d := by
    have hr := (div_le_iff₀ hd').mp (Nat.le_ceil ((m:ℝ) * w / d))
    change (m:ℝ) * w ≤ (t:ℝ) * d at hr
    exact_mod_cast hr
  change (m*w+d-1)/d ≤ t
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul hd,Nat.succ_mul]
  omega

theorem units_exact (σ : Scales) (hc : σ.cut = 22) (hK : σ.K = 100000000)
    (hL : σ.L = shortScale) (ha : σ.a = 1302861) (hb : σ.b = 1000000)
    (hw : ∀ j, j ≤ 22 → σ.W j = (Q22.W j : ℝ) / 270964795978980) (j : ℕ) :
    weightUnits σ j = feeUnits j ∧ num σ j = stepNum j ∧ den σ j = stepDen j := by
  constructor
  · rw [weightUnits,feeUnits,hc,hK,hL]
    split
    · rename_i h
      rw [hw j h.le]
      exact_mod_cast ceil_roundFee (Q22.W j) (shortScale j) 270964795978980 (by decide)
    rfl
  constructor
  · rw [num,stepNum,hc,hK,hL,hb]
  rw [den,stepDen,hc,hL,ha]
  split
  · rfl
  split
  · rename_i h
    rw [hw _ (by omega : j+1 ≤ 22)]
    exact_mod_cast ceil_roundFee (Q22.W (j+1)) (shortScale j) 270964795978980 (by decide)
  rfl

theorem numerator_prefix : ∀ i : Fin 23, Q22.W i.val = numerator i.val := by decide +kernel

end SquareFreeLists.Q18

namespace SquareFreeLists.Q18
open Scaling

/-- Convert the numerical Bellman check to wholly natural arithmetic, even
at the transition from horizon 21 to horizon 22. -/
theorem scales_units (h : GrowthInput) (j : ℕ) :
    weightUnits (scales h) j = feeUnits j ∧ num (scales h) j = stepNum j ∧
      den (scales h) j = stepDen j := by
  apply units_exact (scales h) rfl rfl rfl rfl rfl _ j
  intro i hi
  rw [show PriceSupport.Q22.W i = numerator i from numerator_prefix ⟨i,by omega⟩]
  exact kernelFacts.weight (by omega)

end SquareFreeLists.Q18
