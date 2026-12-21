module

public import SquareFree.Core
public import SquareFree.PureColumns

@[expose] public section

namespace SquareFreeLists.Q18
open SquareFreeLists.Packed SquareFreeLists.Signed

def ChargeFacts (s : ℕ → Column) (A Z : Column) (i : State) : Prop :=
  charge 8 A Z i = blocks (2^144) 8 97
    (fun t a => unsigned succ s a t i - refCol succ fValue 13 a t i) ∧
  charge 8 Z A i = blocks (2^144) 8 97
    (fun t a => refCol succ fValue 13 a t i - unsigned succ s a t i) ∧
  (∀ a < 8, ∀ t ≤ 113, unsigned succ s a t i < 2^106) ∧
  (∀ a < 8, ∀ t ≤ 113, refCol succ fValue 13 a t i < 2^106)

theorem lane_charges (d tags : ℕ → ℕ) (s : ℕ → Column)
    (seeds : ∀ a j, s a j = d a * source tag (tags a) j)
    (small : ∀ a, d a < 2^50) (sx sz : Step) (pinx pinz P N pinp pinn : Column)
    (p n : ℕ)
    (seedx : ∀ j v, sx j v = bitRow 144 8 114 (pack (2^144) 8 (fun b => s b j)) v)
    (seedz : ∀ j v, sz j v = bitRow 144 8 114
       (pack (2^144) 8 (fun _ => fValue j) * ((2^144)^8)^13) v)
    (checked : Signed.check 8 p n (value sx pinx) (value sz pinz) P N cut pinx pinz pinp pinn = 0)
    (i : State) : ChargeFacts s (value sx pinx) (value sz pinz) i := by
  have wp (j : State) := (validity_sound weights_correct j).1
  have wf (j : State) := (validity_sound weights_correct j).2
  have wu (j : State) : weight j ≤ 255 := Nat.and_le_right
  have sa : ∀ a < 8, ∀ t ≤ 113, ∀ j, powers succ (s a) t j < 2^106 := by
    intro a _ t ht j
    apply input_small succ weight _ wp wu wf _ ht j
    intro k
    rw [seeds]
    unfold source
    split
    · rw [Nat.mul_one]
      exact (small a).le
    · simp
  have smallZ : ∀ t ≤ 113, ∀ j, powers succ fValue t j < 2^106 :=
    fun _ ht j => input_small succ weight fValue wp wu wf (fun _ => (slot_bound _ _ _).le) ht j
  simp only [Signed.check, rowTest, Nat.or_eq_zero_iff] at checked
  obtain ⟨⟨⟨⟨⟨ca,cz⟩,_⟩,_⟩,_⟩,_⟩ := checked
  have ra (j : State) := (congrFun (rows sx pinx) j).trans (seedx j _)
  have rz (j : State) := (congrFun (rows sz pinz) j).trans (seedz j _)
  obtain ⟨ea,ez,sy⟩ := unsigned_rows succ cut 8 fValue s _ _ pinx pinz sa smallZ ra rz ca cz
  exact ⟨Signed.charge_eq 8 (by decide) _ _ _ _ ea ez sa sy i,
    Signed.charge_eq 8 (by decide) _ _ _ _ ez ea sy sa i,
    fun a ha t ht => sa a ha t ht i, fun a ha t ht => sy a ha t ht i⟩

end SquareFreeLists.Q18

namespace SquareFreeLists.Q18
open SquareFreeLists.Packed SquareFreeLists.Signed
namespace C0
theorem charges : ∀ i, ChargeFacts sigS A Z i :=
  lane_charges sigD sigTag sigS (fun _ _ => rfl) (fun _ => slot_bound _ _ _)
    sx sz pinx pinz P N pinp pinn boundp boundn
    (fun i v => congrArg (fun x => bitRow 144 8 114 x v) (seedA i))
    (fun i v => congrArg (fun x => bitRow 144 8 114 x v) (seedY i)) checked
end C0

namespace C1
theorem charges : ∀ i, ChargeFacts sigS A Z i :=
  lane_charges sigD sigTag sigS (fun _ _ => rfl) (fun _ => slot_bound _ _ _)
    sx sz pinx pinz P N pinp pinn boundp boundn
    (fun i v => congrArg (fun x => bitRow 144 8 114 x v) (seedA i))
    (fun i v => congrArg (fun x => bitRow 144 8 114 x v) (seedY i)) checked
end C1

namespace C2
theorem charges : ∀ i, ChargeFacts sigS A Z i :=
  lane_charges sigD sigTag sigS (fun _ _ => rfl) (fun _ => slot_bound _ _ _)
    sx sz pinx pinz P N pinp pinn boundp boundn
    (fun i v => congrArg (fun x => bitRow 144 8 114 x v) (seedA i))
    (fun i v => congrArg (fun x => bitRow 144 8 114 x v) (seedY i)) checked
end C2

namespace C3
theorem charges : ∀ i, ChargeFacts sigS A Z i :=
  lane_charges sigD sigTag sigS (fun _ _ => rfl) (fun _ => slot_bound _ _ _)
    sx sz pinx pinz P N pinp pinn boundp boundn
    (fun i v => congrArg (fun x => bitRow 144 8 114 x v) (seedA i))
    (fun i v => congrArg (fun x => bitRow 144 8 114 x v) (seedY i)) checked
end C3

namespace C4
theorem charges : ∀ i, ChargeFacts sigS A Z i :=
  lane_charges sigD sigTag sigS (fun _ _ => rfl) (fun _ => slot_bound _ _ _)
    sx sz pinx pinz P N pinp pinn boundp boundn
    (fun i v => congrArg (fun x => bitRow 144 8 114 x v) (seedA i))
    (fun i v => congrArg (fun x => bitRow 144 8 114 x v) (seedY i)) checked
end C4

namespace C5
theorem charges : ∀ i, ChargeFacts sigS A Z i :=
  lane_charges sigD sigTag sigS (fun _ _ => rfl) (fun _ => slot_bound _ _ _)
    sx sz pinx pinz P N pinp pinn boundp boundn
    (fun i v => congrArg (fun x => bitRow 144 8 114 x v) (seedA i))
    (fun i v => congrArg (fun x => bitRow 144 8 114 x v) (seedY i)) checked
end C5

namespace C6
theorem charges : ∀ i, ChargeFacts sigS A Z i :=
  lane_charges sigD sigTag sigS (fun _ _ => rfl) (fun _ => slot_bound _ _ _)
    sx sz pinx pinz P N pinp pinn boundp boundn
    (fun i v => congrArg (fun x => bitRow 144 8 114 x v) (seedA i))
    (fun i v => congrArg (fun x => bitRow 144 8 114 x v) (seedY i)) checked
end C6

set_option maxRecDepth 32768 in
set_option maxHeartbeats 400000000 in
theorem chargeAll :
    Conv.evaluate columnB (charge 8 C0.A C0.Z) (fun b => sigXp (Fin.ofNat 57 (C0.sigTag b))) = true ∧
    Conv.evaluate columnB (charge 8 C0.Z C0.A) (fun b => sigXn (Fin.ofNat 57 (C0.sigTag b))) = true ∧
    Conv.evaluate columnB (charge 8 C1.A C1.Z) (fun b => sigXp (Fin.ofNat 57 (C1.sigTag b))) = true ∧
    Conv.evaluate columnB (charge 8 C1.Z C1.A) (fun b => sigXn (Fin.ofNat 57 (C1.sigTag b))) = true ∧
    Conv.evaluate columnB (charge 8 C2.A C2.Z) (fun b => sigXp (Fin.ofNat 57 (C2.sigTag b))) = true ∧
    Conv.evaluate columnB (charge 8 C2.Z C2.A) (fun b => sigXn (Fin.ofNat 57 (C2.sigTag b))) = true ∧
    Conv.evaluate columnB (charge 8 C3.A C3.Z) (fun b => sigXp (Fin.ofNat 57 (C3.sigTag b))) = true ∧
    Conv.evaluate columnB (charge 8 C3.Z C3.A) (fun b => sigXn (Fin.ofNat 57 (C3.sigTag b))) = true ∧
    Conv.evaluate columnB (charge 8 C4.A C4.Z) (fun b => sigXp (Fin.ofNat 57 (C4.sigTag b))) = true ∧
    Conv.evaluate columnB (charge 8 C4.Z C4.A) (fun b => sigXn (Fin.ofNat 57 (C4.sigTag b))) = true ∧
    Conv.evaluate columnB (charge 8 C5.A C5.Z) (fun b => sigXp (Fin.ofNat 57 (C5.sigTag b))) = true ∧
    Conv.evaluate columnB (charge 8 C5.Z C5.A) (fun b => sigXn (Fin.ofNat 57 (C5.sigTag b))) = true ∧
    Conv.evaluate columnB (charge 8 C6.A C6.Z) (fun b => sigXp (Fin.ofNat 57 (C6.sigTag b))) = true ∧
    Conv.evaluate columnB (charge 8 C6.Z C6.A) (fun b => sigXn (Fin.ofNat 57 (C6.sigTag b))) = true :=
  ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩
theorem signedCheck : SignedCheck B := by
  intro a ha
  have hn : a.val ≠ 9 := by omega
  have ht := tag_assignment a ha
  have hu : compact a < 56 := by unfold compact; split <;> omega
  by_cases h0 : compact a < 8
  · simp only [lanePick, if_neg hn, if_pos h0] at ht
    exact chargeBound C0.A C0.Z C0.sigD C0.sigTag C0.sigS (fun _ _ => rfl)
      C0.charges chargeAll.1 chargeAll.2.1 a (compact a - 0) (by omega) ht
      (by simp only [sigD, lanePick, if_neg hn, if_pos h0])
  by_cases h1 : compact a < 16
  · simp only [lanePick, if_neg hn, if_neg h0, if_pos h1] at ht
    exact chargeBound C1.A C1.Z C1.sigD C1.sigTag C1.sigS (fun _ _ => rfl)
      C1.charges chargeAll.2.2.1 chargeAll.2.2.2.1 a (compact a - 8) (by omega) ht
      (by simp only [sigD, lanePick, if_neg hn, if_neg h0, if_pos h1])
  by_cases h2 : compact a < 24
  · simp only [lanePick, if_neg hn, if_neg h0, if_neg h1, if_pos h2] at ht
    exact chargeBound C2.A C2.Z C2.sigD C2.sigTag C2.sigS (fun _ _ => rfl)
      C2.charges chargeAll.2.2.2.2.1 chargeAll.2.2.2.2.2.1 a (compact a - 16) (by omega) ht
      (by simp only [sigD, lanePick, if_neg hn, if_neg h0, if_neg h1, if_pos h2])
  by_cases h3 : compact a < 32
  · simp only [lanePick, if_neg hn, if_neg h0, if_neg h1, if_neg h2, if_pos h3] at ht
    exact chargeBound C3.A C3.Z C3.sigD C3.sigTag C3.sigS (fun _ _ => rfl)
      C3.charges chargeAll.2.2.2.2.2.2.1 chargeAll.2.2.2.2.2.2.2.1 a (compact a - 24) (by omega) ht
      (by simp only [sigD, lanePick, if_neg hn, if_neg h0, if_neg h1, if_neg h2, if_pos h3])
  by_cases h4 : compact a < 40
  · simp only [lanePick, if_neg hn, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4] at ht
    exact chargeBound C4.A C4.Z C4.sigD C4.sigTag C4.sigS (fun _ _ => rfl)
      C4.charges chargeAll.2.2.2.2.2.2.2.2.1 chargeAll.2.2.2.2.2.2.2.2.2.1 a (compact a - 32) (by omega) ht
      (by simp only [sigD, lanePick, if_neg hn, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4])
  by_cases h5 : compact a < 48
  · simp only [lanePick, if_neg hn, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5] at ht
    exact chargeBound C5.A C5.Z C5.sigD C5.sigTag C5.sigS (fun _ _ => rfl)
      C5.charges chargeAll.2.2.2.2.2.2.2.2.2.2.1 chargeAll.2.2.2.2.2.2.2.2.2.2.2.1 a (compact a - 40) (by omega) ht
      (by simp only [sigD, lanePick, if_neg hn, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5])
  simp only [lanePick, if_neg hn, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5] at ht
  exact chargeBound C6.A C6.Z C6.sigD C6.sigTag C6.sigS (fun _ _ => rfl)
    C6.charges chargeAll.2.2.2.2.2.2.2.2.2.2.2.2.1 chargeAll.2.2.2.2.2.2.2.2.2.2.2.2.2 a (compact a - 48) (by omega) ht
    (by simp only [sigD, lanePick, if_neg hn, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5])
end SquareFreeLists.Q18
