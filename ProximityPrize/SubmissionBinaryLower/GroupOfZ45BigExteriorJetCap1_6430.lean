-- Check the largest proofs in sequence.
import ProximityPrize.SubmissionBinaryLower.GroupOfStrongFourthGates6430
import ProximityPrize.SubmissionBinaryLower.GroupOfZ45BigExteriorMoments6430
import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorGraphCapture6411
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridDebt6407
import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleProfile
import ProximityPrize.SubmissionBinaryLower.NativePlaceZeroMiddleSimple6407
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.Z45ExteriorCommon49

-- Source unit Z45BigExteriorPrice6433.lean
section UnitOfZ45BigExteriorPrice6433
/-! A separate multiplicity schedule for the small residual. -/

namespace ProximityPrize.SubmissionBinaryLower.B6445Big

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402LocalMoments
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice B6402ExceptionalSystem B6402ExceptionalSupport
open B6401FactorBound (G_val)
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407NativeLabelAssembly B6407NativePlace B6407ZeroMiddle B6407ZeroMiddleHybrid
open B6407GradedShear B6407MixedGradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (diagonalTop)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407TerminalResultant (planeMap planeValue)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open B6419ExteriorBreaker
open B6430StrongFourthGates (A6430 allowance6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes finiteOnes_le)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-! ### Part 1: Plan Constants, `64.49` P64 Allowance Receipt, and Moment Receipts -/

abbrev plan6430 : Plan := ⟨2192, 1902, 655, 4822, 0, 523520000, 0, 0, 354⟩

def jetcap1Witness (q : ℕ) : CapWitness :=
  ⟨true, 852, 8387769140, 100, 142, 430264, 10732701354, 8387819135 * q, 0, 0⟩

theorem jetcap1_allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 1537 12430 13106000000 183032400 q (523599884 * q)
      (5634000000000000000 * q) (jetcap1Witness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

def cornerH6430 (q : ℕ) (c : Fin 3) : ℕ := ![5*q,42*q,42*q] c
def cornerS6430 (q : ℕ) (c : Fin 3) : ℕ := ![0,0,37*q] c

private theorem loc_1537_1902 :
    rankKerD 1537 1902 = 2854416495 ∧ localMoment 1537 1902 = 5139577240281 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_1537_1901 :
    rankKerD 1537 1901 = 2853234542 ∧ localMoment 1537 1901 = 5136118845803 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_1536_1901 :
    rankKerD 1536 1901 = 2849130752 ∧ localMoment 1536 1901 = 5127036757376 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2192_1902 :
    rankKerD 2192 1902 = 6325225615 ∧ localMoment 2192 1902 = 13907103598061 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2190_1901 :
    rankKerD 2190 1901 = 6309727045 ∧ localMoment 2190 1901 = 13862416875925 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2189_1901 :
    rankKerD 2189 1901 = 6303206326 ∧ localMoment 2189 1901 = 13844183828344 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_1891_1902 :
    rankKerD 1891 1902 = 4531248238 ∧ localMoment 1891 1902 = 9124598547933 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_1889_1901 :
    rankKerD 1889 1901 = 4518695790 ∧ localMoment 1889 1901 = 9091768853475 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

/-! ### Part 2: Exact Debt & Exterior Margin Formulas at `A = 1478981` -/

def primaryCoeff6430 (c : Fin 6) : ℤ × ℤ × ℤ :=
  ![(1181953, 2853234542, -3458394478),
    (5285743, 2849130752, -12540482905),
    (5285743, 2849130752, -12540482905),
    (15498570, 6309727045, -44686722136),
    (12552448, 4518695790, -32829694458),
    (22019289, 6303206326, -62919769717)] c

def regularUnits6430 : Fin 6 → ℤ := ![0, 0, 0, 1961725, 0, 0]
def tailColumns6430 : Fin 6 → ℤ := ![0, 0, 0, 0, 861105, 0]
def tailSpectral6430 : Fin 6 → ℤ := ![0, 0, 0, 0, 6769383585, 0]

def exteriorUnits6430 : ℕ := 10916529

theorem exteriorUnits_eq6430 :
    (∑ i : Fin 951, (plan6430.J + 3 * plan6430.s + 2 * i.val + 1)) = exteriorUnits6430 := by
  have total (a : ℕ) : (∑ i : Fin 951, (a + 2 * i.val + 1)) = 951 * (a + 1) + 2 * (951 * 950 / 2) := by
    have eq (i : Fin 951) : a + 2 * i.val + 1 = (a + 1) + 2 * i.val := by omega
    simp only [eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_fin_eq_sum_range]
    have cutEq : (∑ i ∈ Finset.range 951, if h : i < 951 then (⟨i, h⟩ : Fin 951).val else 0) =
        ∑ i ∈ Finset.range 951, i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]
    rw [cutEq, Finset.sum_range_id]
    omega
  rw [total]
  decide

private theorem sum_range_quad6430 (n : ℕ) (a b c : ℤ) :
    6 * (∑ i ∈ Finset.range n, (a + b * (i : ℤ) + c * (i : ℤ) * (i : ℤ))) =
      6 * (n : ℤ) * a + 3 * (n : ℤ) * ((n : ℤ) - 1) * b +
        (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem tailBill_linear6430 (s J T H depth d : ℕ) :
    tailBill s J T H depth d =
      (∑ i ∈ Finset.range depth, (((s : ℤ) + 3 * i + 1) * d)) * ((T : ℤ) + 1) +
      (∑ i ∈ Finset.range depth, (((s : ℤ) + 3 * i + 1) * (d * i + J + 5 * i + 1))) * (H : ℤ) := by
  unfold tailBill
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem tail_col_354 :
    (∑ i ∈ Finset.range 354, (((((1902 : ℕ) : ℤ) + 3 * i + 1) * ((1 : ℕ) : ℤ)))) = 861105 := by
  have h := sum_range_quad6430 354 1903 3 0
  have eq : (∑ i ∈ Finset.range 354, (((((1902 : ℕ) : ℤ) + 3 * i + 1) * ((1 : ℕ) : ℤ)))) =
      ∑ i ∈ Finset.range 354, ((1903 : ℤ) + 3 * (i : ℤ) + 0 * (i : ℤ) * (i : ℤ)) := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [eq]
  generalize (∑ i ∈ Finset.range 354, ((1903 : ℤ) + 3 * (i : ℤ) + 0 * (i : ℤ) * (i : ℤ))) = v at h ⊢
  norm_num at h
  omega

private theorem tail_spec_354 :
    (∑ i ∈ Finset.range 354,
      (((((1902 : ℕ) : ℤ) + 3 * i + 1) * (((1 : ℕ) : ℤ) * i + ((4822 + 1902 : ℕ) : ℤ) + 5 * i + 1)))) =
      6769383585 := by
  have h := sum_range_quad6430 354 12797675 31593 18
  have eq : (∑ i ∈ Finset.range 354,
      (((((1902 : ℕ) : ℤ) + 3 * i + 1) * (((1 : ℕ) : ℤ) * i + ((4822 + 1902 : ℕ) : ℤ) + 5 * i + 1)))) =
      ∑ i ∈ Finset.range 354, ((12797675 : ℤ) + (31593 : ℤ) * (i : ℤ) + 18 * (i : ℤ) * (i : ℤ)) := by
    apply Finset.sum_congr rfl; intro i _; push_cast; ring
  rw [eq]
  generalize (∑ i ∈ Finset.range 354, ((12797675 : ℤ) + (31593 : ℤ) * (i : ℤ) + 18 * (i : ℤ) * (i : ℤ))) = v at h ⊢
  norm_num at h
  omega

def debtFormula6430 (q H : ℕ) (n : Fin 6 → ℤ) : ℤ :=
  let T : ℤ := q * plan6430.seed
  ∑ c, n c * ((primaryCoeff6430 c).1 * (T + 1) + (primaryCoeff6430 c).2.1 * H + (primaryCoeff6430 c).2.2 * q +
    regularUnits6430 c * (T + (plan6430.s : ℤ) * H + 1) +
    tailColumns6430 c * (T + 1) + tailSpectral6430 c * H)

theorem debt_formula_eq6430 (q H : ℕ) (n : Fin 6 → ℕ) :
    classDebt plan6430 q H n = debtFormula6430 q H (fun c => n c) := by
  unfold classDebt debtFormula6430
  apply Finset.sum_congr rfl
  intro c _
  have hp : primaryDebt plan6430 q H c =
      (primaryCoeff6430 c).1 * (q * plan6430.seed + 1) +
      (primaryCoeff6430 c).2.1 * H + (primaryCoeff6430 c).2.2 * q := by
    fin_cases c <;>
      norm_num [primaryDebt, primaryCoeff6430, plan6430, Plan.base, classOrder, classPrimary, classMiss,
        loc_1537_1902.1, loc_1537_1902.2, loc_1537_1901.1, loc_1537_1901.2,
        loc_1536_1901.1, loc_1536_1901.2, loc_2192_1902.1, loc_2192_1902.2,
        loc_2190_1901.1, loc_2190_1901.2, loc_2189_1901.1, loc_2189_1901.2,
        loc_1891_1902.1, loc_1891_1902.2, loc_1889_1901.1, loc_1889_1901.2] <;>
      ring
  have hr : regularDebt plan6430 q H c =
      regularUnits6430 c * (q * plan6430.seed + (plan6430.s : ℤ) * H + 1) := by
    fin_cases c
    · simp [regularDebt, regularUnits6430]
    · simp [regularDebt, regularUnits6430, Plan.base, classPrimary, classMiss]
    · simp [regularDebt, regularUnits6430]
    · change (Fintype.card (B6402RegularSystem.Tests 2192 1902 655 4822
        (q * 523520000 + 1902 * H)) : ℤ) = 1961725 * ((q : ℤ) * 523520000 + 1902 * H + 1)
      rw [B6402RegularSystem.card_tests 2192 1902 655 4822 _ (by decide) (by decide)]
      push_cast; ring
    · simp [regularDebt, regularUnits6430]
    · simp [regularDebt, regularUnits6430]
  have ht : tailDebt plan6430 q H c =
      tailColumns6430 c * (q * plan6430.seed + 1) + tailSpectral6430 c * H := by
    fin_cases c
    · simp [tailDebt, tailColumns6430, tailSpectral6430]
    · simp [tailDebt, tailColumns6430, tailSpectral6430]
    · simp [tailDebt, tailColumns6430, tailSpectral6430, tailBill]
    · simp [tailDebt, tailColumns6430, tailSpectral6430]
    · change tailBill 1902 (4822 + 1902) (q * 523520000) H 354 1 =
        861105 * ((q : ℤ) * 523520000 + 1) + 6769383585 * H
      rw [tailBill_linear6430, tail_col_354, tail_spec_354]
      push_cast; ring
    · simp [tailDebt, tailColumns6430, tailSpectral6430]
  rw [hp, hr, ht]
  ring

def planWidth6430 (n : Fin 6 → ℤ) : ℤ :=
  2 * ((plan6430.base : ℤ) * A6430 + (∑ c, n c * classMiss plan6430 c) +
    ((plan6430.b : ℤ) + plan6430.boost) * n 5) - 1

def rawMargin6430 (q H h : ℕ) (a : Profile) : ℤ :=
  let W := planWidth6430 a.counts
  let T : ℤ := q * plan6430.seed
  momentFormula sourceMoments6430 W T q h a.tau 1 -
    momentFormula cofactorMoments6430 (W - a.wf) (T - H) q h a.tau 2 -
    2 * debtFormula6430 q H a.counts

def exteriorDelta6430 (q H h : ℕ) : ℤ :=
  let T : ℤ := q * plan6430.seed
  1902 * (exteriorSlope6412 sourceMoments6430 T q h -
          exteriorSlope6412 cofactorMoments6430 (T - H) q h) -
  2 * (exteriorUnits6430 : ℤ) * (T + (plan6430.s : ℤ) * H + 1)

def exteriorRaw6430 (q H h : ℕ) (a : Profile) (r : ℤ) : ℤ :=
  rawMargin6430 q H h a + exteriorDelta6430 q H h * r

def ExteriorLowerPass6430 (a : Profile) (r : ℤ) : Prop :=
  let W := planWidth6430 a.counts + 1902 * r
  1048575 * ((plan6430.J : ℤ) + plan6430.s) + a.tau * plan6430.s ≤ W ∧
  1048575 * ((plan6430.J : ℤ) + plan6430.s - 5) + a.tau * (plan6430.s - 1) ≤ W - a.wf ∧
  ∀ q : ℕ, q = 1 ∨ q = 2 → ∀ c : Fin 3,
    0 < exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r

/-! ### Part 3: Direct Closure of `ExteriorLowerPass6430` from `(Z)` Alone -/

/-- The same common-root count B appears in both the resultant and locator bounds. -/
theorem exterior_pass_of_direct_row (a : Profile) (r B : ℤ) (hb : 0 ≤ B) (upper : a.wf ≤ 5516046)
    (ht : 0 ≤ a.wf - 5242874) (hn0 : 0 ≤ a.n0) (hn1 : 0 ≤ a.n1) (hv : 0 ≤ a.n3)
    (hE : 0 ≤ a.e2) (_hf : 0 ≤ a.e1) (hr : 0 ≤ r) (hfle : a.e1 ≤ a.n1)
    (hZ : 2097176 + 16 * a.n3 + a.e2 + 4 * B ≤ 8 * (a.wf - 5242874) + 12 * a.n0 + 7 * a.n1)
    (hzt : a.tau ≤ a.wf - 5242874)
    (hzsup : a.tau ≤ r + a.n0 + a.n3 + a.e2 + a.e1 + B)
    (hplane : (a.wf - 5242874) + 2 * (a.n0 + a.n1) ≤ 471099)
    (hderiv : 3 * (a.wf - 5242874) + 4 * (a.n0 + a.n1) < 1048576 + a.n3)
    (band : 143*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176)+95*a.n1+800*a.n0 ≤ 10485688+24*(a.e2+16*a.n3) ∧ (15*a.n1+8*(a.e2+16*a.n3+4*B) ≤ 9*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176) ∨ (280*a.n1+16*a.e2+136*(a.e2+16*a.n3+4*B) ≤ 4194352+144*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176) ∧ 150*a.n1+72*(a.e2+16*a.n3+4*B) ≤ 48+210*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176))))
    (hEv : a.e2 + 3 * a.n3 ≤ 88200) :
    ExteriorLowerPass6430 a r := by
  set t : ℤ := a.wf - 5242874
  have hwf : a.wf = t + 5242874 := by dsimp [t]; omega
  have hWexp : planWidth6430 a.counts =
      7293656713 - 1310 * (a.n0 + a.n1) - 602 * a.e2 := by
    unfold planWidth6430 Profile.counts plan6430 Plan.base classMiss A6430
    rw [Fin.sum_univ_six]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Source room: 1048575 * (4822 + 1902) + 1902 * tau ≤ planWidth6430 + 1902 * r
    dsimp only
    rw [hWexp]
    change 1048575 * ((4822 : ℤ) + 1902) + a.tau * 1902 ≤ _
    omega
  · -- Cofactor room: 1048575 * (4822 + 1902 - 5) + 1901 * tau ≤ planWidth6430 + 1902 * r - wf
    dsimp only
    rw [hWexp, hwf]
    change 1048575 * ((4822 : ℤ) + 1902 - 5) + a.tau * (1902 - 1) ≤ _
    omega
  · have all := exterior_corners6430 t a.n0 a.n1 a.n3 a.e2 a.tau r B hn0 hn1 hv hE hr hb
      (by omega) hzt (by omega) band hZ
    obtain ⟨c0,c1,c2,c3,c4,c5⟩ := all
    intro q hq c
    rcases hq with rfl | rfl <;> fin_cases c
    · have hval : exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
          -1242238321429853330073 + 4797155179512663 * t + 8520141965512298 * a.n0 + 4223327880919472 * a.n1 - 4773375243566136 * a.n3 + 319964213233208 * a.e2 - 946934155120055 * a.tau + 945704757424482 * r := by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp, hwf, Fin.sum_univ_six]
        simp only [Profile.counts, primaryCoeff6430, regularUnits6430, tailColumns6430,
          tailSpectral6430, sourceMoments6430, cofactorMoments6430, exteriorUnits6430,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r
      rw [hval]; exact c0
    · have hval : exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r =
          -1242519732600953048095 + 4797154840469490 * t + 8520229708271190 * a.n0 + 4223415927358824 * a.n1 - 4773098652162630 * a.n3 + 319667820040942 * a.e2 - 946976552557992 * a.tau + 944813137915836 * r := by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp, hwf, Fin.sum_univ_six]
        simp only [Profile.counts, primaryCoeff6430, regularUnits6430, tailColumns6430,
          tailSpectral6430, sourceMoments6430, cofactorMoments6430, exteriorUnits6430,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r
      rw [hval]; exact c1
    · have hval : exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r =
          -1242624946954553687330 + 4797112443031553 * t + 8520317380904130 * a.n0 + 4223503599991764 * a.n1 - 4773098652162630 * a.n3 + 319708109296690 * a.e2 - 946891690756444 * a.tau + 944685845283888 * r := by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp, hwf, Fin.sum_univ_six]
        simp only [Profile.counts, primaryCoeff6430, regularUnits6430, tailColumns6430,
          tailSpectral6430, sourceMoments6430, cofactorMoments6430, exteriorUnits6430,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r
      rw [hval]; exact c2
    · have hval : exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r =
          -2484476640487063108976 + 9594310349861997 * t + 17040283914749902 * a.n0 + 8446655753771830 * a.n1 - 9546750478014284 * a.n3 + 639928425855190 * a.e2 - 1893868308431308 * a.tau + 1891409513042064 * r := by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp, hwf, Fin.sum_univ_six]
        simp only [Profile.counts, primaryCoeff6430, regularUnits6430, tailColumns6430,
          tailSpectral6430, sourceMoments6430, cofactorMoments6430, exteriorUnits6430,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r
      rw [hval]; exact c3
    · have hval : exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r =
          -2485039462829262545020 + 9594309671775651 * t + 17040459400267686 * a.n0 + 8446831846650534 * a.n1 - 9546197295207272 * a.n3 + 639335639470658 * a.e2 - 1893953103307182 * a.tau + 1889626274024772 * r := by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp, hwf, Fin.sum_univ_six]
        simp only [Profile.counts, primaryCoeff6430, regularUnits6430, tailColumns6430,
          tailSpectral6430, sourceMoments6430, cofactorMoments6430, exteriorUnits6430,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r
      rw [hval]; exact c4
    · have hval : exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r =
          -2485249891536463823490 + 9594224876899777 * t + 17040634745533566 * a.n0 + 8447007191916414 * a.n1 - 9546197295207272 * a.n3 + 639416217982154 * a.e2 - 1893783379704086 * a.tau + 1889371688760876 * r := by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp, hwf, Fin.sum_univ_six]
        simp only [Profile.counts, primaryCoeff6430, regularUnits6430, tailColumns6430,
          tailSpectral6430, sourceMoments6430, cofactorMoments6430, exteriorUnits6430,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r
      rw [hval]; exact c5

end ProximityPrize.SubmissionBinaryLower.B6445Big
end UnitOfZ45BigExteriorPrice6433

-- Source unit Z45BigExteriorSurplus6433.lean
section UnitOfZ45BigExteriorSurplus6433
namespace ProximityPrize.SubmissionBinaryLower.B6445Big

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402LocalMoments
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice B6402ExceptionalSystem B6402ExceptionalSupport
open B6401FactorBound (G_val)
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407NativeLabelAssembly B6407NativePlace B6407ZeroMiddle B6407ZeroMiddleHybrid
open B6407GradedShear B6407MixedGradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (diagonalTop)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407TerminalResultant (planeMap planeValue)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open B6419ExteriorBreaker
open B6430StrongFourthGates (A6430 allowance6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes finiteOnes_le)
open P64LineOrder P64Caps.Weighted
open B6445Fast49
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

attribute [local irreducible] rankKerD localMoment

/-! ### Part 4: Surplus, Capture, and Priced Certificate at `A = 1478981` -/

noncomputable def spatialCap6430 {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2 * (plan6430.base * A6430 + (∑ i, missed plan6430 f i) +
    (plan6430.b + plan6430.boost) * (three f).card) - 1

def NativeExteriorSurplus6430 {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (d : K[X][X]) (rho : K[X]) : Prop :=
  let S := plan6430.s
  let J := plan6430.J
  let T := q * plan6430.seed
  let H := mixed q f.F
  let W := spatialCap6430 f + 1902 * rho.natDegree
  let R := ↥(regularSites f)
  let E := ↥(exceptionalSites f)
  (∑ i, Fintype.card (Seeds (primary plan6430 f i) S q T)) +
    (∑ i : R, Fintype.card (B6402RegularSystem.Tests (primaryTest plan6430 f i.val) S (missed plan6430 f i.val) J (T + S * H))) +
    Fintype.card (ExceptionalRows E S (J + S) T H (fun e => missed plan6430 f e.val)) +
    Fintype.card (ExteriorTests2 951 J S (T + S * H) rho.natDegree) +
    Fintype.card (GradedSlots wY (W - f.WF) (S - 1) q (T - H) (J - 4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
    (∑ i, Fintype.card (Seeds (primary plan6430 f i - f.k i) (S - 1) q (T - H))) +
    Fintype.card (ExceptionalColumns E S (J + S) T H (fun e => missed plan6430 f e.val) (fun e => tailDegree f e.val))

def NativeExteriorFactor6430 {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (d : K[X][X]) (rho : K[X]) : Prop :=
  ∀ u : Global K wY (spatialCap6430 f + 2 * 951 * rho.natDegree) plan6430.s q (q * plan6430.seed),
    (changedOrdinate (shearRatio d) (source q (q * plan6430.seed) u)).natDegree ≤ plan6430.J →
    exteriorTests2 f.F rho 951 plan6430.J (q * plan6430.seed + plan6430.s * mixed q f.F) u = 0 →
    spatialEmbed6411 (rho ^ (2 * 951)) ∣ resultant f.F (source q (q * plan6430.seed) u) 1 plan6430.s

private theorem exterior_positive6430 (q H h : ℕ) (hq : q = 1 ∨ q = 2) (hi : H ≤ 42 * q)
    (room : h + 5 * q ≤ H) (a : Profile) (r : ℤ)
    (positive : ∀ c : Fin 3, 0 < exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r) :
    0 < exteriorRaw6430 q H h a r := by
  have p₀ : 0 < exteriorRaw6430 q (5 * q) 0 a r := positive 0
  have p₁ : 0 < exteriorRaw6430 q (42 * q) 0 a r := positive 1
  have p₂ : 0 < exteriorRaw6430 q (42 * q) (37 * q) a r := positive 2
  have debtLine : 37 * (q : ℤ) * debtFormula6430 q H a.counts =
      (42 * (q : ℤ) - H) * debtFormula6430 q (5 * q) a.counts +
      ((H : ℤ) - 5 * q - h) * debtFormula6430 q (42 * q) a.counts +
      h * debtFormula6430 q (42 * q) a.counts := by
    unfold debtFormula6430
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _; ring
  have eq : 37 * (q : ℤ) * rawMargin6430 q H h a =
      (42 * (q : ℤ) - H) * rawMargin6430 q (5 * q) 0 a +
      ((H : ℤ) - 5 * q - h) * rawMargin6430 q (42 * q) 0 a +
      h * rawMargin6430 q (42 * q) (37 * q) a := by
    unfold rawMargin6430
    push_cast
    have lhs := moments_line6430 sourceMoments6430 q H h (planWidth6430 a.counts)
      (q * plan6430.seed) a.tau 1 0
    have rhs := moments_line6430 cofactorMoments6430 q H h (planWidth6430 a.counts - a.wf)
      (q * plan6430.seed) a.tau 2 1
    simp only [zero_mul, sub_zero, one_mul] at lhs rhs
    linear_combination lhs - rhs - 2 * debtLine
  have delta : 37 * (q : ℤ) * exteriorDelta6430 q H h =
      (42 * (q : ℤ) - H) * exteriorDelta6430 q (5 * q) 0 +
      ((H : ℤ) - 5 * q - h) * exteriorDelta6430 q (42 * q) 0 +
      h * exteriorDelta6430 q (42 * q) (37 * q) := by
    unfold exteriorDelta6430 exteriorSlope6412
    push_cast; ring
  have eq' : 37 * (q : ℤ) * exteriorRaw6430 q H h a r =
      (42 * (q : ℤ) - H) * exteriorRaw6430 q (5 * q) 0 a r +
      ((H : ℤ) - 5 * q - h) * exteriorRaw6430 q (42 * q) 0 a r +
      h * exteriorRaw6430 q (42 * q) (37 * q) a r := by
    unfold exteriorRaw6430
    linear_combination eq + r * delta
  have qp : 0 < q := by omega
  have z₀ : 0 ≤ 42 * (q : ℤ) - H := by omega
  have z₁ : 0 ≤ (H : ℤ) - 5 * q - h := by omega
  have z₂ : 0 ≤ (h : ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 37 * (q : ℤ)) bad
  rcases (show 0 < 42 * (q : ℤ) - H ∨ 0 < (H : ℤ) - 5 * q - h ∨ 0 < (h : ℤ) by omega) with e | e | e
  · have := mul_pos e p₀; have := mul_nonneg z₁ p₁.le; have := mul_nonneg z₂ p₂.le; omega
  · have := mul_nonneg z₀ p₀.le; have := mul_pos e p₁; have := mul_nonneg z₂ p₂.le; omega
  · have := mul_nonneg z₀ p₀.le; have := mul_nonneg z₁ p₁.le; have := mul_pos e p₂; omega

private theorem width_native6430 {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (cap : ∀ i, f.k i ≤ 3) :
    (spatialCap6430 f : ℤ) = planWidth6430 (fun c => classCount f c) := by
  exact width_gen49 plan6430 (by decide) (missed plan6430 f) (pointClass f) (classCount f) (three f)
    (fun i => (classify_site plan6430 f i (cap i)).2.1) (sum_class f (classMiss plan6430))
    (class_counts f cap).2.2.2.2.2.symm

theorem surplus_of_exterior_pass6430 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 42 * q)
    {z : K} {P : K[X]} {Az : Finset I} (native : NativeAt f z P Az)
    (cap : ∀ i, f.k i ≤ 3) (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (rho : K[X]) (pass : ExteriorLowerPass6430 (nativeProfile native d.natDegree) rho.natDegree) :
    NativeExteriorSurplus6430 f d rho := by
  let p := plan6430
  let H := mixed q f.F
  let h := seedDegree d
  let tau := d.natDegree
  let r := rho.natDegree
  let W := spatialCap6430 f + 1902 * r
  let T := q * p.seed
  let a := nativeProfile native tau
  have wEq : (W : ℤ) = planWidth6430 a.counts + 1902 * (r : ℤ) := by
    dsimp only [W]
    push_cast
    rw [← counts_native6430 native cap tau, width_native6430 f cap]
  have aW : a.wf = (f.WF : ℤ) := by simp only [a, nativeProfile, native.weight]
  have aT : a.tau = (tau : ℤ) := rfl
  have hrooms : f.WF ≤ W ∧ 1048575 * (p.J + p.s) + tau * p.s ≤ W ∧
      1048575 * (p.J - 4 + (p.s - 1)) + tau * (p.s - 1) ≤ W - f.WF := by
    have sr := pass.1
    have cr := pass.2.1
    rw [← wEq, aT] at sr
    rw [← wEq, aW, aT] at cr
    dsimp only [p, plan6430] at sr cr ⊢
    omega
  obtain ⟨wle, sr, cr⟩ := hrooms
  have hshape := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have hseedRooms : H ≤ T ∧ q * (p.J + p.s) + h * p.s ≤ T + 1 ∧
      q * (p.J - 4 + (p.s - 1)) + h * (p.s - 1) ≤ T - H + 1 := by
    dsimp only [T, p, plan6430, H, h] at *
    rcases hq with rfl | rfl <;> omega
  obtain ⟨hT, ss, cs⟩ := hseedRooms
  have pos := exterior_positive6430 q H h hq height hshape a r (pass.2.2 q hq)
  have src := (rectangle_bounds 1048575 W p.s q T p.J tau h (by decide) sr ss).1
  have cof := (rectangle_bounds 1048575 (W - f.WF) (p.s - 1) q (T - H) (p.J - 4) tau h (by decide) cr cs).2
  have hsrcEq : rectangleDimension 1048575 W p.s q T p.J tau h 1 =
      momentFormula sourceMoments6430 W ((q : ℤ) * p.seed) q h tau 1 := by
    change rectangleDimension 1048575 W 1902 q (q * 523520000) 4822 tau h 1 =
      momentFormula sourceMoments6430 W ((q : ℤ) * 523520000) q h tau 1
    have ht : ((q * 523520000 : ℕ) : ℤ) = (q : ℤ) * 523520000 := by push_cast; rfl
    rw [← ht]
    exact (rectangle_moment_formula 1048575 W 1902 q (q * 523520000) 4822 tau h 1 (by decide) (by decide)).trans
      (congrArg (fun m => momentFormula m W (q * 523520000 : ℕ) q h tau 1) source6430_receipt)
  have hcofEq : rectangleDimension 1048575 (W - f.WF) (p.s - 1) q (T - H) (p.J - 4) tau h 2 =
      momentFormula cofactorMoments6430 ((W : ℤ) - f.WF) ((q : ℤ) * p.seed - H) q h tau 2 := by
    change rectangleDimension 1048575 (W - f.WF) 1901 q (q * 523520000 - H) 4818 tau h 2 =
      momentFormula cofactorMoments6430 ((W : ℤ) - f.WF) ((q : ℤ) * 523520000 - H) q h tau 2
    have ht : ((q * 523520000 - H : ℕ) : ℤ) = (q : ℤ) * 523520000 - H := by
      rw [Nat.cast_sub hT, Nat.cast_mul, Nat.cast_ofNat]
    rw [← Nat.cast_sub wle, ← ht]
    exact (rectangle_moment_formula 1048575 (W - f.WF) 1901 q (q * 523520000 - H) 4818 tau h 2 (by decide) (by decide)).trans
      (congrArg (fun m => momentFormula m (W - f.WF : ℕ) (q * 523520000 - H : ℕ) q h tau 2) cofactor6430_receipt)
  rw [hsrcEq] at src
  rw [hcofEq] at cof
  have hprim : ∀ i : I, primary p f i ≤ 5500 := by
    intro i; unfold B6407ZeroMiddleHybrid.primary missed; dsimp only [p, plan6430, Plan.base]; split_ifs <;> decide
  have debt := native_debt_le p f cap H hT (by decide)
    (fun i => by have := hprim i; dsimp only [p, plan6430] at *; rcases hq with rfl | rfl <;> omega)
    (fun i => by have := hprim i; have := Nat.sub_le (primary p f i) (f.k i); dsimp only [p, plan6430] at *; rcases hq with rfl | rfl <;> omega)
  have de : classDebt p q H (classCount f) ≤ debtFormula6430 q H a.counts :=
    le_of_eq ((debt_formula_eq6430 q H (classCount f)).trans
      (congrArg (debtFormula6430 q H) (counts_native6430 native cap tau)))
  have debt' := le_trans debt de
  let extRows := Fintype.card (ExteriorTests2 951 p.J p.s (T + p.s * H) r)
  have eRows : (extRows : ℤ) = (exteriorUnits6430 : ℤ) * ((q : ℤ) * p.seed + (p.s : ℤ) * H + 1) * r := by
    dsimp only [extRows, T, p]
    rw [exteriorTests2_card, exteriorUnits_eq6430]
    push_cast; rfl
  have hwfEq : momentFormula sourceMoments6430 W ((q : ℤ) * p.seed) q h tau 1 -
      momentFormula cofactorMoments6430 ((W : ℤ) - f.WF) ((q : ℤ) * p.seed - H) q h tau 2 -
      2 * debtFormula6430 q H a.counts - 2 * (extRows : ℤ) = exteriorRaw6430 q H h a r := by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412 momentFormula
    rw [wEq, ← aW, ← aT, eRows]
    ring
  have hpos' : 0 < momentFormula sourceMoments6430 W ((q : ℤ) * p.seed) q h tau 1 -
      momentFormula cofactorMoments6430 ((W : ℤ) - f.WF) ((q : ℤ) * p.seed - H) q h tau 2 -
      2 * debtFormula6430 q H a.counts - 2 * (extRows : ℤ) := hwfEq.symm ▸ pos
  dsimp only [NativeExteriorSurplus6430]
  rw [gradedCount_card wY (spatialCap6430 f + 1902 * rho.natDegree - f.WF) (plan6430.s - 1) q
      (q * plan6430.seed - mixed q f.F) (plan6430.J - 4) d.natDegree (seedDegree d) (by decide : 1 < wY),
    gradedCount_card wY (spatialCap6430 f + 1902 * rho.natDegree) plan6430.s q
      (q * plan6430.seed) plan6430.J d.natDegree (seedDegree d) (by decide : 1 < wY)]
  dsimp only [p, T, H, h, tau, r, W, extRows, plan6430] at src cof debt' hpos' ⊢
  dsimp only [wY]
  apply Int.ofNat_lt.mp
  simp only [Nat.cast_add]
  linarith only [src, cof, debt', hpos']

end ProximityPrize.SubmissionBinaryLower.B6445Big
end UnitOfZ45BigExteriorSurplus6433

-- Source unit Z45BigExteriorJetCap1_6430.lean
section UnitOfZ45BigExteriorJetCap1_6430
namespace ProximityPrize.SubmissionBinaryLower.B6445Big

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402LocalMoments
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice B6402ExceptionalSystem B6402ExceptionalSupport
open B6401FactorBound (G_val)
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407NativeLabelAssembly B6407NativePlace B6407ZeroMiddle B6407ZeroMiddleHybrid
open B6407GradedShear B6407MixedGradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (diagonalTop)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407TerminalResultant (planeMap planeValue)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open B6419ExteriorBreaker
open B6430StrongFourthGates (A6430 allowance6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes finiteOnes_le)
open P64LineOrder P64Caps.Weighted
open B6445Fast49
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

attribute [local irreducible] rankKerD localMoment

/-- Priced `JetCap1` certificate at `A = 1,478,981` (`4,600,0,0,0,0,0 * q` via
`jetcap1_allowance_receipt`). -/
def JetCap1Certificate6430 (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ 12430 ∧
    E.card ≤ 2097152 * (42 * q) + 10000000000000000 * q ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 523599884 * q) ∧
    weightedSupportDegree Q wY ≤ 13106000000 ∧
    (∀ z ∈ S, z ∉ E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (1537 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 183032400)

private theorem native_load6430 {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (agreement : A6430 ≤ Az.card) :
    spatialCap6430 f < ∑ i, if i ∈ Az then 2 * primary plan6430 f i else 2 * missed plan6430 f i := by
  exact load_gen49 f.k (missed plan6430 f) Az plan6430.base (plan6430.b+plan6430.boost) A6430
    (B6407BetaMarked.all_three_fits d) (by decide) agreement

private theorem final_price49 (w reg ex3 ex2 wf c lineSum ordSum gap : ℤ)
    (hwt : w + 1310 * reg ≤
        2 * (1537 * (A6430 : ℤ) + 655 * reg + 354 * ex2 +
          655 * ex3) - 1 + 1902 * (wf - 1048574))
    (hord : (2 * 1537) * c + 2 * 655 * ex3 + 1902 * ordSum ≤ lineSum)
    (charge : gap = wf - 1048574 - ordSum)
    (hg : gap ≤ 63400) (he : ex2 ≤ 88200) :
    w - lineSum + 2 * 1537 * (c - (A6430 : ℤ)) ≤ 183032400 := by
  linarith only [hwt, hord, charge, hg, he]

private theorem missed_trim49 (a r u e : ℕ)
    (z : a=plan6430.b*r+plan6430.u*u+plan6430.v*e) : a=655*r+354*e := by
  dsimp only [plan6430] at z
  simpa only [Nat.zero_mul,Nat.add_zero] using z

private theorem jetcap1_wmax_aux (w reg ex3 ex2 wf : ℕ) (hwf : wf ≤ 5516046)
    (hev : ex2 + 3 * ex3 ≤ 88200) (hv : ex3 ≤ 29400)
    (h : w + 2 * 655 * reg ≤
      2 * (1537 * 1478981 + (655 * reg + 354 * ex2) + (655 + 0) * ex3) - 1 +
      1902 * (wf - 1048574)) : w ≤ 13106000000 := by omega

private theorem jetcap1_wtZ_aux (w reg ex3 ex2 wf : ℕ) (hwf : 1048574 ≤ wf)
    (h : w + 2 * 655 * reg ≤
      2 * (1537 * 1478981 + (655 * reg + 354 * ex2) + (655 + 0) * ex3) - 1 +
      1902 * (wf - 1048574)) :
    (w : ℤ) + 1310 * (reg : ℤ) ≤
      2 * (1537 * (1478981 : ℤ) + 655 * (reg : ℤ) + 354 * (ex2 : ℤ) + 655 * (ex3 : ℤ)) - 1 +
      1902 * ((wf : ℤ) - 1048574) := by
  have hx : 1 ≤ 2 * (1537 * 1478981 + (655 * reg + 354 * ex2) + (655 + 0) * ex3) := by
    exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
      (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
  zify [hwf, hx] at h
  linarith only [h]

/-- Core `64.49` single `JetCap1` payer: given ANY exterior locator package `(rho, bad, units, jetFactor)`
and the fourth normal form at anchor `d`, produces the full `JetCap1Certificate6430` at `A = 1,478,981`
with ZERO `ZeroMiddleCases`, ZERO `Witness`/`Remaining`, ZERO tangent/PM bounds. -/
theorem exterior_jetcap1_certificate_6430 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5516046)
    (height : mixed q f.F ≤ 42 * q) (kcap : ∀ i, f.k i ≤ 3)
    (plane : (f.WF - 5242874) + 2 * (count f.k 0 + count f.k 1) ≤ 471099)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    (evCap : B6407H16Total.exceptionalCount f + 3 * (three f).card ≤ 88200)
    (vCap : (three f).card ≤ 29400)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ t ∈ S, Nonempty (NativeAt f t (P t) (Az t)))
    (agreement : ∀ t ∈ S, A6430 ≤ (Az t).card)
    (gap : ∀ t ∈ S, G_val f.WF f.k (Az t) < 63401)
    {z : K} (hz : z ∈ S) (d : NativeAt f z (P z) (Az z))
    (s : KerD45Syzygy d.D) (mid : d.D.gj 1 = 0) (mzero : (f.F.coeff 1).coeff 2 = 0)
    (R T : FractionRing K[X])
    (normal : (d.D.f1.map planeMap).eval (planeValue s) / planeMap (d.D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (band : ∀ outside : Finset (AlgebraicClosure K),
      (∀ x ∈ outside, (∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
        ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0 ∧ ((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0) →
      143*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+95*(d.D.n1:ℤ)+800*(d.D.n0:ℤ) ≤ 10485688+24*(((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)) ∧ (15*(d.D.n1:ℤ)+8*(((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ)) ≤ 9*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176) ∨ (280*(d.D.n1:ℤ)+16*((B6407H16Total.nativeExceptional d.D):ℤ)+136*(((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ)) ≤ 4194352+144*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176) ∧ 150*(d.D.n1:ℤ)+72*(((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ)) ≤ 48+210*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))))
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (stable : tax d.D = den.natDegree)
    (rho : K[X]) (pn : rho ≠ 0) (away : ∀ i : I, rho.eval (BinaryIRSProfile.domain i) ≠ 0)
    (supply : ExteriorLoss6430 d.D rho.natDegree)
    (bad : Finset K) (badCard : bad.card ≤ 10000000000000000 * q)
    (units : ∀ t ∈ S, t ∉ bad → IsCoprime rho (((evalZContact f.F t).coeff 1).eval (P t)))
    (jetFactor : NativeExteriorFactor6430 f den rho) :
    JetCap1Certificate6430 u₀ u₁ q S P Az := by
  have dcap : ∀ i, d.D.k i ≤ 3 := fun i => d.orders.symm ▸ kcap i
  obtain ⟨c0, c1, _, c3⟩ := same_counts d kcap
  have hExEq : B6407H16Total.exceptionalCount f = exceptional d.D := B6407H16Total.exceptional_eq_native d
  have h3eq : (three f).card = count f.k 3 := rfl
  have hPlaneD : (d.D.W_F - 5242874) + 2 * (d.D.n0 + d.D.n1) ≤ 471099 := by
    rw [d.weight, c0, c1]; exact plane
  have hEvD : exceptional d.D + 3 * d.D.n3 ≤ 88200 := by
    rw [← hExEq, c3, ← h3eq]; exact evCap
  obtain ⟨B,_,countB,common⟩ := supply
  have hZ := B6430ZeroMiddleDirect.zero_middle_exterior_row s mid dcap R T normal B common
  have hwD : 5242874 ≤ d.D.W_F := by rw [d.weight]; exact wfLo
  have taxB : tax d.D ≤ rho.natDegree + d.D.n0 + finiteOnes d.D + exceptional d.D + d.D.n3 + B.card := countB
  have hDegG2 : (d.D.gj 2).natDegree ≤ d.D.W_F - 5242874 := by
    have h := d.D.natDegree_gj_le 2
    have hw5 : (2 * ((2 : Fin 3) : ℕ) + 1) * wY = 5242875 := by decide
    rw [hw5] at h
    have hsub : d.D.W_F + 1 - 5242875 = d.D.W_F - 5242874 := Nat.succ_sub_succ d.D.W_F 5242874
    exact hsub ▸ h
  have hzt : tax d.D ≤ d.D.W_F - 5242874 := by
    have hden : (denominator (d.D.gj 2)).natDegree ≤ (d.D.gj 2).natDegree := by
      obtain ⟨g, gn, _, fact⟩ := B6407ExteriorHasse.denominator_factor (d.D.gj 2) d.D.g2_ne_zero
      have hdn : denominator (d.D.gj 2) ≠ 0 := fun h => d.D.g2_ne_zero (by simpa [h] using fact.symm)
      have hd := congrArg Polynomial.natDegree fact
      rw [Polynomial.natDegree_mul gn hdn] at hd
      omega
    exact hden.trans hDegG2
  have hpass : ExteriorLowerPass6430 (nativeProfile d den.natDegree) rho.natDegree := by
    apply exterior_pass_of_direct_row (nativeProfile d den.natDegree) rho.natDegree B.card
    · exact Int.natCast_nonneg _
    · simp only [nativeProfile,d.weight]; omega
    · simp only [nativeProfile]; rw [d.weight]; omega
    · simp only [nativeProfile]; exact Int.natCast_nonneg _
    · simp only [nativeProfile]; exact Int.natCast_nonneg _
    · simp only [nativeProfile]; exact Int.natCast_nonneg _
    · simp only [nativeProfile]; exact Int.natCast_nonneg _
    · simp only [nativeProfile]; exact Int.natCast_nonneg _
    · exact Int.natCast_nonneg _
    · simp only [nativeProfile]; exact_mod_cast finiteOnes_le d.D
    · simp only [nativeProfile]; omega
    · simp only [nativeProfile, ← stable]; rw [d.weight] at hzt ⊢; omega
    · simp only [nativeProfile, ← stable]; unfold exceptional finiteOnes at taxB; omega
    · simp only [nativeProfile]
      have hw : 5242874 ≤ d.D.W_F := by rw [d.weight]; exact wfLo
      have h1 : ((d.D.W_F - 5242874 : ℕ) : ℤ) + 2 * ((d.D.n0 : ℤ) + d.D.n1) ≤ 471099 := by
        exact_mod_cast hPlaneD
      rwa [Nat.cast_sub hw] at h1
    · unfold B6407SmallGateOrdinary.DerivativeGate at deriv
      simp only [nativeProfile, d.weight, c0, c1]
      omega
    · exact band B common
    · simp only [nativeProfile]; unfold exceptional at hEvD; exact_mod_cast hEvD
  have hsurp := surplus_of_exterior_pass6430 hq f height d kcap den red rho hpass
  have hH : mixed q f.F ≤ q * plan6430.seed :=
    height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide : 42 ≤ plan6430.seed))
  have hwf : wY - 1 ≤ f.WF := (by decide : wY - 1 ≤ 5242874).trans wfLo
  obtain ⟨Q, Eold, qn, qd, lossOld, seed, wt, ord, capture⟩ :=
    model_exterior_capture_gen plan6430 rfl (by decide) (by decide) (spatialCap6430 f) 951
      f mzero den red hH hwf rho pn away jetFactor
      (by rw [show 2 * 951 = 1902 by decide]; exact hsurp)
  have qd' : Q.natDegree ≤ 12430 := qd.trans (by decide : plan6430.J + 4 * plan6430.s ≤ 12430)
  let E := Eold ∪ bad
  have hLoss : E.card ≤ 2097152 * (42 * q) + 10000000000000000 * q :=
    (Finset.card_union_le Eold bad).trans
      (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
  have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 523599884 * q := by
    intro j a
    have h2 : q * plan6430.seed + plan6430.s * mixed q f.F ≤ 523599884 * q := by
      change q * 523520000 + 1902 * mixed q f.F ≤ 523599884 * q; omega
    exact (seed j a).trans h2
  have hEx2Eq : (ex2 f).card = B6407H16Total.exceptionalCount f := by
    have same : nativeExceptionalTwoSites d.D = ex2 f := (native_representative_marker_sites d).2
    rw [← same, nativeExceptionalTwoSites_fibre]
    exact (B6407H16Total.exceptional_eq_native d).symm
  have hms : (∑ i, missed plan6430 f i) = 655 * (regular f).card + 354 * (ex2 f).card := by
    exact missed_trim49 _ _ _ _ (missed_sum_r0 plan6430 rfl f kcap)
  have hbase3000 : plan6430.base = 1537 := by decide
  have hw1 : wY - 1 = 1048574 := by decide
  have hWmax : weightedSupportDegree Q wY ≤ 13106000000 := by
    unfold spatialCap6430 at wt
    rw [hms, hbase3000, hw1] at wt
    dsimp only [plan6430, A6430] at wt
    have hev' : (ex2 f).card + 3 * (three f).card ≤ 88200 := by rw [hEx2Eq]; exact evCap
    exact jetcap1_wmax_aux _ _ _ _ _ wfHi hev' vCap wt
  have hRoot : ∀ t ∈ S, t ∉ E → BCHKSSubstitutionVanish.triEval Q t (P t) = 0 := by
    intro t ht he
    obtain ⟨b⟩ := native t ht
    have pd : (P t).natDegree ≤ wY := b.message ▸ b.D.hPdeg
    have eq : evalContact (evalZContact f.F t) (P t) = 0 := by
      rw [← b.message, ← b.contact]
      unfold B6407Table4Common.KerD45Data.F
      exact b.D.hFvan
    have fit (i : I) : i ∈ Az t ↔ (P t).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval t := by
      rw [eval_linePow, ← b.fitSet, b.fullFits, b.message, b.received]
    exact capture t (fun h => he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
      (units t ht (fun h => he (Finset.mem_union_right _ h))) (native_load6430 b (agreement t ht))
  have hDef : ∀ t ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az t, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (1537 : ℤ) * ((Az t).card - (A6430 : ℤ)) ≤ 183032400 := by
    intro t ht
    obtain ⟨b⟩ := native t ht
    have hg : G_val f.WF f.k (Az t) ≤ 63400 := by have := gap t ht; omega
    have hcharge := B6407BetaMarked.charge_identity b kcap
    have hord := order_sum_zm plan6430 rfl rfl b kcap
      (fun i => lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
    unfold spatialCap6430 at wt
    rw [hms, hbase3000, hw1] at wt
    dsimp only [plan6430, A6430] at wt
    have hfl : 1048574 ≤ f.WF := by omega
    have hwtZ : (weightedSupportDegree Q wY : ℤ) + 1310 * ((regular f).card : ℤ) ≤
        2 * (1537 * (A6430 : ℤ) + 655 * ((regular f).card : ℤ) + 354 * ((ex2 f).card : ℤ) +
          655 * ((three f).card : ℤ)) - 1 + 1902 * ((f.WF : ℤ) - 1048574) :=
      jetcap1_wtZ_aux _ _ _ _ _ hfl wt
    have hE2le : ((ex2 f).card : ℤ) ≤ 88200 := by rw [hEx2Eq]; omega
    change (2 * (1537 : ℤ)) * ((Az t).card : ℤ) + 2 * (655 : ℤ) * ((three f).card : ℤ) +
      (1902 : ℤ) * _ ≤ _ at hord
    exact final_price49 _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le
  exact ⟨Q, E, qn, qd', hLoss, hSeed, hWmax, hRoot, hDef⟩

/-- End-to-end native `JetCap1` certificate using `native_exterior_family6430` +
`native_exterior_units6411` + `native_exterior_factor_jetcap1` + `ZeroMiddleDirect6430`. -/
theorem native_jetcap1_certificate_6430 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5516046)
    (height : mixed q f.F ≤ 42 * q)
    (plane : (f.WF - 5242874) + 2 * (count f.k 0 + count f.k 1) ≤ 471099)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    (evCap : B6407H16Total.exceptionalCount f + 3 * (three f).card ≤ 88200)
    (vCap : (three f).card ≤ 29400)
    (geom : B6407SmallGateOrdinary.Geometry f)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ t ∈ S, Nonempty (NativeAt f t (P t) (Az t)))
    (agreement : ∀ t ∈ S, A6430 ≤ (Az t).card)
    (gap : ∀ t ∈ S, G_val f.WF f.k (Az t) < 63401)
    {z : K} (hz : z ∈ S) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (mid : d.D.gj 1 = 0) (clean : MiddleStable f z)
    (R T : FractionRing K[X])
    (normal : (d.D.f1.map planeMap).eval (planeValue s) / planeMap (d.D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (band : ∀ outside : Finset (AlgebraicClosure K),
      (∀ x ∈ outside, (∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
        ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0 ∧ ((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0) →
      143*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+95*(d.D.n1:ℤ)+800*(d.D.n0:ℤ) ≤ 10485688+24*(((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)) ∧ (15*(d.D.n1:ℤ)+8*(((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ)) ≤ 9*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176) ∨ (280*(d.D.n1:ℤ)+16*((B6407H16Total.nativeExceptional d.D):ℤ)+136*(((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ)) ≤ 4194352+144*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176) ∧ 150*(d.D.n1:ℤ)+72*(((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ)) ≤ 48+210*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))))
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (stable : tax d.D = den.natDegree)
    (large : 1000000 < S.card) :
    JetCap1Certificate6430 u₀ u₁ q S P Az := by
  let use (t : K) (ht : t ∈ S) : NativeAt f t (P t) (Az t) :=
    if eq : t = z then eq ▸ d else (native t ht).some
  have anchor : use z hz = d := by simp [use]
  have low' : LowRepresentative (use z hz) := anchor.symm ▸ low
  have mid' : (use z hz).D.gj 1 = 0 := anchor.symm ▸ mid
  obtain ⟨z₁, h₁, sep⟩ := Finset.exists_mem_ne (s := S) (by omega) z
  have big : 2 * (f.WF - 5242874) < S.card := by omega
  have many : mixed q f.F + (f.WF - 5242874) / 3 < S.card := by rcases hq with rfl | rfl <;> omega
  obtain ⟨rho, mon, degree, simple, countSup, points⟩ :=
    native_exterior_family6430 hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
  rw [anchor] at degree countSup points
  have mzero := d.generic_middle_zero clean mid
  obtain ⟨bad, price, units⟩ := native_exterior_units6411 S P Az use z d mzero rho mon
    (fun x hx => ⟨(points x hx).2.1, (points x hx).2.2.2.1⟩)
  have dmax := d.D.natDegree_gj_le 2
  change (d.D.gj 2).natDegree ≤ d.D.W_F + 1 - 5242875 at dmax
  rw [d.weight] at dmax
  have dr : rho.natDegree ≤ 273172 := by omega
  have cm : rho.natDegree * mixed q f.F ≤ 273172 * (42 * q) := Nat.mul_le_mul dr height
  have reserve : 273172 * (42 * q) ≤ 10000000000000000 * q := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right q (by decide)
  have away : ∀ i : I, rho.eval (BinaryIRSProfile.domain i) ≠ 0 := by
    intro i zeros
    have mapped : (rho.map (algebraMap K (AlgebraicClosure K))).eval
        (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i)) = 0 := by
      rw [eval_map_apply, zeros, map_zero]
    exact (points _ mapped).1 i rfl
  have jfac : NativeExteriorFactor6430 f den rho := by
    intro u capU tests
    exact native_exterior_factor_jetcap1 f den red mzero
      (spatialCap6430 f + 2 * 951 * rho.natDegree) plan6430.s (q * plan6430.seed) plan6430.J 951
      rho mon simple (fun x hx => (points x hx).2.2) u capU tests
  have kcap : ∀ i, f.k i ≤ 3 := fun i => d.orders ▸ low.orderCap i
  exact exterior_jetcap1_certificate_6430 hq f wfLo wfHi height kcap plane deriv evCap vCap S P Az
    native agreement gap hz d s mid mzero R T normal band den red stable rho mon.ne_zero away
    countSup bad (price.trans (cm.trans reserve)) units jfac

end ProximityPrize.SubmissionBinaryLower.B6445Big
end UnitOfZ45BigExteriorJetCap1_6430
