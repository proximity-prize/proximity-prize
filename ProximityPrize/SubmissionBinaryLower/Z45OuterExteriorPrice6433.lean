import ProximityPrize.SubmissionBinaryLower.Z45OuterExteriorMoments6430
import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorGraphCapture6411
import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorGraphCapture6411
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridDebt6407
import ProximityPrize.SubmissionBinaryLower.GroupOfZ45BigExteriorMoments6430
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridDebt6407
import ProximityPrize.SubmissionBinaryLower.GroupOfZ45BigExteriorMoments6430
import ProximityPrize.SubmissionBinaryLower.NativePlaceZeroMiddleSimple6407
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridDebt6407
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridDebt6407
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GateFourth41

/-! A separate multiplicity schedule for the large residual. -/

namespace ProximityPrize.SubmissionBinaryLower.B6445Outer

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

/-! ### Part 1: Plan Constants, `64.47` P64 Allowance Receipt, and Moment Receipts -/

abbrev plan6430 : Plan := ⟨2970, 1856, 777, 6608, 0, 477640000, 0, 0, 238⟩

def jetcap1Witness (q : ℕ) : CapWitness :=
  ⟨true, 934, 9626766541, 100, 131, 430435, 11763523949, 9626823921 * q, 0, 0⟩

theorem jetcap1_allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 2193 14032 15042000000 200736292 q (477716096 * q)
      (5620000000000000000 * q) (jetcap1Witness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

def cornerH6430 (q : ℕ) (c : Fin 3) : ℕ := ![5*q,41*q,41*q] c
def cornerS6430 (q : ℕ) (c : Fin 3) : ℕ := ![0,0,36*q] c

private theorem loc_2193_1856 :
    rankKerD 2193 1856 = 6218825305 ∧ localMoment 2193 1856 = 13550946862832 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2193_1855 :
    rankKerD 2193 1855 = 6216362631 ∧ localMoment 2193 1855 = 13542847822128 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2192_1855 :
    rankKerD 2192 1855 = 6209945848 ∧ localMoment 2192 1855 = 13525007115872 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2970_1856 :
    rankKerD 2970 1856 = 12328896895 ∧ localMoment 2970 1856 = 32923488521610 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2968_1855 :
    rankKerD 2968 1855 = 12305267156 ∧ localMoment 2968 1855 = 32839525695928 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2967_1855 :
    rankKerD 2967 1855 = 12295974348 ∧ localMoment 2967 1855 = 32806844700672 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2431_1856 :
    rankKerD 2431 1856 = 7852223232 ∧ localMoment 2431 1856 = 18279176463696 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2429_1855 :
    rankKerD 2429 1855 = 7834505245 ∧ localMoment 2429 1855 = 18224700740120 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

/-! ### Part 2: Exact Debt & Exterior Margin Formulas at `A = 1479141` -/

def primaryCoeff6430 (c : Fin 6) : ℤ × ℤ × ℤ :=
  ![(2462674, 6216362631, -8099040704),
    (8879457, 6209945848, -25939746960),
    (8879457, 6209945848, -25939746960),
    (23629739, 12305267156, -83962825682),
    (17717987, 7834505245, -54475723576),
    (32922547, 12295974348, -116643820938)] c

def regularUnits6430 : Fin 6 → ℤ := ![0, 0, 0, 2564877, 0, 0]
def tailColumns6430 : Fin 6 → ℤ := ![0, 0, 0, 0, 526575, 0]
def tailSpectral6430 : Fin 6 → ℤ := ![0, 0, 0, 0, 4852073751, 0]

def exteriorUnits6430 : ℕ := 12160512

theorem exteriorUnits_eq6430 :
    (∑ i : Fin 928, (plan6430.J + 3 * plan6430.s + 2 * i.val + 1)) = exteriorUnits6430 := by
  have total (a : ℕ) : (∑ i : Fin 928, (a + 2 * i.val + 1)) = 928 * (a + 1) + 2 * (928 * 927 / 2) := by
    have eq (i : Fin 928) : a + 2 * i.val + 1 = (a + 1) + 2 * i.val := by omega
    simp only [eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_fin_eq_sum_range]
    have cutEq : (∑ i ∈ Finset.range 928, if h : i < 928 then (⟨i, h⟩ : Fin 928).val else 0) =
        ∑ i ∈ Finset.range 928, i := by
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

private theorem tail_col_238 :
    (∑ i ∈ Finset.range 238, (((((1856 : ℕ) : ℤ) + 3 * i + 1) * ((1 : ℕ) : ℤ)))) = 526575 := by
  have h := sum_range_quad6430 238 1857 3 0
  have eq : (∑ i ∈ Finset.range 238, (((((1856 : ℕ) : ℤ) + 3 * i + 1) * ((1 : ℕ) : ℤ)))) =
      ∑ i ∈ Finset.range 238, ((1857 : ℤ) + 3 * (i : ℤ) + 0 * (i : ℤ) * (i : ℤ)) := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [eq]
  generalize (∑ i ∈ Finset.range 238, ((1857 : ℤ) + 3 * (i : ℤ) + 0 * (i : ℤ) * (i : ℤ))) = v at h ⊢
  norm_num at h
  omega

private theorem tail_spec_238 :
    (∑ i ∈ Finset.range 238,
      (((((1856 : ℕ) : ℤ) + 3 * i + 1) * (((1 : ℕ) : ℤ) * i + ((6608 + 1856 : ℕ) : ℤ) + 5 * i + 1)))) =
      4852073751 := by
  have h := sum_range_quad6430 238 15719505 36537 18
  have eq : (∑ i ∈ Finset.range 238,
      (((((1856 : ℕ) : ℤ) + 3 * i + 1) * (((1 : ℕ) : ℤ) * i + ((6608 + 1856 : ℕ) : ℤ) + 5 * i + 1)))) =
      ∑ i ∈ Finset.range 238, ((15719505 : ℤ) + (36537 : ℤ) * (i : ℤ) + 18 * (i : ℤ) * (i : ℤ)) := by
    apply Finset.sum_congr rfl; intro i _; push_cast; ring
  rw [eq]
  generalize (∑ i ∈ Finset.range 238, ((15719505 : ℤ) + (36537 : ℤ) * (i : ℤ) + 18 * (i : ℤ) * (i : ℤ))) = v at h ⊢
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
        loc_2193_1856.1, loc_2193_1856.2, loc_2193_1855.1, loc_2193_1855.2,
        loc_2192_1855.1, loc_2192_1855.2, loc_2970_1856.1, loc_2970_1856.2,
        loc_2968_1855.1, loc_2968_1855.2, loc_2967_1855.1, loc_2967_1855.2,
        loc_2431_1856.1, loc_2431_1856.2, loc_2429_1855.1, loc_2429_1855.2] <;>
      ring
  have hr : regularDebt plan6430 q H c =
      regularUnits6430 c * (q * plan6430.seed + (plan6430.s : ℤ) * H + 1) := by
    fin_cases c
    · simp [regularDebt, regularUnits6430]
    · simp [regularDebt, regularUnits6430, Plan.base, classPrimary, classMiss]
    · simp [regularDebt, regularUnits6430]
    · change (Fintype.card (B6402RegularSystem.Tests 2970 1856 777 6608
        (q * 477640000 + 1856 * H)) : ℤ) = 2564877 * ((q : ℤ) * 477640000 + 1856 * H + 1)
      rw [B6402RegularSystem.card_tests 2970 1856 777 6608 _ (by decide) (by decide)]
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
    · change tailBill 1856 (6608 + 1856) (q * 477640000) H 238 1 =
        526575 * ((q : ℤ) * 477640000 + 1) + 4852073751 * H
      rw [tailBill_linear6430, tail_col_238, tail_spec_238]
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
  1856 * (exteriorSlope6412 sourceMoments6430 T q h -
          exteriorSlope6412 cofactorMoments6430 (T - H) q h) -
  2 * (exteriorUnits6430 : ℤ) * (T + (plan6430.s : ℤ) * H + 1)

def exteriorRaw6430 (q H h : ℕ) (a : Profile) (r : ℤ) : ℤ :=
  rawMargin6430 q H h a + exteriorDelta6430 q H h * r

def ExteriorLowerPass6430 (a : Profile) (r : ℤ) : Prop :=
  let W := planWidth6430 a.counts + 1856 * r
  1048575 * ((plan6430.J : ℤ) + plan6430.s) + a.tau * plan6430.s ≤ W ∧
  1048575 * ((plan6430.J : ℤ) + plan6430.s - 5) + a.tau * (plan6430.s - 1) ≤ W - a.wf ∧
  ∀ q : ℕ, q = 1 ∨ q = 2 → ∀ c : Fin 3,
    0 < exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r

/-! ### Part 3: Direct Closure of `ExteriorLowerPass6430` from `(Z)` Alone -/

/-- The same common-root count B appears in both the resultant and locator bounds. -/
theorem exterior_pass_of_direct_row (a : Profile) (r B : ℤ) (hb : 0 ≤ B) (upper : a.wf ≤ 5607000)
    (ht : 0 ≤ a.wf - 5242874) (hn0 : 0 ≤ a.n0) (hn1 : 0 ≤ a.n1) (hv : 0 ≤ a.n3)
    (hE : 0 ≤ a.e2) (_hf : 0 ≤ a.e1) (hr : 0 ≤ r) (hfle : a.e1 ≤ a.n1)
    (hZ : 2097176 + 16 * a.n3 + a.e2 + 4 * B ≤ 8 * (a.wf - 5242874) + 12 * a.n0 + 7 * a.n1)
    (hzt : a.tau ≤ a.wf - 5242874)
    (hzsup : a.tau ≤ r + a.n0 + a.n3 + a.e2 + a.e1 + B)
    (hplane : (a.wf - 5242874) + 2 * (a.n0 + a.n1) ≤ 468999)
    (hderiv : 3 * (a.wf - 5242874) + 4 * (a.n0 + a.n1) < 1048576 + a.n3)
    (band : 3500000 ≤ 50*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176)+400*a.n0+33*a.n1)
    (hEv : a.e2 + 3 * a.n3 ≤ 179967) :
    ExteriorLowerPass6430 a r := by
  set t : ℤ := a.wf - 5242874
  have hwf : a.wf = t + 5242874 := by dsimp [t]; omega
  have hWexp : planWidth6430 a.counts =
      9746486633 - 1554 * (a.n0 + a.n1) - 1078 * a.e2 := by
    unfold planWidth6430 Profile.counts plan6430 Plan.base classMiss A6430
    rw [Fin.sum_univ_six]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Source room: 1048575 * (6608 + 1856) + 1856 * tau ≤ planWidth6430 + 1856 * r
    dsimp only
    rw [hWexp]
    change 1048575 * ((6608 : ℤ) + 1856) + a.tau * 1856 ≤ _
    omega
  · -- Cofactor room: 1048575 * (6608 + 1856 - 5) + 1855 * tau ≤ planWidth6430 + 1856 * r - wf
    dsimp only
    rw [hWexp, hwf]
    change 1048575 * ((6608 : ℤ) + 1856 - 5) + a.tau * (1856 - 1) ≤ _
    omega
  · have all := exterior_corners6430 t a.n0 a.n1 a.n3 a.e2 a.tau r B hn0 hn1 hv hE hr hb
      (by omega) hzt (by omega) band hZ
    obtain ⟨c0,c1,c2,c3,c4,c5⟩ := all
    intro q hq c
    rcases hq with rfl | rfl <;> fin_cases c
    · have hval : exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
          -1551484408721992266866 + 5853702394993142 * t + 12256105332546084 * a.n0 + 6126316601052860 * a.n1 - 6426944880100150 * a.n3 + 370038727374918 * a.e2 - 822659405401152 * a.tau + 821506318908352 * r := by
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
          -1551719981934741845930 + 5853701953792334 * t + 12256200857259516 * a.n0 + 6126412587774668 * a.n1 - 6426601461374710 * a.n3 + 369878408094678 * a.e2 - 822697735000896 * a.tau + 820700154068416 * r := by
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
          -1551854425470292853546 + 5853663624192590 * t + 12256297213414908 * a.n0 + 6126508943930060 * a.n1 - 6426601461374710 * a.n3 + 369945249752022 * a.e2 - 822621013796160 * a.tau + 820585072328128 * r := by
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
          -3102968814196123316516 + 11707404777730706 * t + 24512210639432458 * a.n0 + 12252633189279576 * a.n1 - 12853889746744438 * a.n3 + 740077453975146 * a.e2 - 1645318809079936 * a.tau + 1643012636096192 * r := by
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
          -3103439960621622474644 + 11707403895329090 * t + 24512401688859322 * a.n0 + 12252825162723192 * a.n1 - 12853202909293558 * a.n3 + 739756815414666 * a.e2 - 1645395468279424 * a.tau + 1641400306416320 * r := by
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
          -3103708847692724489876 + 11707327236129602 * t + 24512594401170106 * a.n0 + 12253017875033976 * a.n1 - 12853202909293558 * a.n3 + 739890498729354 * a.e2 - 1645242025869952 * a.tau + 1641170142935744 * r := by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp, hwf, Fin.sum_univ_six]
        simp only [Profile.counts, primaryCoeff6430, regularUnits6430, tailColumns6430,
          tailSpectral6430, sourceMoments6430, cofactorMoments6430, exteriorUnits6430,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r
      rw [hval]; exact c5

end ProximityPrize.SubmissionBinaryLower.B6445Outer
