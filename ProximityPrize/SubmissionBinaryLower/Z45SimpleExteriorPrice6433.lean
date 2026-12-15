import ProximityPrize.SubmissionBinaryLower.Z45SimpleExteriorMoments6430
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

/-! A separate multiplicity schedule for the small residual. -/

namespace ProximityPrize.SubmissionBinaryLower.B6445Simple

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

abbrev plan6430 : Plan := ⟨2759, 2140, 770, 6106, 0, 620130000, 0, 0, 202⟩

def jetcap1Witness (q : ℕ) : CapWitness :=
  ⟨true, 719, 9896208630, 100, 166, 430400, 9060774413, 9896267616 * q, 0, 0⟩

theorem jetcap1_allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 1989 14666 15463000000 154496000 q (620217740 * q)
      (5620000000000000000 * q) (jetcap1Witness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

def cornerH6430 (q : ℕ) (c : Fin 3) : ℕ := ![5*q,41*q,41*q] c
def cornerS6430 (q : ℕ) (c : Fin 3) : ℕ := ![0,0,36*q] c

private theorem loc_1989_2140 :
    rankKerD 1989 2140 = 5548610535 ∧ localMoment 1989 2140 = 12105108263235 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_1989_2139 :
    rankKerD 1989 2139 = 5546631480 ∧ localMoment 1989 2139 = 12098250177975 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_1988_2139 :
    rankKerD 1988 2139 = 5540397954 ∧ localMoment 1988 2139 = 12081305644317 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2759_2140 :
    rankKerD 2759 2140 = 11612445000 ∧ localMoment 2759 2140 = 30848834514465 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2757_2139 :
    rankKerD 2757 2139 = 11589415907 ∧ localMoment 2757 2139 = 30768094803973 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2756_2139 :
    rankKerD 2756 2139 = 11579907434 ∧ localMoment 2756 2139 = 30735579423775 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2191_2140 :
    rankKerD 2191 2140 = 6894213556 ∧ localMoment 2191 2140 = 15887040764225 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2189_2139 :
    rankKerD 2189 2139 = 6877642055 ∧ localMoment 2189 2139 = 15837343471525 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

/-! ### Part 2: Exact Debt & Exterior Margin Formulas at `A = 1479141` -/

def primaryCoeff6430 (c : Fin 6) : ℤ × ℤ × ℤ :=
  ![(1979055, 5546631480, -6858085260),
    (8212581, 5540397954, -23802618918),
    (8212581, 5540397954, -23802618918),
    (23029093, 11589415907, -80739710492),
    (16571501, 6877642055, -49697292700),
    (32537566, 11579907434, -113255090690)] c

def regularUnits6430 : Fin 6 → ℤ := ![0, 0, 0, 2693460, 0, 0]
def tailColumns6430 : Fin 6 → ℤ := ![0, 0, 0, 0, 493385, 0]
def tailSpectral6430 : Fin 6 → ℤ := ![0, 0, 0, 0, 4378820559, 0]

def exteriorUnits6430 : ℕ := 14547720

theorem exteriorUnits_eq6430 :
    (∑ i : Fin 1070, (plan6430.J + 3 * plan6430.s + 2 * i.val + 1)) = exteriorUnits6430 := by
  have total (a : ℕ) : (∑ i : Fin 1070, (a + 2 * i.val + 1)) = 1070 * (a + 1) + 2 * (1070 * 1069 / 2) := by
    have eq (i : Fin 1070) : a + 2 * i.val + 1 = (a + 1) + 2 * i.val := by omega
    simp only [eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_fin_eq_sum_range]
    have cutEq : (∑ i ∈ Finset.range 1070, if h : i < 1070 then (⟨i, h⟩ : Fin 1070).val else 0) =
        ∑ i ∈ Finset.range 1070, i := by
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

private theorem tail_col_202 :
    (∑ i ∈ Finset.range 202, (((((2140 : ℕ) : ℤ) + 3 * i + 1) * ((1 : ℕ) : ℤ)))) = 493385 := by
  have h := sum_range_quad6430 202 2141 3 0
  have eq : (∑ i ∈ Finset.range 202, (((((2140 : ℕ) : ℤ) + 3 * i + 1) * ((1 : ℕ) : ℤ)))) =
      ∑ i ∈ Finset.range 202, ((2141 : ℤ) + 3 * (i : ℤ) + 0 * (i : ℤ) * (i : ℤ)) := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [eq]
  generalize (∑ i ∈ Finset.range 202, ((2141 : ℤ) + 3 * (i : ℤ) + 0 * (i : ℤ) * (i : ℤ))) = v at h ⊢
  norm_num at h
  omega

private theorem tail_spec_202 :
    (∑ i ∈ Finset.range 202,
      (((((2140 : ℕ) : ℤ) + 3 * i + 1) * (((1 : ℕ) : ℤ) * i + ((6106 + 2140 : ℕ) : ℤ) + 5 * i + 1)))) =
      4378820559 := by
  have h := sum_range_quad6430 202 17656827 37587 18
  have eq : (∑ i ∈ Finset.range 202,
      (((((2140 : ℕ) : ℤ) + 3 * i + 1) * (((1 : ℕ) : ℤ) * i + ((6106 + 2140 : ℕ) : ℤ) + 5 * i + 1)))) =
      ∑ i ∈ Finset.range 202, ((17656827 : ℤ) + (37587 : ℤ) * (i : ℤ) + 18 * (i : ℤ) * (i : ℤ)) := by
    apply Finset.sum_congr rfl; intro i _; push_cast; ring
  rw [eq]
  generalize (∑ i ∈ Finset.range 202, ((17656827 : ℤ) + (37587 : ℤ) * (i : ℤ) + 18 * (i : ℤ) * (i : ℤ))) = v at h ⊢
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
        loc_1989_2140.1, loc_1989_2140.2, loc_1989_2139.1, loc_1989_2139.2,
        loc_1988_2139.1, loc_1988_2139.2, loc_2759_2140.1, loc_2759_2140.2,
        loc_2757_2139.1, loc_2757_2139.2, loc_2756_2139.1, loc_2756_2139.2,
        loc_2191_2140.1, loc_2191_2140.2, loc_2189_2139.1, loc_2189_2139.2] <;>
      ring
  have hr : regularDebt plan6430 q H c =
      regularUnits6430 c * (q * plan6430.seed + (plan6430.s : ℤ) * H + 1) := by
    fin_cases c
    · simp [regularDebt, regularUnits6430]
    · simp [regularDebt, regularUnits6430, Plan.base, classPrimary, classMiss]
    · simp [regularDebt, regularUnits6430]
    · change (Fintype.card (B6402RegularSystem.Tests 2759 2140 770 6106
        (q * 620130000 + 2140 * H)) : ℤ) = 2693460 * ((q : ℤ) * 620130000 + 2140 * H + 1)
      rw [B6402RegularSystem.card_tests 2759 2140 770 6106 _ (by decide) (by decide)]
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
    · change tailBill 2140 (6106 + 2140) (q * 620130000) H 202 1 =
        493385 * ((q : ℤ) * 620130000 + 1) + 4378820559 * H
      rw [tailBill_linear6430, tail_col_202, tail_spec_202]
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
  2140 * (exteriorSlope6412 sourceMoments6430 T q h -
          exteriorSlope6412 cofactorMoments6430 (T - H) q h) -
  2 * (exteriorUnits6430 : ℤ) * (T + (plan6430.s : ℤ) * H + 1)

def exteriorRaw6430 (q H h : ℕ) (a : Profile) (r : ℤ) : ℤ :=
  rawMargin6430 q H h a + exteriorDelta6430 q H h * r

def ExteriorLowerPass6430 (a : Profile) (r : ℤ) : Prop :=
  let W := planWidth6430 a.counts + 2140 * r
  1048575 * ((plan6430.J : ℤ) + plan6430.s) + a.tau * plan6430.s ≤ W ∧
  1048575 * ((plan6430.J : ℤ) + plan6430.s - 5) + a.tau * (plan6430.s - 1) ≤ W - a.wf ∧
  ∀ q : ℕ, q = 1 ∨ q = 2 → ∀ c : Fin 3,
    0 < exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r

/-! ### Part 3: Direct Closure of `ExteriorLowerPass6430` from `(Z)` Alone -/

/-- The same common-root count B appears in both the resultant and locator bounds. -/
theorem exterior_pass_of_direct_row (a : Profile) (r B : ℤ) (hb : 0 ≤ B) (upper : a.wf ≤ 5511771)
    (ht : 0 ≤ a.wf - 5242874) (hn0 : 0 ≤ a.n0) (hn1 : 0 ≤ a.n1) (hv : 0 ≤ a.n3)
    (hE : 0 ≤ a.e2) (_hf : 0 ≤ a.e1) (hr : 0 ≤ r) (hfle : a.e1 ≤ a.n1)
    (hZ : 2097176 + 16 * a.n3 + a.e2 + 4 * B ≤ 8 * (a.wf - 5242874) + 12 * a.n0 + 7 * a.n1)
    (hzt : a.tau ≤ a.wf - 5242874)
    (hzsup : a.tau ≤ r + a.n0 + a.n3 + a.e2 + a.e1 + B)
    (hplane : (a.wf - 5242874) + 2 * (a.n0 + a.n1) ≤ 468999)
    (hderiv : 3 * (a.wf - 5242874) + 4 * (a.n0 + a.n1) < 1048576 + a.n3)
    (band : 20*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176)+160*a.n0+7*a.n1 ≤ 1080000 ∧ 2*a.n1+2*a.e2+16*a.n3+4*B ≤ 23000+2*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176))
    (hEv : a.e2 + 3 * a.n3 ≤ 54000) :
    ExteriorLowerPass6430 a r := by
  set t : ℤ := a.wf - 5242874
  have hwf : a.wf = t + 5242874 := by dsimp [t]; omega
  have hWexp : planWidth6430 a.counts =
      9113636977 - 1540 * (a.n0 + a.n1) - 1136 * a.e2 := by
    unfold planWidth6430 Profile.counts plan6430 Plan.base classMiss A6430
    rw [Fin.sum_univ_six]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Source room: 1048575 * (6106 + 2140) + 2140 * tau ≤ planWidth6430 + 2140 * r
    dsimp only
    rw [hWexp]
    change 1048575 * ((6106 : ℤ) + 2140) + a.tau * 2140 ≤ _
    omega
  · -- Cofactor room: 1048575 * (6106 + 2140 - 5) + 2139 * tau ≤ planWidth6430 + 2140 * r - wf
    dsimp only
    rw [hWexp, hwf]
    change 1048575 * ((6106 : ℤ) + 2140 - 5) + a.tau * (2140 - 1) ≤ _
    omega
  · have all := exterior_corners6430 t a.n0 a.n1 a.n3 a.e2 a.tau r B hn0 hn1 hv hE hr hb
      (by omega) hzt (by omega) band hZ
    obtain ⟨c0,c1,c2,c3,c4,c5⟩ := all
    intro q hq c
    rcases hq with rfl | rfl <;> fin_cases c
    · have hval : exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
          -2111497496767475868784 + 8097212386114604 * t + 15443046063749482 * a.n0 + 7711887045925006 * a.n1 - 8452265271120900 * a.n3 + 406770031396392 * a.e2 - 1419958060234720 * a.tau + 1418275749126680 * r := by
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
          -2111867101069537998136 + 8097211916049320 * t + 15443172252007666 * a.n0 + 7712013682997062 * a.n1 - 8451849578194044 * a.n3 + 406675018187664 * a.e2 - 1420016821108000 * a.tau + 1417040176136840 * r := by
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
          -2112028877964262948096 + 8097153155176040 * t + 15443299198519666 * a.n0 + 7712140629509062 * a.n1 - 8451849578194044 * a.n3 + 406768661848464 * a.e2 - 1419899216928640 * a.tau + 1416863769944840 * r := by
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
          -4222994990130323641132 + 16194424759171839 * t + 30886092102596068 * a.n0 + 15423774079414168 * a.n1 - 16904530528611774 * a.n3 + 813540062136890 * a.e2 - 2839916118179640 * a.tau + 2836551495965700 * r := by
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
          -4223734198734447899836 + 16194423819041271 * t + 30886344479112436 * a.n0 + 15424027353558280 * a.n1 - 16903699142758062 * a.n3 + 813350035719434 * a.e2 - 2840033639926200 * a.tau + 2834080349986020 * r := by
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
          -4224057752523897799756 + 16194306297294711 * t + 30886598372136436 * a.n0 + 15424281246582280 * a.n1 - 16903699142758062 * a.n3 + 813537323041034 * a.e2 - 2839798431567480 * a.tau + 2833727537602020 * r := by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp, hwf, Fin.sum_univ_six]
        simp only [Profile.counts, primaryCoeff6430, regularUnits6430, tailColumns6430,
          tailSpectral6430, sourceMoments6430, cofactorMoments6430, exteriorUnits6430,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r
      rw [hval]; exact c5

end ProximityPrize.SubmissionBinaryLower.B6445Simple
